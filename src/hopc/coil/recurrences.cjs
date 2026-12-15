// Restricted integer loops after callback inlining. A descriptor check
// proves the function's identity and the locations of immutable captures.
// If every back edge preserves the integer ranges, none of the original
// type checks or method dispatch is needed inside the loop.
'use strict';
const max=0xffffff;
const fixed=id=>/^\d+$/.test(id)?id:['%fixnum/u',id];

module.exports=function({Iteration,check,is,unit,reject}) {
    class Recurrence extends Iteration {
        captures=new Map();
        required=new Set();
        evaluate(x) {
            if(is(x,'if')&&this.probes.has(x[1])) {
                this.required.add(x[1]);
                return this.evaluate(x[2]);
            }
            if(is(x,'if')&&is(x[1],'flonum?')) {
                this.number(this.evaluate(x[1][1]));
                return this.evaluate(x[3]);
            }
            if(is(x,'%vector-ref/u')&&this.probes.has(x[1])) {
                const [,probe,slot]=x;
                check(/^\d+$/.test(slot)&&+slot>0&&+slot<this.probes.get(probe));
                this.required.add(probe);
                const id=probe+'-capture-'+slot;
                this.captures.set(id,x);
                return this.input(id);
            }
            return super.evaluate(x);
        }
        lower(loop,header) {
            this.probes=new Map(header.map(([name,expr])=>[name,Number(expr[3])]));
            const [,variables,end,...body]=loop;
            check(!variables.length&&end.length===2&&unit(end[1]));
            const test=this.evaluate(end[0]);
            check(test.boolean&&!this.steps.length&&!this.updated.size);
            const exit=test.id;
            check(is(exit,'not')&&is(exit[1],'<'));
            const [,index,stop]=exit[1];
            this.sequence(body);
            check(this.required.size&&this.updated.size&&!this.before.length&&!this.arrays.size&&!this.store);
            const bindings=[],guards=[],commit=[],next=[];
            const ids=new Set();
            for(const [name,v] of this.inputs) {
                if(!v.numeric) continue;
                bindings.push([v.id,this.captures.get(name)??name]);
                guards.push(['%js-small-index?',v.id]);
                ids.add(v.id);
            }
            check(ids.has(index)&&(ids.has(stop)||(/^\d+$/.test(stop)&&+stop<=max)));
            const definitions=new Map(this.steps);
            for(const [name,v] of this.pending) {
                const cur=this.inputs.get(name);
                check(cur?.numeric&&v.lo>=0);
                if(v.hi>max) {
                    // i < n, n <= max implies i+1 <= max. Do not
                    // transfer this fact to any other recurrence.
                    const def=definitions.get(v.id);
                    check(cur.id===index&&is(def,'fx+/wraparound')&&def[1]===index&&def[2]==='1');
                }
                next.push([cur.id,v.id]);
                commit.push(['set!',name,cur.id]);
            }
            // Compute all next values from the old state before updating
            // any local. This matters for swaps and copied inputs.
            const steps=this.steps.map(([id,expr])=>{
                if(id&&is(expr,'%fx-remainder/u')) return [id,expr];
                check(id&&['fx+/wraparound','fx-/wraparound','fx*/wraparound','quotient','remainder'].includes(expr[0]));
                return [id,[expr[0],fixed(expr[1]),fixed(expr[2])]];
            });
            const moves=next.map(([name])=>[this.name(),name]);
            const advance=['let',moves.map(([tmp],i)=>[tmp,next[i][1]]),
                ...moves.map(([tmp,name])=>['set!',name,tmp])];
            const hot=['do',[],[['>=',fixed(index),fixed(stop)],end[1]],this.emit(steps,advance)];
            if(process.env.HOP_COIL_TRACE) console.error('integer callback loop:',this.captures.size,'captures,',steps.length,'operations');
            return ['if',['and',...this.required,['let',bindings,['and',...guards,['begin',hot,...commit,'#t']]]],
                end[1],loop];
        }
    }

    return function(loop,header,context,prefix) {
        try {
            const {locals,captured,host}=context;
            return new Recurrence(locals,captured,host,prefix).lower(loop,header);
        } catch(e) {
            if(e!==reject) throw e;
            return loop;
        }
    };
};
