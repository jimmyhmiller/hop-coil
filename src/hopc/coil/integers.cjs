// Speculative integer loops on the Scheme output of Hopc. Symbolically
// evaluate one straight-line iteration, recording guards, assignments
// and a final in-bounds store. Nothing is visible until every guard has
// succeeded. A failed iteration restarts in the original Scheme loop.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const {remainder}=require('./division.cjs');
const reject=Symbol('not an integer loop');
const check=x=>{if(!x) throw reject;};
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const ops=new Map(Object.entries({
    '%js-add':'+','%js-sub':'-','%js-mul':'*','%js-mod':'remainder',
    '%js-lt':'<','%js-le':'<=','%js-gt':'>','%js-ge':'>=',
    '%js-equal':'=','%js-strict-equal':'='
}));
const comparison=new Set(['<','<=','>','>=','=']);
const integer=(id,lo,hi)=>{check(Number.isSafeInteger(lo)&&Number.isSafeInteger(hi));return {id,lo,hi};};
const bool=id=>({id,boolean:true});

class Iteration {
    constructor(locals,captured,host,prefix) {
        this.locals=locals;
        this.captured=captured;
        this.host=host;
        this.prefix=prefix;
        this.values=new Map();
        this.bound=new Set();
        this.updated=new Set();
        this.arrays=new Map();
        this.inputs=new Map();
        this.pending=new Map();
        this.steps=[];
        this.guards=new Set();
        this.before=[];
        this.receivers=new Set();
        this.strings=0;
        this.count=0;
        this.arithmetic=0;
        this.loads=0;
        this.end=prefix+'-end';
        this.exit=prefix+'-resume';
    }
    name() {return this.prefix+'-'+this.count++;}
    bind(expression,steps=this.steps) {
        const id=this.name();
        steps.push([id,expression]);
        return id;
    }
    guard(test,steps=this.steps) { steps.push([null,test]); }
    input(name) {
        if(!this.inputs.has(name)) this.inputs.set(name,{input:name,id:this.name()});
        return this.inputs.get(name);
    }
    number(v) {
        if(v.lo!==undefined) return v;
        check((v.input&&!v.field)||v.load);
        if(!v.numeric) {
            v.numeric=integer(v.id,0,0xffffff);
            if(v.load) this.guard(['%js-small-index?',v.id]);
        }
        return v.numeric;
    }
    array(v) {
        check(v.input);
        if(!this.arrays.has(v.input)) this.arrays.set(v.input,{data:this.name(),size:this.name()});
        return this.arrays.get(v.input);
    }
    binary(op,a,b) {
        const x=this.number(a), y=this.number(b);
        if(comparison.has(op)) return bool([op,x.id,y.id]);
        let lo,hi;
        switch(op) {
        case '+': lo=x.lo+y.lo; hi=x.hi+y.hi; break;
        case '-': lo=x.lo-y.hi; hi=x.hi-y.lo; break;
        case '*':
            // A negative operand times zero may produce -0.
            check(x.lo>=0&&y.lo>=0);
            lo=x.lo*y.lo; hi=x.hi*y.hi; break;
        case 'remainder':
            check(x.lo>=0&&y.lo>0);
            lo=0; hi=Math.min(x.hi,y.hi-1); break;
        case 'quotient':
            // Truncation is exact within the safe integer domain.
            check(x.lo>=0&&y.lo>0);
            lo=0; hi=Math.floor(x.hi/y.lo); break;
        default: throw reject;
        }
        this.arithmetic++;
        const fn=op.length===1?'fx'+op+'/wraparound':op;
        // The first operand is untagged by the multiply primitive.
        const args=op==='*'&&/^\d+$/.test(y.id)?[y.id,x.id]:[x.id,y.id];
        const fast=op==='remainder'&&remainder(x.id,x.hi,y.id);
        return integer(this.bind(fast||[fn,...args]),lo,hi);
    }
    // Type dispatch in Hop's typed and generic arms. Only enter a
    // selected arm when all its predicates have acquired real guards.
    assume(x) {
        if(is(x,'and')) { x.slice(1).forEach(v=>this.assume(v)); return; }
        if(is(x,'fixnum?')) { this.number(this.evaluate(x[1])); return; }
        if(is(x,'%js-array?')) { this.array(this.evaluate(x[1])); return; }
        throw reject;
    }
    sequence(xs) {
        let result;
        for(const x of xs) result=this.evaluate(x);
        return result;
    }
    evaluate(x) {
        if(!Array.isArray(x)) {
            if(this.values.has(x)) return this.values.get(x);
            if(this.locals.has(x)) return this.input(x);
            if(x==='#t'||x==='#f') return bool(x);
            check(typeof x==='string'&&/^-?\d+$/.test(x));
            return integer(x,Number(x),Number(x));
        }
        if(unit(x)) return {};
        const h=x[0];
        switch(h) {
        case 'let': case 'let*':
            check(Array.isArray(x[1]));
            // Lexical names have already been made unique by flow.cjs.
            for(const [id,value] of x[1]) {
                this.values.set(id,this.evaluate(value));
                this.bound.add(id);
            }
            return this.sequence(x.slice(2));
        case 'begin': return this.sequence(x.slice(1));
        case 'set!': {
            const v=this.evaluate(x[2]), id=x[1];
            check(this.locals.has(id)&&!this.captured.has(id));
            if(!this.bound.has(id)) {
                this.updated.add(id);
                this.pending.set(id,this.number(v));
            }
            this.values.set(id,v);
            return {};
        }
        case 'if': this.assume(x[1]); return this.evaluate(x[2]);
        case 'not': {
            const v=this.evaluate(x[1]);
            check(v.boolean);
            return bool(['not',v.id]);
        }
        case '%js-truthy': {
            const v=this.evaluate(x[2]);
            return v.boolean?v:bool(['not',['eq?',this.number(v).id,'0']]);
        }
        case '%js-to-number': {
            const arg=this.evaluate(x[2]);
            if(!arg.char) return this.number(arg);
            // Only ASCII decimal digits have this single-unit numeric
            // conversion. In particular, whitespace is not a digit.
            const value=this.binary('-',arg.char,integer('48',48,48));
            this.guard(['%js-index-in-range?',value.id,'10']);
            return integer(value.id,0,9);
        }
        case '%js-get-name': {
            // Only invariant own data slots. The probe never invokes
            // accessors and a miss restarts before the loop's first test.
            const obj=this.evaluate(x[2]).input;
            check(obj&&!this.store);
            this.receivers.add(obj);
            const id=this.bind(this.host('TryField',obj,x[3]),this.before);
            this.guard(['not',['eq?',id,['%js-temporal']]],this.before);
            return {input:id,id,field:true};
        }
        case '%js-char-at': case '%js-char-code-at': {
            const read=x[2];
            check(is(read,'%js-string-method')&&!this.store);
            const source=this.evaluate(read[2]).input;
            check(source&&this.evaluate(x[3]).input===source);
            this.receivers.add(source);
            this.guard(this.host('CheckStringMethod',source,read[3],x[5]),this.before);
            const index=this.number(this.evaluate(x[4]));
            const code=this.bind(['%js-unit-at',source,index.id]);
            this.guard(code);
            this.strings++;
            const value=integer(code,0,65535);
            return h==='%js-char-at'?{char:value}:value;
        }
        case '%js-get': case '%js-put': {
            // Reads see the previous committed store, even for aliased
            // arrays. Reject a second access after a deferred store.
            const a=this.array(this.evaluate(x[2]));
            const i=this.number(this.evaluate(x[3]));
            check(!this.store);
            // Values in an iteration are in SSA form. The deferred
            // store cannot invalidate a preceding bounds check.
            const key=i.id+':'+a.size;
            if(!this.guards.has(key)) {
                this.guard(['%js-index-in-range?',i.id,a.size]);
                this.guards.add(key);
            }
            if(h==='%js-get') {
                this.loads++;
                const value={id:this.bind(['%vector-ref/u',a.data,i.id]),load:true};
                // A hole can invoke an inherited getter even if the
                // loaded value itself would be discarded.
                return this.number(value);
            }
            const value=this.number(this.evaluate(x[4]));
            check(!this.store&&x[6]==='array-guard');
            this.store=['%vector-set!/u',a.data,i.id,value.id];
            this.destination={array:a,index:i.id,value:value.id};
            return value;
        }
        case 'or': {
            check(x.length===3&&is(x[1],'%js-div-int32'));
            const q=this.binary('quotient',this.evaluate(x[1][1]),this.evaluate(x[1][2]));
            if(q.hi<=2147483647) return q;
            return integer(this.bind(this.host('ToInt32',q.id)),-2147483648,2147483647);
        }
        }
        if(ops.has(h)) return this.binary(ops.get(h),this.evaluate(x[2]),this.evaluate(x[3]));
        check(x.length===3&&(comparison.has(h)||['+','-','*'].includes(h)));
        return this.binary(h,this.evaluate(x[1]),this.evaluate(x[2]));
    }
    assignments() {
        return [...this.pending].map(([id,v])=>['set!',id,v.id]);
    }
    emit(steps,body,miss=[this.exit,'#f']) {
        for(let i=steps.length-1;i>=0;i--) {
            const [id,rhs]=steps[i];
            if(id===null) body=['if',rhs,body,miss];
            else if(id===false) body=['if',rhs[0],rhs[1],body];
            else body=['let',[[id,rhs]],body];
        }
        return body;
    }
    // Hoist the pure part of the SSA graph. A speculative load is safe
    // only after its bounds guard and a non-alias check against the one
    // mutated backing vector. A failed hoisted guard restarts the original
    // loop before its first iteration, including the zero-trip case.
    schedule(invariant,changing) {
        const stable=new Set(invariant.map(([id])=>id).filter(Boolean));
        const available=id=>typeof id==='string'&&(stable.has(id)||/^-?\d+$/.test(id));
        const destination=this.store[1], disjoint=new Set();
        let moved=0;
        for(const step of this.steps) {
            const [id,expr]=step;
            if(id===false||!Array.isArray(expr)||is(expr,'%js-store-index?')||!expr.slice(1).every(available)) {
                changing.push(step);
                continue;
            }
            if(is(expr,'%vector-ref/u')) {
                const src=expr[1];
                if(src===destination) {changing.push(step); continue;}
                if(!disjoint.has(src)) {
                    this.guard(['not',['eq?',src,destination]],invariant);
                    disjoint.add(src);
                }
                moved++;
            }
            invariant.push(step);
            if(id) stable.add(id);
        }
        return moved;
    }
    // A fresh array followed by a complete descending fill needs one
    // initialization pass. Prove that the final failed loop test also
    // decrements the counter, leaving -1 even for a zero-length array.
    initialize(init,loop,visit) {
        check(is(init,'begin')&&init.length===3&&is(init[1],'set!')&&init[1][1]===init[2]);
        const [,array,alloc]=init[1];
        check(is(alloc,'%js-new-array')&&this.locals.has(array)&&!this.captured.has(array));
        const size=alloc[2];
        const counter=is(size,'begin')?size.at(-1):size;
        check(array!==counter&&this.locals.has(counter)&&!this.captured.has(counter));
        const [,variables,end,...body]=loop;
        check(variables.length===0&&end.length===2&&unit(end[1]));
        const condition=this.evaluate(end[0]);
        check(condition.boolean&&is(condition.id,'not')&&is(condition.id[1],'not'));
        const test=condition.id[1][1];
        const old=this.inputs.get(counter)?.id;
        check(old&&is(test,'eq?')&&test[1]===old&&test[2]==='0');
        const next=this.pending.get(counter)?.id;
        check(next&&this.steps.length===1);
        const [id,update]=this.steps[0];
        check(id===next&&is(update,'fx-/wraparound')&&update[1]===old&&update[2]==='1');
        this.sequence(body);
        const a=this.arrays.get(array);
        check(a&&this.inputs.size===2&&!this.inputs.get(array).numeric&&
            this.arrays.size===1&&!this.before.length&&!this.loads&&this.steps.length===2&&
            this.updated.size===1&&this.pending.get(counter)?.id===next);
        const [guard,limit]=this.steps[1];
        check(guard===null&&is(limit,'%js-index-in-range?')&&limit[1]===next&&limit[2]===a.size);
        const dest=this.destination;
        check(dest&&dest.array===a&&dest.index===next&&/^-?\d+$/.test(dest.value));
        const count=this.name(), filled=this.name();
        if(process.env.HOP_COIL_TRACE) console.error('array fill: counted initialization');
        return ['let*',[[count,visit(size)],[filled,['%js-filled-array',count,alloc[3],dest.value,'array-guard']]],
            ['if',filled,['begin',['set!',array,filled],['set!',counter,'-1'],end[1]],
                ['begin',['set!',array,[alloc[0],alloc[1],count,...alloc.slice(3)]],visit(loop)]]];
    }
    // A linear scan and its destination both advance by one. The end
    // comparison must be pure, and all other inputs remain invariant.
    // Publish the completed prefix on *both* exits. The original loop
    // then sees the first uncommitted position if a conversion failed.
    stream(loop,condition) {
        check(is(condition,'not'));
        const [cmp,source,limit]=condition[1];
        check(cmp==='<'||cmp==='<=');
        const [array,a]=this.arrays.entries().next().value;
        const {index,value}=this.destination;
        check(!this.updated.has(array));
        const before=this.before.slice(), changing=[], counters=new Map();
        for(const [name,v] of this.inputs) {
            if(!v.numeric) continue;
            this.guard(['%js-small-index?',name],before);
            if(!this.updated.has(name)) {
                before.push([v.id,name]);
                continue;
            }
            const next=this.pending.get(name).id;
            const expr=this.steps.find(([id])=>id===next)?.[1];
            check(is(expr,'fx+/wraparound')&&expr[1]===v.id&&expr[2]==='1');
            counters.set(v.id,name);
            changing.push([v.id,['%fixnum/u',name]]);
        }
        check(counters.size===this.updated.size&&counters.has(source)&&counters.has(index));
        const stable=[...this.inputs].some(([name,v])=>v.id===limit&&v.numeric&&!this.updated.has(name));
        check(stable||(/^\d+$/.test(limit)&&Number(limit)<=0xffffff));
        const begin=counters.get(source), dest=counters.get(index);
        const stop=this.bind(cmp==='<'?limit:['fx+/wraparound',limit,'1'],before);
        this.guard(['<',begin,stop],before);
        let unit;
        for(const [id,expr] of this.steps.slice(1)) {
            if(is(expr,'%js-unit-at')) {
                check(expr[2]===source&&!unit&&this.receivers.has(expr[1]));
                unit=id;
                this.guard(['<=',stop,['string-length',expr[1]]],before);
                changing.push([id,['%js-unit/u',expr[1],expr[2]]]);
            } else if(id===null) {
                if(unit&&expr===unit) continue;
                check(is(expr,'%js-index-in-range?'));
                if(expr[2]!==a.size) changing.push([id,expr]);
                else check(expr[1]===index);
            } else {
                check(is(expr,'fx+/wraparound')||is(expr,'fx-/wraparound')||is(expr,'fx*/wraparound'));
                changing.push([id,expr]);
            }
        }
        check(unit);
        const end=['fx+/wraparound',dest,['fx-/wraparound',stop,begin]];
        before.push([a.data,['%js-output',array,dest,end,'array-guard']]);
        this.guard(a.data,before);
        const leave=this.name(), result=this.name();
        const commit=['begin',['%js-store-immediate!/u',a.data,index,value],...this.assignments()];
        const hot=['do',[],[['>=',['%fixnum/u',begin],stop],'#t'],
            this.emit(changing,commit,[leave,'#f'])];
        const run=['let',[[result,['%block',leave,hot]]],['%js-commit-output!/u',array,dest],
            ['if',result,[this.end,loop[2][1]],[this.exit,'#f']]];
        if(process.env.HOP_COIL_TRACE)
            console.error('counted string loop:',this.arithmetic,'operations');
        return ['%block',this.end,['%block',this.exit,this.emit(before,run)],loop];
    }
    lower(loop) {
        const [,variables,end,...body]=loop;
        check(variables.length===0&&end.length===2&&unit(end[1]));
        const condition=this.evaluate(end[0]);
        check(condition.boolean&&!this.store);
        const simple=!this.steps.length&&!this.pending.size;
        const finish=['begin',...this.assignments(),[this.end,end[1]]];
        this.steps.push([false,[condition.id,finish]]);
        this.sequence(body);
        check(this.store&&this.arithmetic&&this.arrays.size&&this.steps.length<80);
        for(const name of this.receivers) check(!this.updated.has(name));
        const invariant=this.before,changing=[];
        // An output-only array can also grow. No loaded array element
        // depends on its storage, so it is safe to reload the vector at
        // the commit point. Rejected growth must leave the array alone.
        const grow=this.strings>0&&this.loads===0&&this.arrays.size===1;
        if(grow&&simple&&this.strings===1) {
            try { return this.stream(loop,condition.id); }
            catch(e) { if(e!==reject) throw e; }
        }
        for(const [name,v] of this.inputs) {
            if(!v.numeric) continue;
            const steps=this.updated.has(name)?changing:invariant;
            steps.push([v.id,name]);
            this.guard(['%js-small-index?',v.id],steps);
        }
        for(const [name,a] of this.arrays) {
            check(!this.updated.has(name));
            invariant.push([a.data,['%js-elements',name,'array-guard']]);
            this.guard(a.data,invariant);
            if(grow) {
                const {array,index,value}=this.destination;
                check(a===array);
                this.steps=this.steps.filter(([,expr])=>!is(expr,'%js-index-in-range?')||expr[2]!==a.size);
                this.guard(['%js-store-index?',name,index,value]);
            } else {
                invariant.push([a.size,this.host('Length',name)]);
                this.guard(['fixnum?',a.size],invariant);
            }
        }
        const moved=this.schedule(invariant,changing);
        const commit=['begin',...(grow?[]:[this.store]),...this.assignments(),end[1]];
        const hot=['do',[],['#f',end[1]],this.emit(changing,commit)];
        if(process.env.HOP_COIL_TRACE)
            console.error('integer loop:',this.loads,'loads,',this.arithmetic,'operations,',this.arrays.size,'arrays,',moved,'hoisted,',this.strings,'string loads');
        return ['%block',this.end,['%block',this.exit,this.emit(invariant,hot)],loop];
    }
}
const nest=require('./nests.cjs')({Iteration,check,is,integer,unit});
module.exports=function lowerIntegerLoops(forms,{locals,captured,host}) {
    let count=0;
    const nested=x=>Array.isArray(x)&&(is(x,'do')||x.some(nested));
    function visit(x) {
        if(!Array.isArray(x)) return x;
        const start=is(x,'begin')?1:is(x,'let')||is(x,'let*')||is(x,'lambda')||is(x,'%block')?2:0;
        if(start&&x.slice(start+1).some(y=>is(y,'do'))) {
            const result=x.slice(0,start).map(visit);
            for(let i=start;i<x.length;i++) {
                if(is(x[i],'begin')&&is(x[i+1],'do')) {
                    try {
                        const init=new Iteration(locals,captured,host,'init-'+count++);
                        result.push(init.initialize(x[i],x[i+1],visit));
                        i++;
                        continue;
                    } catch(e) { if(e!==reject) throw e; }
                }
                result.push(visit(x[i]));
            }
            return result;
        }
        if(is(x,'do')) {
            if(x.slice(3).some(nested)) {
                try { return nest(x,locals,captured,host,'int-nest-'+count++,()=>x.map(visit)); }
                catch(e) { if(e!==reject) throw e; }
            }
            try { return new Iteration(locals,captured,host,'int-loop-'+count++).lower(x); }
            catch(e) { if(e!==reject) throw e; }
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
};

module.exports.callbackLoop=require('./recurrences.cjs')({Iteration,check,is,unit,reject});
