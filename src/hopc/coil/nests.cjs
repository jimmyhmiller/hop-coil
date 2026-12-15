// Counted integer loop nests. Discharge every guard before entering the
// region. No speculative store can be followed by a jump to the original
// code. The regular per-iteration optimizer still handles the fallback.
'use strict';
const {reciprocal}=require('./division.cjs');
const max=0xffffff;
const discover=Symbol('new destination');
const linear=(key,k=0)=>({terms:new Map(key?[[key,1]]:[]),k});
function combine(a,b,scale=1) {
    const terms=new Map(a.terms);
    for(const [key,c] of b.terms) {
        const value=(terms.get(key)||0)+scale*c;
        if(value) terms.set(key,value); else terms.delete(key);
    }
    return {terms,k:a.k+scale*b.k};
}

module.exports=function({Iteration,check,is,integer,unit}) {
    // Each symbolic variable denotes either an incoming scalar or an
    // induction variable. Substitute inner endpoints first. This retains
    // correlations such as i <= j < i+n implying 0 <= j-i < n.
    class Region {
        constructor(locals,captured,host,prefix,written) {
            Object.assign(this,{locals,captured,host,prefix,written});
            this.inputs=new Set();
            this.arrays=new Map();
            this.forms=new Map();
            this.bounds=new Map();
            this.tests=[];
            this.reads=0;
            this.loops=0;
        }
        scalar(id) {
            this.inputs.add(id);
            this.forms.set(id,linear(id));
            return integer(id,0,max);
        }
        form(id) {
            if(/^-?\d+$/.test(id)) return linear(null,Number(id));
            const e=this.forms.get(id);
            check(e);
            return e;
        }
        endpoint(e,high) {
            for(const [id,b] of [...this.bounds].reverse()) {
                const scale=e.terms.get(id);
                if(!scale) continue;
                e=combine(e,linear(id),-scale);
                e=combine(e,high===(scale>0)?b.high:b.low,scale);
            }
            // All guard arithmetic is exact for the checked inputs.
            let cost=Math.abs(e.k), result=String(e.k);
            for(const [id,c] of e.terms) {
                check(this.inputs.has(id)&&Number.isSafeInteger(c));
                cost+=Math.abs(c)*max;
                const term=Math.abs(c)===1?id:['fx*/wraparound',id,String(Math.abs(c))];
                result=c===1&&result==='0'?id:[c>0?'fx+/wraparound':'fx-/wraparound',result,term];
            }
            check(Number.isSafeInteger(cost));
            return result;
        }
        checkRange(e,size) {
            const low=this.endpoint(e,false), high=this.endpoint(e,true);
            this.tests.push(['%js-index-in-range?',low,size]);
            if(JSON.stringify(low)!==JSON.stringify(high))
                this.tests.push(['%js-index-in-range?',high,size]);
        }
        wrap(fast,slow) {
            check(this.loops>1&&this.reads&&this.written.size&&this.tests.length<80);
            const guards=[], stores=[];
            for(const id of this.inputs) guards.push(['%js-small-index?',id]);
            for(const [id,a] of this.arrays) {
                check(!this.inputs.has(id));
                stores.push([a.data,['%js-elements',id,'array-guard']]);
                guards.push(a.data);
                if(this.written.has(id)) {
                    for(const [other,b] of this.arrays) if(!this.written.has(other))
                        guards.push(['not',['eq?',a.data,b.data]]);
                }
            }
            const lengths=[];
            for(const [id,a] of this.arrays) {
                lengths.push([a.size,this.host('Length',id)]);
                if(a.read) this.tests.push([this.written.has(id)?'%js-small-elements?':'%js-byte-elements?',a.data,a.size]);
            }
            const unique=[...new Map(this.tests.map(t=>[JSON.stringify(t),t])).values()];
            const fail=this.prefix+'-fallback', done=this.prefix+'-done';
            if(process.env.HOP_COIL_TRACE)
                console.error('integer nest:',this.loops,'loops,',this.reads,'loads,',unique.length,'range guards');
            return ['%block',done,['%block',fail,
                ['let',stores,['if',['and',...guards],
                    ['let',lengths,['if',['and',...unique],[done,fast],[fail,'#f']]], [fail,'#f']]]],slow];
        }
    }
    function changedBy(loop) {
        const bound=new Set(), changed=new Set();
        function walk(x) {
            if(!Array.isArray(x)) return;
            if((is(x,'let')||is(x,'let*'))&&Array.isArray(x[1])) for(const [id] of x[1]) bound.add(id);
            if(is(x,'set!')) changed.add(x[1]);
            for(const part of x) walk(part);
        }
        walk(loop);
        for(const id of bound) changed.delete(id);
        return changed;
    }
    class Counted extends Iteration {
        constructor(region,loop,parent) {
            super(region.locals,region.captured,region.host,region.prefix+'-loop-'+region.loops++);
            this.r=region;
            this.parent=parent;
            this.loop=loop;
            this.changed=changedBy(loop);
            this.header=new Map();
            this.snapshots=[];
            this.divisions=new Map();
            this.localIds=new Set();
        }
        name() {
            const id=super.name();
            this.localIds.add(id);
            return id;
        }
        input(name) {
            if(!this.changed.has(name))
                return this.parent?this.parent.evaluate(name):{id:name,input:name};
            if(!this.header.has(name)) {
                const id=this.name();
                this.snapshots.push([id,name]);
                this.header.set(name,{id,variable:name,owner:this});
            }
            return this.header.get(name);
        }
        number(v) {
            if(v.lo!==undefined) return v;
            if(v.input) return this.r.scalar(v.input);
            if(v.owner&&v.owner!==this) return v.owner.number(v);
            check(v.variable);
            if(!v.numeric) {
                const initial=this.parent?this.parent.number(this.parent.evaluate(v.variable)):this.r.scalar(v.variable);
                if(initial.lo<0||initial.hi>max) this.r.checkRange(this.r.form(initial.id),String(max+1));
                v.initial=initial;
                v.numeric=integer(v.id,0,max);
            }
            return v.numeric;
        }
        array(v) {
            check(v.input&&!this.changed.has(v.input));
            if(!this.r.arrays.has(v.input)) this.r.arrays.set(v.input,{data:this.name(),size:this.name(),id:v.input});
            return this.r.arrays.get(v.input);
        }
        // Share the bounded quotient with the corresponding remainder.
        divide(n,d) {
            const key=n.id+':'+d;
            if(this.divisions.has(key)) return this.divisions.get(key);
            const plan=reciprocal(n.hi,d);
            if(!plan) return;
            const x=plan.m==='1'?n.id:['fx*/wraparound',plan.m,n.id];
            const q=integer(this.bind(['fxsrl',x,plan.shift]),0,Math.floor(n.hi/d));
            this.divisions.set(key,q);
            return q;
        }
        binary(op,a,b) {
            if((op==='quotient'||op==='remainder')&&/^[1-9]\d*$/.test(b.id)) {
                const n=this.number(a), d=Number(b.id);
                if(n.lo>=0) {
                    const q=this.divide(n,d);
                    if(q) {
                        if(op==='quotient') return q;
                        const expr=['fx-/wraparound',n.id,['fx*/wraparound',b.id,q.id]];
                        return integer(this.bind(expr),0,Math.min(n.hi,d-1));
                    }
                }
            }
            const v=super.binary(op,a,b);
            if(op==='+'||op==='-') {
                const f=id=>this.r.forms.has(id)||/^-?\d+$/.test(id);
                if(f(a.id)&&f(b.id)) this.r.forms.set(v.id,combine(this.r.form(a.id),this.r.form(b.id),op==='+'?1:-1));
            }
            return v;
        }
        flush() {
            for(const x of this.assignments()) this.steps.push([null,x]);
            this.pending.clear();
        }
        evaluate(x) {
            if(is(x,'do')) {
                this.flush();
                const inner=new Counted(this.r,x,this);
                for(let scope=this;scope;scope=scope.parent)
                    for(const name of inner.changed) check(!scope.bound.has(name));
                this.steps.push([null,inner.compile()]);
                for(const name of inner.changed) {
                    const known=name===inner.induction||inner.header.get(name)?.numeric;
                    const id=this.bind(known?['%fixnum/u',name]:name);
                    if(name===inner.induction) {
                        this.r.forms.set(id,inner.exitValue);
                        this.values.set(name,integer(id,-1,max));
                    } else if(inner.header.get(name)?.numeric) this.values.set(name,integer(id,0,max));
                    else this.values.set(name,{id});
                }
                return {};
            }
            if(is(x,'%js-get')||is(x,'%js-put')) {
                const a=this.array(this.evaluate(x[2]));
                const index=this.number(this.evaluate(x[3]));
                this.r.checkRange(this.r.form(index.id),a.size);
                if(is(x,'%js-get')) {
                    this.r.reads++;
                    a.read=true;
                    const expr=['%fixnum/u',['%vector-ref/u',a.data,index.id]];
                    const hoist=!this.r.written.has(a.id)&&!this.localIds.has(index.id);
                    const id=this.bind(expr,hoist?this.before:this.steps);
                    return integer(id,0,this.r.written.has(a.id)?max:255);
                }
                check(x[6]==='array-guard');
                if(!this.r.written.has(a.id)) {
                    this.r.written.add(a.id);
                    throw discover;
                }
                const value=this.number(this.evaluate(x[4]));
                check(value.lo>=0&&value.hi<=max);
                this.steps.push([null,['%vector-set!/u',a.data,index.id,value.id]]);
                return value;
            }
            check(!is(x,'%js-get-name')&&!is(x,'%js-char-code-at')&&!is(x,'%js-char-at'));
            return super.evaluate(x);
        }
        // Support monotone unit steps. Prove the starting side of the
        // limit so even a zero-trip inner loop has a known exit value.
        analyze(condition) {
            let expr=condition.id, negated=false;
            while(is(expr,'not')) {negated=!negated;expr=expr[1];}
            const post=(is(expr,'eq?')||is(expr,'='))&&!negated&&expr[2]==='0';
            check(post||(negated&&(is(expr,'>')||is(expr,'<'))));
            const variable=[...this.header.values()].find(v=>v.id===expr[1]);
            check(variable?.numeric&&this.steps.length===(post?1:0));
            this.induction=variable.variable;
            this.step=is(expr,'<')?1:-1;
            const first=this.r.form(variable.initial.id), last=this.r.form(expr[2]);
            const distance=this.step===1?combine(last,first,-1):combine(first,last,-1);
            this.r.tests.push(['>=',this.r.endpoint(distance,false),'0']);
            this.r.checkRange(last,String(max+1));
            this.r.forms.set(variable.id,linear(variable.id));
            this.r.bounds.set(variable.id,this.step===1?
                {low:first,high:combine(last,linear(null,-1))}:
                {low:combine(last,linear(null,1)),high:first});
            if(post) {
                const next=this.pending.get(this.induction);
                check(this.pending.size===1&&next&&this.steps[0][0]===next.id);
                const [,op]=this.steps[0];
                check(is(op,'fx-/wraparound')&&op[1]===variable.id&&op[2]==='1');
                this.r.forms.set(next.id,combine(linear(variable.id),linear(null,-1)));
            } else check(!this.pending.size);
            this.exitValue=post?linear(null,-1):last;
        }
        compile() {
            const [,vars,end,...body]=this.loop;
            check(!vars.length&&end.length===2&&unit(end[1])&&this.r.loops<10);
            const condition=this.evaluate(end[0]);
            check(condition.boolean);
            this.analyze(condition);
            this.steps.push([false,[condition.id,['begin',...this.assignments(),[this.end,end[1]]]]]);
            this.sequence(body);
            check(this.steps.length<100);
            for(const [name,v] of this.header) {
                if(!v.numeric) continue;
                const next=this.values.get(name);
                check(next);
                if(name===this.induction) {
                    const delta=combine(this.r.form(next.id),linear(v.id),-1);
                    check(!delta.terms.size&&delta.k===this.step);
                } else check(next.lo>=0&&next.hi<=max);
            }
            let code=['begin',...this.assignments(),end[1]];
            for(const [id,rhs] of this.steps.reverse()) {
                if(id===null) code=['begin',rhs,code];
                else if(id===false) code=['if',rhs[0],rhs[1],code];
                else code=['let',[[id,rhs]],code];
            }
            const snapshots=this.snapshots.map(([id,name])=>
                [id,this.header.get(name).numeric?['%fixnum/u',name]:name]);
            const hot=['%block',this.end,['do',[],['#f',end[1]],['let',snapshots,code]]];
            return this.before.length?['let*',this.before,hot]:hot;
        }
    }
    return function nest(loop,locals,captured,host,prefix,fallback) {
        const written=new Set();
        // Determine the writable arrays before using narrower bounds
        // on read-only inputs. Discovery is monotone and bounded.
        while(written.size<=8) {
            const region=new Region(locals,captured,host,prefix,written);
            try {
                const fast=new Counted(region,loop,null).compile();
                return region.wrap(fast,fallback());
            } catch(e) { if(e!==discover) throw e; }
        }
        check(false);
    };
};
