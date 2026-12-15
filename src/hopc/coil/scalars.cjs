// Translate a side-effect-free numeric loop to a tail-recursive Scheme
// loop. Values carried around the back edge are doubles, including values
// which start as small integers and become fractional on a later trip.
// All JS inputs are guarded before entry. The original loop handles
// coercions, BigInts, and any other case which could call user code.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const {Region,is,check,numeric,reject}=require('./numeric.cjs').symbolic;
const predicates={
    '<':'%lt','<=':'%le','>':'%gt','>=':'%ge','=':'%eq',
    '%js-lt':'%lt','%js-le':'%le','%js-gt':'%gt','%js-ge':'%ge',
    '%js-equal':'%eq','%js-strict-equal':'%eq'
};
const unit=x=>is(x,'if')&&x.length===3&&x[1]==='#f'&&x[2]==='#f';
const number=x=>['%flonum-check',['inexact',x]];

class Scalar extends Region {
    tests=new Map();
    evaluate(x,env) {
        if(Array.isArray(x)&&Object.hasOwn(predicates,x[0])) {
            const i=x[0].startsWith('%js-')?2:1;
            const a=this.evaluate(x[i],env),b=this.evaluate(x[i+1],env);
            check(numeric(a)&&numeric(b));
            const test=[predicates[x[0]],this.operand(a),this.operand(b)];
            const id=test.join(':');
            if(!this.tests.has(id)) this.tests.set(id,{test});
            return this.tests.get(id);
        }
        // The outer loop is translated once. Never simulate a nested
        // loop or a user call based on guesses about its trip count.
        check(!is(x,'do'));
        return super.evaluate(x,env);
    }
    condition(x,env) {
        if(is(x,'not')||is(x,'and')||is(x,'or'))
            return [x[0],...x.slice(1).map(v=>this.condition(v,env))];
        const v=this.evaluate(x,env);
        check(v?.test);
        return v.test;
    }
    translate(loop) {
        check(loop[1].length===0&&loop[2].length===2&&unit(loop[2][1]));
        const {locals,globals,host}=this.context;
        const env=new Map(),inputs=new Map(),internal=new Set();
        function collect(x) {
            if(!Array.isArray(x)) {
                if((locals.has(x)||globals.has(x))&&!inputs.has(x)&&!internal.has(x)) {
                    const value={kind:'number',id:'input-'+inputs.size};
                    inputs.set(x,value);
                    env.set(x,{value});
                }
                return;
            }
            if(is(x,'let')||is(x,'let*')) {
                check(Array.isArray(x[1]));
                for(const [id] of x[1]) internal.add(id);
            }
            check(x===loop||!is(x,'do'));
            x.forEach(collect);
        }
        collect(loop);
        check(inputs.size&&inputs.size<=24);
        this.pure++;
        const stop=this.condition(loop[2][0],env);
        this.pure--;
        const testTerms=this.terms.size;
        this.sequence(loop.slice(3),env);
        const state=[],fixed=[],next=[],commit=[];
        for(const [name,initial] of inputs) {
            const value=env.get(name).value;
            check(numeric(value));
            const pair=[initial.id,number(name)];
            if(initial===value) fixed.push(pair);
            else {
                state.push(pair);
                next.push(this.operand(value));
                commit.push(['set!',name,initial.id]);
            }
        }
        const ops=[...this.terms.values()];
        // Small integer induction alone is better left to the fixnum path.
        check(state.length&&ops.some(t=>['*','/','sqrt'].includes(t.op)));
        const bind=terms=>terms.map(t=>[t.id,this.expression(t)]);
        const guard=['and',...[...inputs.keys()].map(x=>['or',['fixnum?',x],['flonum?',x]])];
        if(this.sqrt) guard.push(host('StandardSqrt'));
        const again=['let*',bind(ops.slice(testTerms)),['repeat',...next]];
        const step=['let*',bind(ops.slice(0,testTerms)),['if',stop,['begin',...commit,loop[2][1]],again]];
        const fast=['let',fixed,['let','repeat',state,step]];
        if(process.env.HOP_COIL_TRACE)
            console.error('scalar loop:',state.length,'variables,',ops.length,'operations');
        return ['if',guard,fast,loop];
    }
}
module.exports=function scalars(forms,{locals,ops,host}) {
    const globals=new Set(forms.filter(x=>is(x,'define')&&typeof x[1]==='string').map(x=>x[1]));
    const context={locals,globals,names:[...ops.keys()],functions:new Map(),host};
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'do')) {
            try {return new Scalar(context).translate(x);}
            catch(e) {if(e!==reject) throw e;}
        }
        return rewriteChildren(x,visit);
    }
    return forms.map(visit);
};
