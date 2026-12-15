// Reject a whole group of alternatives with one checked character load.
// Only the miss path is shared. On a possible match the selected code may
// change the cursor, invoke a getter, or return false, so run the original
// sequence of alternatives with fresh loads and normal short-circuiting.
'use strict';
const rewriteChildren=require('./rewrite.cjs');
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
function plan(group,known) {
    const units=[], copies=new Set();
    let probe;
    function tests(x,id) {
        if(is(x,'or')) return x.length>1&&x.slice(1).every(v=>tests(v,id));
        if(!is(x,'%js-number-eq?')||x[1]!==id||!/^\d+$/.test(x[2])||+x[2]>65535) return false;
        units.push(+x[2]);
        return true;
    }
    const pure=x=>known.has(x)||copies.has(x)||typeof x==='string'&&
        (x==="'()"||x==='#t'||x==='#f'||x.startsWith('"')||/^-?\d+$/.test(x));
    function term(x,conditional=false) {
        if(is(x,'or')) return x.length>1&&x.slice(1).every(v=>term(v,conditional));
        if(is(x,'and')&&x.length===3&&pure(x[1])) return term(x[2],true);
        if(is(x,'%js-truthy')) return term(x[2],conditional);
        if(!(is(x,'let')||is(x,'let*'))||!Array.isArray(x[1])||x.length!==3||!x[1].length)
            return false;
        // Leading cell copies have no effects. Do not move a probe out
        // of the scope of a local on which the probe itself depends.
        const [id,rhs]=x[1].at(-1);
        if(!x[1].slice(0,-1).every(([,v])=>pure(v))) return false;
        if(pure(rhs)) {
            for(const [k] of x[1]) copies.add(k);
            return term(x[2],conditional);
        }
        if(!is(rhs,'or')||!is(rhs[1],'%js-field-unit')||rhs[1][6]!=='0') return false;
        const read=rhs[1];
        if(read.some(v=>copies.has(v))) return false;
        if(probe&&read.some((operand,i)=>i!==7&&operand!==probe[i])) return false;
        if(!probe||!conditional) probe=read;
        const branch=x[2];
        return is(branch,'if')&&branch[3]==='#f'&&tests(branch[1],id);
    }
    if(!term(group)||!probe||units.length<2||units.length>32) return;
    return {probe,units};
}
module.exports=function alternatives(forms,{locals,integerMask}) {
    const known=new Set(locals.keys());
    for(const x of forms) if(is(x,'define')&&typeof x[1]==='string') known.add(x[1]);
    let count=0;
    function visit(x) {
        if(!Array.isArray(x)) return x;
        if(is(x,'or')) {
            const hit=plan(x,known);
            if(hit) {
                const id='lookahead-'+count++;
                return ['and',['let',[[id,hit.probe]],
                    ['or',['not',id],integerMask(id,hit.units)]],x];
            }
        }
        return rewriteChildren(x,visit);
    }
    const result=forms.map(visit);
    if(count&&process.env.HOP_COIL_TRACE) console.error('shared alternative tests:',count);
    return result;
};
