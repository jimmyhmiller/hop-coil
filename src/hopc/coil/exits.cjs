// Hop models switch fallthrough with zero-argument Scheme procedures.
// A terminal throw or escape can leave an unreachable invocation of
// the next case. Drop that suffix before counting procedure uses, then
// recover lexical exits exposed by single-use procedure inlining.
'use strict';
const is=(x,h)=>Array.isArray(x)&&x[0]===h;
const lets=new Set(['let','let*','letrec','letrec*']);
module.exports=function exits(ops) {
    const host=(x,op)=>is(x,'%host')&&(+x[1]>>3)===ops.get(op);
    function terminal(x) {
        if(!Array.isArray(x)) return false;
        if(host(x,'Escape')||host(x,'Throw')) return true;
        if(is(x,'begin')||lets.has(x[0])&&Array.isArray(x[1])) return terminal(x.at(-1));
        return is(x,'if')&&x.length===4&&terminal(x[2])&&terminal(x[3]);
    }
    function prune(x) {
        if(!Array.isArray(x)) return x;
        const seq=x.map(prune);
        if(is(seq,'cond')) {
            // Several labels may call the same zero-argument fallthrough
            // procedure. Join only adjacent tests, retaining left-to-right
            // short circuiting and one invocation of the selected arm.
            // A single remaining use can now be beta-reduced before we
            // decide whether the surrounding escape crosses a closure.
            const arms=['cond'];
            for(const arm of seq.slice(1)) {
                const prev=arms.at(-1);
                if(arms.length>1&&arm.length===2&&prev.length===2&&arm[0]!=='else'&&
                   Array.isArray(arm[1])&&arm[1].length===1&&typeof arm[1][0]==='string'&&
                   is(prev[1],arm[1][0])&&prev[1].length===1) {
                    if(!is(prev[0],'or')) prev[0]=['or',prev[0]];
                    prev[0].push(arm[0]);
                } else arms.push(arm);
            }
            return arms;
        }
        if(!is(seq,'begin')||seq.some(v=>is(v,'define'))) return seq;
        const last=seq.findIndex(terminal);
        if(last<1||last===seq.length-1) return seq;
        return last===1?seq[1]:seq.slice(0,last+1);
    }
    function localize(x) {
        if(!Array.isArray(x)) return x;
        const node=x.map(localize);
        if(!host(node,'Block')||!is(node[2],'lambda')||node[2][1].length!==1) return node;
        const [, [id],...body]=node[2];
        // Lexical variables have unique names here. An escaping use or a
        // nested function still requires the original dynamic boundary.
        // Keep dynamic unwinding if an iterator could need IteratorClose.
        let ok=true;
        function rewrite(v,inside=false) {
            if(!Array.isArray(v)) {
                if(v===id) ok=false;
                return v;
            }
            if(host(v,'Escape')&&v[2]===id) {
                if(inside) ok=false;
                return [id,rewrite(v[3],inside)];
            }
            if(is(v,'%js-open-iterator')) ok=false;
            const scope=inside||is(v,'lambda')||is(v,'define')||
                is(v,'let')&&typeof v[1]==='string';
            return v.map(part=>rewrite(part,scope));
        }
        const result=body.map(v=>rewrite(v));
        if(!ok) return node;
        if(process.env.HOP_COIL_TRACE) console.error('local escape:',id);
        return ['%block',id,...result];
    }
    return {prune,localize};
};
