'use strict';
// Extremely large initialization procedures can have tens of thousands
// of operations and closures. Separate long runs of effects into local
// procedures so the backend can allocate their registers independently.
// Do not split lexical exits, internal definitions or a body's tail.
const rewriteChildren=require('./rewrite.cjs');
module.exports=function outline(forms) {
    const limit=8192, target=768;
    let serial=0;
    function weight(x) {
        if(!Array.isArray(x)) return 0;
        if(x[0]==='lambda') return 4;
        if(x[0]==='quote') return 1;
        let n=1;
        for(const child of x) n+=weight(child);
        return n;
    }
    function large(body) {
        let n=0;
        for(const x of body) if((n+=weight(x))>=limit) return true;
        return false;
    }
    function declares(x) {
        return Array.isArray(x) && (x[0]==='define' || x[0]==='begin' && x.some(declares));
    }
    function visit(x,split) {
        if(!Array.isArray(x)||x[0]==='quote') return x;
        const k=x[0];
        // %block contains jumps to labels in the current procedure.
        if(k==='%block') split=false;
        // Inline iteration has already been expanded into its enclosing
        // scope. A remaining lambda starts a fresh lexical jump scope.
        if(k==='lambda') split=large(x.slice(2));
        const y=rewriteChildren(x,child=>visit(child,split));
        if(!split) return y;
        const offset=k==='lambda'?2:k==='begin'?1:
            k==='let'||k==='let*'||k==='letrec'||k==='letrec*'?
                typeof x[1]==='string'?3:2:0;
        if(!offset||y.length<=offset+1) return y;
        for(let i=offset;i<y.length;i++) if(declares(y[i])) return y;
        let size=0,start=offset,result;
        for(let i=start;i<y.length-1;i++) {
            const expr=y[i];
            size+=weight(expr);
            if(size<target) continue;
            if(!result) result=y.slice(0,offset);
            const id='effect-group-'+serial++;
            result.push(['let',[[id,['lambda',[],...y.slice(start,i+1)]]],[id]]);
            start=i+1;
            size=0;
        }
        return result?result.concat(y.slice(start)):y;
    }
    return forms.map(x=>visit(x,false));
};
