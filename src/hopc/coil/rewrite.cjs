'use strict';
// Immutable Scheme tree rewrite. Most pass-specific patterns are rare.
// Visit every child in order, but allocate only along changed paths.
// This is deliberately separate from Array.map for passes that mutate
// their result or attach identity-dependent analysis to every node.
module.exports=function rewriteChildren(node,visit) {
    let out;
    for(let i=0;i<node.length;++i) {
        const value=visit(node[i],i,node);
        if(!out && value!==node[i]) out=node.slice(0,i);
        if(out) out.push(value);
    }
    return out || node;
};
