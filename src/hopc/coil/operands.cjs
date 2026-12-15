'use strict';
// Host operations with many operands (notably large literals) cannot
// keep every partial result live in a Scheme call frame. The private
// vector is rooted while successive JS operands are evaluated in order.
function argumentVector(args) {
    if(args.length<=64) return ['vector',...args];
    const dst='host-operands';
    return ['let',[[dst,['make-vector',String(args.length),'#f']]],
        ...args.map((arg,i)=>['vector-set!',dst,String(i),arg]),dst];
}

// Decode only operand forms emitted by primitive(). Metadata analysis
// needs to see keys in a long descriptor just as it does for short ones.
function metadataOperands(call) {
    const arity=Number(call[1])&7;
    if(arity!==7) return call.slice(2,2+arity);
    const vector=call[2];
    if(vector[0]==='vector') return vector.slice(1);
    const [kind,bindings]=vector;
    const [name,alloc]=bindings[0];
    const stores=vector.slice(2,-1);
    if(kind!=='let'||bindings.length!==1||alloc[0]!=='make-vector'||
       Number(alloc[1])!==stores.length||vector.at(-1)!==name)
        throw Error('invalid host metadata vector');
    return stores.map(([op,dst,index,value],i)=>{
        if(op!=='vector-set!'||dst!==name||index!==String(i))
            throw Error('invalid host metadata store');
        return value;
    });
}
module.exports={argumentVector,metadataOperands};
