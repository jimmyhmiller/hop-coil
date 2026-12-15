// SetIntegrityLevel visits every own key. Hiding a parameter index
// cannot exclude it from sealing or freezing.
function capture(x) {
    return {args:arguments,write(v){x=v;}};
}
for(const lock of [Object.seal,Object.freeze]) {
    const {args,write}=capture(42);
    Object.defineProperty(args,0,{enumerable:false});
    lock(args);
    const desc=Object.getOwnPropertyDescriptor(args,0);
    if(desc.configurable||desc.enumerable||desc.value!==42||
       !Object.isSealed(args)||Reflect.deleteProperty(args,0))
        throw new Error("non-enumerable arguments property escaped "+lock.name);
    write(19);
    if(args[0]!== (lock===Object.seal?19:42)) throw new Error("parameter map after "+lock.name);
}

// Changing enumerability alone preserves the parameter map.
const {args,write}=capture(1);
Object.defineProperty(args,0,{enumerable:false});
Object.defineProperty(args,0,{enumerable:true});
write(2);
if(args[0]!==2) throw new Error("changing enumerability lost parameter");
