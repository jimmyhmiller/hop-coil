"use strict";

// ECMA-262 23.2.5.1 allocates the view before consulting object
// sources. A primitive length instead passes through ToIndex first.
for(const C of [Uint8Array,Float64Array,BigInt64Array]) {
    const log=[];
    const target=function(){}.bind(null);
    const proto={};
    Object.defineProperty(target,"prototype",{get(){log.push("prototype");return proto;}});
    const source={
        get [Symbol.iterator](){log.push("iterator");},
        get length(){log.push("length");return 0;}
    };
    const value=Reflect.construct(C,[source],target);
    if(Object.getPrototypeOf(value)!==proto||log.join()!=="prototype,iterator,length")
        throw new Error(C.name+" initialization order "+log);
    log.length=0;
    let error;
    try { Reflect.construct(C,[2**53],target); } catch(e) { error=e; }
    if(!(error instanceof RangeError)||log.length!==0) throw new Error(C.name+" ToIndex");
}

// ECMA-262 25.1.4.1 converts length before AllocateArrayBuffer. A
// representable but excessive allocation gets past prototype lookup.
for(const C of [ArrayBuffer,SharedArrayBuffer]) {
    for(const n of [-1,2**53,7*2**50]) {
        const target=function(){}.bind(null);
        Object.defineProperty(target,"prototype",{get(){throw new EvalError();}});
        let error;
        try { Reflect.construct(C,[n],target); } catch(e) { error=e; }
        if(!(error instanceof (n===7*2**50?EvalError:RangeError))) throw new Error(C.name+" "+n);
    }
}
