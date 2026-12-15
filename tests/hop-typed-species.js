"use strict";
// A length-tracking subarray omits its length argument. The observable
// argument count differs from passing undefined to @@species.
for (const C of [Uint8Array,Float64Array,BigInt64Array]) {
    const w=C.BYTES_PER_ELEMENT;
    const buffer=new ArrayBuffer(4*w,{maxByteLength:10*w});
    const view=new C(buffer);
    const counts=[];
    view.constructor={[Symbol.species]:function(...args) {
        counts.push(args.length);
        return new C(...args);
    }};
    const open=view.subarray(1);
    const auto=view.subarray(2,undefined);
    const fixed=view.subarray(1,4);
    buffer.resize(7*w);
    if(counts.join()!=="2,2,3"||open.length!==6||auto.length!==5||fixed.length!==3)
        throw new Error(C.name+" subarray species arguments");
}
