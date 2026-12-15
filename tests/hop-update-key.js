"use strict";
// https://tc39.es/ecma262/#sec-getvalue
for (const name of ['n', Symbol('n')]) {
    let calls=0;
    const k={[Symbol.toPrimitive](hint){
        if(hint!=='string'||++calls!==1) throw Error("unexpected property key conversion");
        return name;
    }};
    const a={[name]:5};
    const old=a[k]++;
    if(calls!==1||old!==5||a[name]!==6) throw Error("postfix reference");
    calls=0;
    if(--a[k]!==5||a[name]!==5||calls!==1) throw Error("prefix reference");
    calls=0;
    let invoked=false;
    try { null[(invoked=true,k)]++; } catch(e) {
        if(!(e instanceof TypeError)) throw e;
    }
    if(!invoked||calls!==0) throw Error("null base");
}
