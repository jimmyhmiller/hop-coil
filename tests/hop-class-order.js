"use strict";
function check(ok) { if (!ok) throw new Error("incorrect class evaluation order"); }
const log=[];
const Parent=new Proxy(class {},{
    get(target,key,receiver) {
        log.push(String(key));
        return Reflect.get(target,key,receiver);
    }
});
function* define() {
    return class extends (yield "heritage") {
        [log.push("first")]() {}
        [yield "second"]() { return super.value; }
        static {log.push("init");}
    };
}
const it=define();
check(it.next().value==="heritage");
check(it.next(Parent).value==="second");
check(log.join()==="prototype,first");
check(it.next("read").done);
check(log.join()==="prototype,first,init");
const bad=define();
bad.next();
let failed=false;
try { bad.next(0); } catch (e) { failed=e instanceof TypeError; }
check(failed && log.length===3);
log.length=0;
class Standard extends Parent {
    [log.push("key")]() { return super.toString(); }
}
check(log.join()==="prototype,key");
