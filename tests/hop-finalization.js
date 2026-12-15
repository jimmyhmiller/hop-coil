"use strict";
// Exercise the Scheme collector and host job queue. ECMAScript does
// not require other hosts to perform a collection before process exit.
const collected=[];
const registry=new FinalizationRegistry(value=>{
    collected.push(value.tag);
    if(collected.length===1)
        Promise.resolve().then(()=>console.log("cleanup",collected.sort().join(",")));
});
function create(key,tag,token) {
    registry.register(key,{tag},token);
}
const token=Symbol("group");
create({a:1},1);
create({a:2},2,token);
create({a:3},3,token);
create(Symbol("child"),4);
const strong={a:5};
create(strong,5);
function allocate() {
    const stuff=[];
    for(let i=0;i<220;i++) stuff.push({x:i*3,y:[i]});
    return stuff.length;
}
console.log(allocate(),registry.unregister(token));
Promise.resolve().then(()=>console.log("first",collected.length,registry.unregister(token),strong.a));
