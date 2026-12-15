"use strict";
// Retain more records than fit in a nursery. Some fields are
// immediate, some refer to the input and some are freshly boxed.
function append(out,source,owner,n) {
    for(let i=0;i<n;i++) out.push({id:i, source:source[i%4], owner, code:i%13});
}
function fractional(out,n) {
    for(let i=0;i<n;i++) out.push({id:i, part:i/17});
}
const items=[];
let previous;
for(let pass=0;pass<5;pass++) {
    const owner={pass};
    const keys=[1,"hello",{value:pass},null];
    append(items,keys,owner,70003);
    const start=items.length-70003;
    console.log(items[start+2].source===keys[2],items[start].owner===owner);
    items[start+1].next=previous;
    previous=items[start+2];
    previous.source.changed=true;
}
const floats=[];
fractional(floats,77001);
let sum=0;
for(let i=0;i<items.length;i++) {
    const v=items[i];
    if(v.owner.pass*70003+v.id!==i) throw new Error("corrupt index");
    if(v.id%4===2&&(!v.source.changed||v.source.value!==v.owner.pass))
        throw new Error("corrupt reference");
    if(v.id===1&&v.owner.pass&&v.next.owner.pass+1!==v.owner.pass)
        throw new Error("corrupt update");
    sum+=v.code;
}
for(let i=0;i<floats.length;i++) if(floats[i].part!==i/17) throw new Error("corrupt double");
console.log(items.length, floats.length, sum);
