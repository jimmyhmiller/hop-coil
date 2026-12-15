"use strict";
// Current ECMA-262 iterator operations and promise semantics which
// differ from, or are not available in, the reference Node version.
function check(x) {if(!x) throw new Error("unexpected result");}
const p=Promise.resolve(1);
check(Promise.try(()=>p)===p);
const order=[];
class Task extends Promise {
    constructor(executor){order.push("constructor");super(executor);}
}
const q=Task.try(()=>{order.push("callback");return 2;});
check(q instanceof Task&&order.join()==="callback,constructor");
check(Task.try(()=>q)===q);
const calls=[];
const dispose=(async function*(){}())[Symbol.asyncDispose];
const disposed=dispose.call({return(){calls.push(arguments.length);return Promise.resolve(9);}});
check(calls.length===1&&calls[0]===0);
disposed.then(v=>check(v===undefined));
function from(xs){return Iterator.from(xs);}
check(from([1,NaN]).includes(NaN));
check(!from([1,2,3]).includes(2,2));
check(from([null,2,undefined]).join("-")==="-2-");
check(JSON.stringify(from([1,2,3,4,5]).chunks(2).toArray())==="[[1,2],[3,4],[5]]");
check(JSON.stringify(from([1,2,3,4]).windows(2).toArray())==="[[1,2],[2,3],[3,4]]");
check(JSON.stringify(from([1,2]).windows(3,"allow-partial").toArray())==="[[1,2]]");
check(JSON.stringify(Iterator.zip([[1,2],[4]],{mode:"longest",padding:[7,8]}).toArray())==="[[1,4],[2,8]]");
const key=Symbol();
const row=Iterator.zipKeyed({x:[1],[key]:[3],missing:undefined}).next().value;
check(Object.getPrototypeOf(row)===null&&row.x===1&&row[key]===3&&!("missing" in row));
const closed=[];
function* counted(id,n) {try{for(let i=0;i<n;i++) yield i;}finally{closed.push(id);}}
try {Iterator.zip([counted(1,2),counted(2,1),counted(3,2)],{mode:"strict"}).toArray();check(false);}
catch(e){check(e instanceof TypeError&&closed.join()==="2,3,1");}
