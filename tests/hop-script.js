// Run as a script so top-level var declarations belong to the global object.
var outward=1;
const hidden=10;
let n=0;
function set() {
    this.outward+=2;
    return outward;
}
console.log(this===globalThis,outward,this.outward,set.call(this),this.outward);
console.log(this.hidden,this.n,hidden,n);
console.log(eval("var created=outward+hidden; typeof\u00a0created"),created,this.created);
console.log(eval("var created; created"),Object.getOwnPropertyDescriptor(this,"created").configurable);
console.log(eval('"use strict"; var another=8; another'),typeof another,this.another);
console.log(Object.getOwnPropertyDescriptor(this,"outward").configurable,Reflect.deleteProperty(this,"outward"));
const before=set;
this.set=function(){return 9;};
console.log(before===set,set(),Reflect.deleteProperty(this,"created"),typeof created);
const savedObject=Object;
const savedJSON=JSON;
function Replacement(){}
this.Object=Replacement;
this.JSON={stringify(){return "overridden";}};
console.log(Object===Replacement,JSON===savedJSON,JSON.stringify(1));
this.Object=savedObject;
this.JSON=savedJSON;
console.log(Object===savedObject,JSON===savedJSON);
const savedSymbol=Symbol;
this.Symbol={iterator:4,toStringTag:"tag",species:"species",hasInstance:8};
console.log(Symbol.iterator,Symbol.toStringTag,Symbol.species,Symbol.hasInstance);
this.Symbol=savedSymbol;
const savedArray=Array, savedView=Uint8Array;
this.Array=class { constructor(x){ this.x=x; } };
this.Uint8Array=this.Array;
console.log(new Array(22).x,new Uint8Array(10).x);
this.Array=savedArray;
this.Uint8Array=savedView;
// The array brand can remain known while writes change the storage class.
var sparse=[];
sparse[100]=1;
sparse[99999]="";
sparse[5555]=5.5;
sparse[123456]="tail";
console.log(sparse[5555],sparse.indexOf(5.5),sparse.length,Object.keys(sparse).join());
// The compiler cannot infer argument types from direct calls when a
// declaration is reachable through the global object.
var defaults=0;
function* fromGlobal(a=++defaults,b=++defaults,c=++defaults,d=++defaults) {
    yield [a,b,c,d,defaults];
}
console.log(JSON.stringify(this.fromGlobal(false,"",0,null).next().value));
function lexicalReceiver(){return ()=>()=>this;}
console.log(lexicalReceiver()()()===globalThis,lexicalReceiver.call(123)()() instanceof Number);
// Indirect eval must use the script's global lexical environment.
function indirect(hidden) {
    const alias=eval;
    console.log(alias("hidden + 1"),(0,eval)("hidden + 2"));
    console.log(eval("var anotherAlias = eval; anotherAlias('hidden + 3')"));
}
indirect(99);
// A cached lookup must distinguish a present undefined from an absent
// binding. Accessors and inherited properties still use the global receiver.
function readMaybe() { "use strict"; return maybe; }
function writeMaybe(x) { "use strict"; return maybe=x; }
function attempt(f) {
    try { return f(); } catch(e) { return e.name; }
}
globalThis.maybe=undefined;
console.log(attempt(readMaybe),writeMaybe(2),readMaybe());
delete globalThis.maybe;
console.log(attempt(readMaybe),attempt(()=>writeMaybe(3)),typeof maybe);
let seen=[];
const descriptor={
    configurable:true,
    get(){ seen.push(this===globalThis); return 4; },
    set(x){ seen.push(this===globalThis,x); }
};
const parent=Object.getPrototypeOf(globalThis);
Object.defineProperty(parent,"maybe",descriptor);
console.log(readMaybe(),writeMaybe(5),readMaybe(),seen.join());
delete parent.maybe;
Object.defineProperty(globalThis,"maybe",descriptor);
console.log(writeMaybe(6),readMaybe(),seen.join());
Object.defineProperty(globalThis,"maybe",{value:7,writable:true});
console.log(readMaybe(),writeMaybe(8),readMaybe());
Object.defineProperty(globalThis,"maybe",{writable:false});
console.log(attempt(()=>writeMaybe(9)),readMaybe());
delete globalThis.maybe;
// An argument or an earlier iteration can replace a script function.
function nextNumber(v) { return v+1; }
function chooseNumber(v) {
    if (v===2) globalThis.nextNumber=x=>x*3;
    return v;
}
function collectNumbers() {
    const a=[];
    for(let i=0;i<6;i++) a.push(nextNumber(chooseNumber(i)));
    return a;
}
console.log(collectNumbers().join(),collectNumbers().join());
function delimiter(code) { return code===9||code===10||code===32; }
function countDelimiters(data) {
    let n=0;
    for(let i=0;i<data.length;i++) {
        const code=data[i];
        if(delimiter(code)) n++;
    }
    return n;
}
const codes=[9,10,32,33];
const firstDelimiter=delimiter;
console.log(countDelimiters(codes));
Reflect.set(this,"delimiter",function(code) {
    Reflect.set(this,"delimiter",firstDelimiter);
    return code===33;
});
console.log(countDelimiters(codes),countDelimiters(codes));
// Constructor references can also be replaced between calls. The
// compilation hint for a mixed view loop must not fix either type.
function mixedViews(data) {
    const weights=new Int32Array([-10,7,256,-5]);
    let score=0;
    for(let i=0;i<data.length;i++) score+=weights[data[i]&3];
    return score;
}
const signedView=Int32Array;
const bytes=new Uint8Array([2,1,2,4,3,0]).subarray(1);
console.log(mixedViews(bytes));
this.Int32Array=Uint8Array;
console.log(mixedViews(bytes));
this.Int32Array=signedView;
console.log(mixedViews(bytes));
