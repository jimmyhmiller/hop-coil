"use strict";

function check(condition, message) {
    if (!condition) throw new Error(message);
}

const first = $262.createRealm();
const second = $262.createRealm();
const a = first.global;
const b = second.global;
check(a !== b && a !== globalThis && b !== globalThis, "realm identity");
check(a.Object !== Object && a.Function !== b.Function, "intrinsics");
check(Object.getPrototypeOf(b.Object) === b.Function.prototype, "intrinsic prototype");
check(a.Symbol.for("shared") === b.Symbol.for("shared"), "symbol registry");
check(a.Symbol.iterator === Symbol.iterator, "well-known symbols");
check(a.eval("({ where: globalThis })").where === a, "object literal");
check(first.evalScript("var value = 3; value + 1") === 4, "script completion");
check(a.value === 3 && b.value === undefined && globalThis.value === undefined, "var declaration");
b.value = 7;
check(a.eval("value") === 3 && b.eval("value") === 7, "global lookup");
check(a.eval("() => this")() === a, "lexical this");
check(b.eval("(class C {})") instanceof b.Function, "class identity");
check(b.eval("(fn => fn())")(() => globalThis) === globalThis, "callback realm");
check(new a.Function("return this")() === a, "sloppy function");
check(b.Function("return [1]")().constructor === b.Array, "array literal");

const C = b.eval("(function C() {})");
C.prototype = 0;
check(Object.getPrototypeOf(new C()) === b.Object.prototype, "default prototype");
check(Object.getPrototypeOf(Reflect.construct(Object, [], C)) === b.Object.prototype,
      "new.target prototype");
check(a.Object.keys({x: 1}).constructor === a.Array, "native result");
check(a.Array.prototype.map.call([1], x => x).constructor === a.Array, "map species");
check(Array.prototype.slice.call(new a.Array(3)).constructor === Array, "slice species");
check(new b.Uint8Array([42])[0] === 42, "typed array");
const buffer = new a.ArrayBuffer(16);
second.detachArrayBuffer(buffer);
check(buffer.byteLength === 0, "detachment");
check(new b.RegExp("^abc$").test("abc"), "regular expression");

function thrownBy(fn, constructor) {
    try {
        fn();
    } catch (error) {
        check(error instanceof constructor, "exception realm");
        return;
    }
    throw new Error("expected exception");
}
thrownBy(() => a.Object.keys(null), a.TypeError);
const InvalidReturn = a.eval("(class extends Object { constructor() { return null; } })");
const NoSuper = b.eval("(class extends Object { constructor() {} })");
thrownBy(() => new InvalidReturn(), TypeError);
thrownBy(() => new NoSuper(), ReferenceError);
thrownBy(() => new (a.eval("(class extends Object { constructor() { throw new TypeError(); } })"))(),
         a.TypeError);
thrownBy(b.eval("(function () { throw new RangeError(); })"), b.RangeError);
const proxy = new a.Proxy({}, {get() { throw new TypeError(); }});
thrownBy(() => proxy.x, TypeError);

function unit(str) { return str.charCodeAt(0); }
check(unit("A") === 65, "string intrinsic");
a.Reflect.set(String.prototype, "charCodeAt", () => 42);
check(unit("A") === 42 && a.String.prototype.charCodeAt.call("A", 0) === 65,
      "cross-realm mutation");
const promise = a.Promise.resolve(1).then(b.eval("(x => [x + 1])"));
check(promise instanceof a.Promise, "promise species");
promise.then(xs => {
    check(xs.constructor === b.Array && xs[0] === 2, "promise reaction");
    console.log("realm checks passed");
});
