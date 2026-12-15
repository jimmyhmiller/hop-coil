"use strict";
class Base {
  value;
  constructor(v) { this.value = v; }
}
class Other {
  value;
  constructor(v) { this.value = v + 10; }
}
class Derived extends Base {
  label;
  constructor(x, label) { super(x.value); this.label = label; }
}
let calls = 0;
const source = {get value() {
  ++calls;
  Object.setPrototypeOf(Derived, Other);
  return 4;
}};
const first = new Derived(source, "a");
const second = new Derived(source, "b");
if (first.value !== 4 || second.value !== 14 || calls !== 2 ||
    first.label !== "a" || second.label !== "b")
  throw new Error("super() must capture the constructor before the arguments");
