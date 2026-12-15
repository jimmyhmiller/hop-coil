// Module namespace exotic objects sort every string by UTF-16 code units.
// Canonical numeric names do not move to the front as array indices.
import * as ns from "./hop-module-order.js";
const value = 1;
export {value as "10", value as "2", value as "01", value as "$", value as "A"};
function check(keys) {
    if (keys.join(",") !== "$,01,10,2,A") throw new Error("module key order " + keys.join(","));
}
check(Object.keys(ns));
check(Object.getOwnPropertyNames(ns));
const keys = Reflect.ownKeys(ns);
if (keys.pop() !== Symbol.toStringTag) throw new Error("missing module tag");
check(keys);
const seen = [];
for (const key in ns) seen.push(key);
check(seen);
