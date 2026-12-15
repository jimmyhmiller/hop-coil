"use strict";
function check(xs, expected) {
    const actual = Math.sumPrecise(xs);
    if (!Object.is(actual, expected)) throw new Error("Incorrect sum " + actual);
}
const tiny = Number.MIN_VALUE, huge = Number.MAX_VALUE;
check([], -0);
check([-0, -0], -0);
check([-0, 0], 0);
check([huge, huge, tiny, -huge, -huge], tiny);
check([huge, 2 ** 970], Infinity);
check([huge, 2 ** 970, -tiny], huge);
check([1, 2 ** -53], 1);
check([1, 2 ** -53, tiny], 1 + Number.EPSILON);
check([1, 2 ** -53, -tiny], 1);
check([-1, -(2 ** -53), -tiny], -1 - Number.EPSILON);
check([1 + Number.EPSILON, 2 ** -53], 1 + 2 * Number.EPSILON);
check([Infinity, -Infinity], NaN);
check(new Float64Array([1e100, -3, -1e100]), -3);
check((function*() { yield 1; yield 2; })(), 3);
let closed = 0;
function* invalid() {
    try { yield NaN; yield { valueOf() { throw new Error("must not coerce"); } }; }
    finally { ++closed; throw new Error("secondary"); }
}
let threw = false;
try { Math.sumPrecise(invalid()); }
catch (e) { threw = e instanceof TypeError; }
if (!threw || closed !== 1) throw new Error("iterator close");
