"use strict";

function squares(a, rounds) {
    let sum = 0.0;
    for (let r = 0; r < rounds; r++) {
        for (let i = 0; i < a.length; i++) {
            const x = a[i];
            sum += x * x;
        }
    }
    return sum;
}

function sum(a) {
    let total = 0;
    for (let x of a) total += x;
    return total;
}

function increments(n) {
    const o = { x: -3 };
    for (let i = 0; i < n; i++) o.x++;
    return o;
}

function recurrence(n) {
    return n < 3 ? 2 : recurrence(n - 2) + recurrence(n - 3);
}

let calls = 0;
const converted = { valueOf() { calls++; return 2; } };
const a = [1, 2, 3];
console.log(squares(a, 0), squares([], 5), squares(a, 7));
console.log(squares([1e8, 1, 1, 1], 100) === 1e18);
console.log(squares([converted, 1], 3), calls);
console.log(sum(a), sum([1, "2", 3]) === "123", sum([2147483648, -1]));
Object.defineProperty(a, "1", {get() { calls++; return 5; }});
console.log(squares(a, 3), sum(a), calls);
for (let n = 0; n < 20; n++) console.log(increments(n).x, recurrence(n));

function bigint(n, x) {
    console.log(Number(2n ** BigInt(n)), Number(x / (2n ** BigInt(n))),
                Number(x % (2n ** BigInt(n))));
}
for (let i = 0; i <= 53; ++i) bigint(i, -1234567891011n);

// Exercise both exact and order-sensitive reductions. The separate loop
// deliberately has a different shape so it stays an independent reference.
function ordered(a, count) {
    let x = 0.0;
    for (let j = 0; j < count * a.length; ++j) {
        const v = a[j % a.length];
        x += v * v;
    }
    return x;
}

for (const values of [[-0.0], [0.25, -0.75, 4.5], [1e8, 1, 2],
                      [1e-155, 1e-160], [1e200, 0], [NaN]]) {
    console.log(Object.is(squares(values, 129), ordered(values, 129)));
}

// The getter must close over this invocation's argument, even after the
// property cache has seen multiple objects of the same shape.
function lazy(value) {
    return { get result() {
        if (!this.memo) this.memo = { value: value };
        return this.memo;
    }};
}
for (let i = 1; i < 10; ++i) console.log(lazy(i).result.value);
console.log("a".padEnd(4, "-"), "b".padStart(3, "."));
