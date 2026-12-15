"use strict";
function integrate(points, dt) {
    const n = points.length;
    for (let i = 0; i < n; i++) {
        const p = points[i];
        p.x += dt * p.v;
    }
}
let reads = 0;
function simulate(n) {
    const points = Array({ x: 1, v: 2 }, { x: 3, v: 4 });
    if (n === 2) points[1] = points[0];
    if (n === 3) Object.defineProperty(points[0], 'v', { get() { return ++reads; } });
    if (n === 4) points[1].x = 'start';
    for (let i = 0; i < n; i++) {
        integrate(points, 0.5);
    }
    return points[0].x + '/' + points[1].x;
}
for (let i = 0; i <= 5; i++) console.log(simulate(i));
console.log(reads);
