"use strict";
function last(n) {
    let x = 0;
    for (let i = 0; i < n; i++) {
        x = (i & 255) | ((n & 255) << 8);
    }
    return x;
}

function dependent(n) {
    let x = 0;
    for (let i = 0; i < n; i++) {
        x = ((x + i) & 255) | ((n & 255) << 8);
    }
    return x;
}
for (let k = 0; k <= 65537; k = k * 2 + 1) console.log(last(k), dependent(k));
