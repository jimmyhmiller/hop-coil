function convert(n) {
    console.log((n | 0) + " " + (n >>> 0));
}
for (const n of [0, -0, 1.8, -2.99, 2147483647, 2147483648, -2147483649,
                 4294967295, 4294967296, -4294967297.5, 8589934593.5,
                 1e20, -1e20, 1e50, -1e50, NaN, Infinity, -Infinity]) {
    convert(n);
}
