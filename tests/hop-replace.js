function inspect() {
    const saved = Array.prototype.slice.call(arguments);
    // Nested regex execution must not overwrite the outer match boundaries.
    /(.)(.)/.exec("xy");
    return JSON.stringify(saved);
}
console.log("a0123456z".replace(/(0)(1)(2)(3)(4)(5)(6)/, inspect));
console.log("ab a".replace(/(a)(b)?(c)?/g, inspect));
console.log("before:42!".replace(/(\d+)/, function (match, digits, offset, input) {
    return digits + "@" + offset + "/" + input.length;
}));
