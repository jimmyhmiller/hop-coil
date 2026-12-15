"use strict";
function copy(source) {
  return {...source, value: 42, after: 1, value: 55};
}
for (const source of [{}, {}, Object.create({value:3}), {value: 10}]) {
  const result = copy(source);
  if (Object.keys(result).join() !== "value,after" || result.value !== 55)
    throw new Error("Redefining a property must preserve its creation order");
}
