"use strict";

function sum(a) {
  let g = 0;
  for (let n of a) g += n;
  return g;
}

function repeat(n) {
  let g = 0;
  let a = [1,2,3];
  for(let i = 0; i < n; i++) g = sum(a);
  return g;
}

let visits = 0;
function repeatCustom(n) {
  let g = 0;
  let a = [1,2,3];
  a[Symbol.iterator] = function () {
    visits++;
    return [visits, 5][Symbol.iterator]();
  };
  for(let i=0; i<n; ++i) g=sum(a);
  return g;
}
const size = parseInt(process.argv[2] || "17");
console.log(repeat(size), repeat(0), repeatCustom(size), visits);
