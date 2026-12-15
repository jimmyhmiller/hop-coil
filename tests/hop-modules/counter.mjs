import {early} from "./observer.mjs";
export {early};
export var stage = 9;
export let value = 1;
export {value as "x-y"};
export function add(n) { value += n; }
export default function () { return 3; }
export const meta = import.meta;
