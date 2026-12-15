export let state = await Promise.resolve(5);
export function step() { return ++state; }
