import get, {value, stage} from "./counter.mjs";
import * as ns from "./counter.mjs";
export const early = [typeof stage, typeof ns.stage, get(), "value" in ns];
for (const read of [() => value, () => ns.value, () => Object.hasOwn(ns, "value"),
                     () => Object.keys(ns), () => Object.getOwnPropertyDescriptor(ns, "value")]) {
    try { read(); early.push("initialized"); } catch (e) { early.push(e.name); }
}
