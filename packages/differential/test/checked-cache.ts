/**
 * The checked-cache test build of the TypeScript kernel (KD7, KD8). Loaded before the kernel
 * (`node --import`), it puts `checked-cache-registry.ts` in place of the built kernel's `registry.js` and
 * `checked-cache-step.ts` in place of its `step.js`: the registered hooks with a `written` hook that checks every
 * index's change at each micro-step, and `step` checking every index whole at an input's start and commit. No kernel
 * source changes; a substitute's own import of the module it replaces resolves to the real module.
 */
import { registerHooks } from "node:module";

const substitutes: ReadonlyArray<readonly [RegExp, string]> = [
  [/\/packages\/kernel\/dist\/registry\.js$/u, new URL("./checked-cache-registry.ts", import.meta.url).href],
  [/\/packages\/kernel\/dist\/step\.js$/u, new URL("./checked-cache-step.ts", import.meta.url).href],
];

registerHooks({
  resolve(specifier, context, nextResolve) {
    const resolved = nextResolve(specifier, context);
    const hit = substitutes.find(([pattern]) => pattern.test(resolved.url));
    return hit === undefined || context.parentURL === hit[1] ? resolved : { url: hit[1], shortCircuit: true };
  },
});
