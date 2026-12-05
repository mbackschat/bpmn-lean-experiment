/**
 * The cost-witness build of the TypeScript kernel (DC21, `cost-witness.test.ts`). Loaded before the kernel
 * (`node --import`), it puts `cost-witness-map.ts` in place of the built kernel's `state/map.js`, so every ordered-map
 * operation counts its work, and, with `COST_WITNESS` naming a witness, edits the built modules the mutants of that
 * witness change (`cost-witness-mutants.ts`), each edited expression answering as the kernel does until the probe program
 * switches its mutant on. No kernel source changes; a substitute's own import of the module it replaces resolves to the
 * real module.
 */
import { registerHooks } from "node:module";

import { editedText, witnessEdits } from "./cost-witness-mutants.ts";

const substitute = [/\/packages\/kernel\/dist\/state\/map\.js$/u, new URL("./cost-witness-map.ts", import.meta.url).href] as const;
const edits = witnessEdits(process.env["COST_WITNESS"] ?? "");

registerHooks({
  resolve(specifier, context, nextResolve) {
    const resolved = nextResolve(specifier, context);
    return !substitute[0].test(resolved.url) || context.parentURL === substitute[1] ? resolved : { url: substitute[1], shortCircuit: true };
  },
  load(url, context, nextLoad) {
    const loaded = nextLoad(url, context);
    if (edits.length === 0 || !edits.some((edit) => edit.module.test(url))) return loaded;
    const text = typeof loaded.source === "string" ? loaded.source : new TextDecoder().decode(loaded.source);
    return { ...loaded, source: editedText(url, edits, text) };
  },
});
