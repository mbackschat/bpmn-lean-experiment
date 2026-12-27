/**
 * The text searches of the JUEL evaluator take time linear in both texts. A Workflow activation has 5 s, and V8's own
 * searches compare again from every place where a long part of the needle matched: over these texts each of them would
 * take minutes. What the searches find is `packages/kernel/test/juel-evaluation.test.ts`, paired with Lean; the texts
 * here are out of reach of Lean's definitions, which state the meaning and compare at every place.
 */
import assert from "node:assert/strict";
import path from "node:path";
import { test } from "node:test";

import { projectRoot } from "./pipeline-target-support.ts";

type Search = Readonly<{
  firstIndex: (needle: string, haystack: string) => number;
  lastIndex: (needle: string, haystack: string) => number;
  replaceUnits: (target: string, replacement: string, value: string) => string;
}>;

const { firstIndex, lastIndex, replaceUnits } =
  // guard-exception(16): lean-law Kernel.Feature.Data.Juel.replaceUnits: the module that holds the internal searches.
  await import(path.join(projectRoot, "packages/kernel/dist/feature/data/juel/coercion.js")) as Search;

/** Generous, as a slow machine shares it with other work: each search here takes milliseconds. */
const withinMs = 5_000;
const side = "a".repeat(131_072);
/** One letter but for its middle, so that half of it matches at every place of `haystack`. */
const needle = `${side}b${side}`;
const haystack = "a".repeat(1_050_624);

const searches: readonly (readonly [string, () => void])[] = [
  ["replace", () => { assert.ok(replaceUnits(needle, "", haystack) === haystack); }],
  ["indexOf and contains", () => { assert.equal(firstIndex(needle, haystack), -1); }],
  ["lastIndexOf", () => { assert.equal(lastIndex(needle, haystack), -1); }],
];
for (const [name, search] of searches) {
  test(`${name} of a needle that half matches everywhere takes linear time`, () => {
    const started = performance.now();
    search();
    const took = performance.now() - started;
    assert.ok(took < withinMs, `${String(Math.round(took))} ms`);
  });
}
