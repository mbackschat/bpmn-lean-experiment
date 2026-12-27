/**
 * The kernel reads a text in time linear in its length. A Workflow activation has 5 s, and V8's own searches compare
 * again from every place where a long part of the needle matched, as a pattern tries again from every place it can split
 * a run of digits or zeros at: over these texts each would take many seconds to minutes. What the searches find is `packages/kernel/test/juel-evaluation.test.ts`, paired with Lean; the texts
 * here are out of reach of Lean's definitions, which state the meaning and compare at every place.
 */
import assert from "node:assert/strict";
import path from "node:path";
import { test } from "node:test";

import { projectRoot } from "./pipeline-target-support.ts";

type Coercion = Readonly<{
  double: (left: unknown, right: unknown) => unknown;
  toDecimal: (value: unknown) => unknown;
  text: (value: string) => unknown;
  firstIndex: (needle: string, haystack: string) => number;
  lastIndex: (needle: string, haystack: string) => number;
  replaceUnits: (target: string, replacement: string, value: string) => string;
}>;

const { double, firstIndex, lastIndex, replaceUnits, text, toDecimal } =
  // guard-exception(16): lean-law Kernel.Feature.Data.Juel.replaceUnits: the module that holds the internal searches.
  await import(path.join(projectRoot, "packages/kernel/dist/feature/data/juel/coercion.js")) as Coercion;
const { significantDigits } =
  // guard-exception(16): lean-law Kernel.significantDigits: the module that holds the internal count.
  await import(path.join(projectRoot, "packages/kernel/dist/il/types/decision.js")) as { significantDigits: (coefficient: bigint) => number };

/** Generous, as a slow machine shares it with other work: each reading here takes milliseconds. */
const withinMs = 5_000;
const side = "a".repeat(131_072);
/** One letter but for its middle, so that half of it matches at every place of `haystack`. */
const needle = `${side}b${side}`;
const haystack = "a".repeat(1_050_624);

const readings: readonly (readonly [string, () => void])[] = [
  ["replace of a needle that half matches everywhere", () => { assert.ok(replaceUnits(needle, "", haystack) === haystack); }],
  ["indexOf and contains of a needle that half matches everywhere", () => { assert.equal(firstIndex(needle, haystack), -1); }],
  ["lastIndexOf of a needle that half matches everywhere", () => { assert.equal(lastIndex(needle, haystack), -1); }],
  ["the reading as a Double of digits before another letter", () => {
    const failed = double(text("nine"), text("1.0"));
    assert.deepEqual(double(text(`${"9".repeat(100_000)}x`), text("1.0")), failed);
  }],
  ["the reading as a Double and as a Decimal of an exponent of a million digits, a hundred times each", () => {
    const exponent = `1.0e${"9".repeat(1_000_000)}`;
    for (let operand = 0; operand < 100; operand += 1) {
      double(text(exponent), text("1.0"));
      toDecimal(text(exponent));
    }
  }],
  ["the count of significant digits around a run of zeros", () => { assert.equal(significantDigits(10n ** 100_000n + 1n), 100_001); }],
];
for (const [name, reading] of readings) {
  test(`${name} takes linear time`, () => {
    const started = performance.now();
    reading();
    const took = performance.now() - started;
    assert.ok(took < withinMs, `${String(Math.round(took))} ms`);
  });
}
