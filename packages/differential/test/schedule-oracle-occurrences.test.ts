/**
 * The races behind `occurrence-race-witnesses.ts`, run rather than read: every queue order of the inputs of a refused model
 * commits two results, and those of its admitted twin one. The shapes of
 * `schedule-oracle-occurrences.ts` draw their kind at random; these are the fixed ones, each with its agreeing twin.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { occurrenceWitnesses } from "../../kernel/test/occurrence-race-witnesses.ts";
import { RaceTier, everyOrder, programOf } from "./schedule-oracle.ts";

/** Bounds the queue orders of one model; a race shows within the first, and a control's are counted in full or to it. */
const orders = 1500;

for (const { name, program, stimuli, refused } of occurrenceWitnesses) {
  test(`${refused === null ? "one result" : "two results"}: ${name}`, () => {
    // Two throws of one closure list their broadcasts in run order, which the kernel's own order may change (#216).
    const oneResult: readonly RaceTier[] = [RaceTier.None, RaceTier.ListOrder];
    const { tier, misplaced } = everyOrder(programOf(program), stimuli, orders);
    assert.equal(misplaced, null);
    assert.ok(refused === null ? oneResult.includes(tier) : tier === RaceTier.Data, tier);
  });
}
