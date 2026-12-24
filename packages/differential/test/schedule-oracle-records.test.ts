/**
 * The races behind `record-race-witnesses.ts`, run rather than read: every queue order of the inputs of a refused model commits
 * two results, and those of its admitted twin one. The shapes of `schedule-oracle-records.ts` draw their subjects at random; these
 * are the fixed ones.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { recordWitnesses } from "../../kernel/test/record-race-witnesses.ts";
import { RaceTier, everyOrder, programOf } from "./schedule-oracle.ts";

/** Bounds the queue orders of one model; a race shows within the first, and a control's are counted in full. */
const orders = 1500;

for (const { name, program, stimuli, refused } of recordWitnesses) {
  test(`${refused === null ? "one result" : "two results"}: ${name}`, () => {
    assert.equal(everyOrder(programOf(program), stimuli, orders).tier, refused === null ? RaceTier.None : RaceTier.Data);
  });
}
