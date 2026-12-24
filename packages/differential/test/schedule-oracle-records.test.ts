/**
 * The races behind `record-race-witnesses.ts`, run rather than read: every queue order of the inputs of a refused model commits
 * two results, and those of its twin one, which admission refuses too where it finds no order for it (`races: false`). The shapes of `schedule-oracle-records.ts` draw their subjects at random; these
 * are the fixed ones.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { recordWitnesses } from "../../kernel/test/record-race-witnesses.ts";
import { RaceTier, everyOrder, programOf } from "./schedule-oracle.ts";

/** Bounds the queue orders of one model; a race shows within the first, and a control's are counted in full. */
const orders = 1500;

for (const { name, program, stimuli, refused, races = refused !== null } of recordWitnesses) {
  test(`${races ? "two results" : "one result"}: ${name}`, () => {
    assert.equal(everyOrder(programOf(program), stimuli, orders).tier, races ? RaceTier.Data : RaceTier.None);
  });
}
