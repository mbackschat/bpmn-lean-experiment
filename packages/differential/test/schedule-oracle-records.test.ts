/**
 * The races behind `record-race-witnesses.ts`, run rather than read: every queue order of the inputs of a refused model commits
 * two results, and those of its twin one, which admission refuses too where it finds no order for it (`races: false`). The shapes of `schedule-oracle-records.ts` draw their subjects at random; these
 * are the fixed ones.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { recordWitnesses, toldPairs } from "../../kernel/test/record-race-witnesses.ts";
import { RaceTier, everyOrder, programOf, waitsAfter } from "./schedule-oracle.ts";

/** Bounds the queue orders of one model; a race shows within the first, and a control's are counted in full. */
const orders = 1500;

for (const { name, program, stimuli, refused, races = refused !== null } of recordWitnesses) {
  test(`${races ? "two results" : "one result"}: ${name}`, () => {
    assert.equal(everyOrder(programOf(program), stimuli, orders).tier, races ? RaceTier.Data : RaceTier.None);
  });
}

// Every order runs these alike, so only the handlers a run begins show what the refusal prevents.
for (const { name, program, stimuli, refusals, open } of toldPairs) {
  test(`${refusals.length === 0 ? "the later handler first" : "a handler too early"}: ${name}`, () => {
    assert.equal(everyOrder(programOf(program), stimuli, orders).tier, RaceTier.None);
    assert.deepEqual(waitsAfter(program, stimuli).map(({ id }) => id.elementId).filter((id) => id.endsWith("h")).sort(), open);
  });
}
