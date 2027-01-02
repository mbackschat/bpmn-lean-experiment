/**
 * The races behind `entry-witnesses.ts`, run rather than read: the queue orders of the inputs of a refused model commit two
 * results, and every one of a control's the same.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { entryWitnesses } from "../../kernel/test/entry-witnesses.ts";
import { RaceTier, everyOrder, programOf } from "./schedule-oracle.ts";

for (const { name, program, stimuli, refused } of entryWitnesses) {
  const races = refused !== null;
  test(`${races ? "two results" : "one result"}: ${name}`, () => {
    const { tier, truncated, misplaced } = everyOrder(programOf(program), stimuli, 1000);
    assert.equal(misplaced, null);
    assert.equal(tier, races ? RaceTier.Data : RaceTier.None);
    if (!races) assert.equal(truncated, false);
  });
}
