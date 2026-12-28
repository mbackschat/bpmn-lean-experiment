/**
 * The races behind `sure-catcher-witnesses.ts`, run rather than read: every queue order of the inputs of a refused model
 * commits two results, and those of a control one.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { sureCatcherWitnesses } from "../../kernel/test/sure-catcher-witnesses.ts";
import { RaceTier, everyOrder, programOf } from "./schedule-oracle.ts";

for (const { name, program, stimuli, refused } of sureCatcherWitnesses) {
  test(`${refused === null ? "one result" : "two results"}: ${name}`, () => {
    const { tier, truncated } = everyOrder(programOf(program), stimuli, 1000);
    assert.equal(truncated, false);
    assert.equal(tier, refused === null ? RaceTier.None : RaceTier.Data);
  });
}
