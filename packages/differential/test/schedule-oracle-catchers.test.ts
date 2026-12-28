/**
 * The races behind `sure-catcher-witnesses.ts` and `handler-place-witnesses.ts`, run rather than read: the queue orders of the
 * inputs of a refused model commit two results, and every one of a control's the same.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { handlerPlaceWitnesses } from "../../kernel/test/handler-place-witnesses.ts";
import { sureCatcherWitnesses } from "../../kernel/test/sure-catcher-witnesses.ts";
import { RaceTier, everyOrder, programOf } from "./schedule-oracle.ts";

for (const { name, program, stimuli, refused, races = refused !== null } of [...sureCatcherWitnesses, ...handlerPlaceWitnesses]) {
  test(`${races ? "two results" : "one result"}: ${name}`, () => {
    const { tier, truncated } = everyOrder(programOf(program), stimuli, 1000);
    assert.equal(tier, races ? RaceTier.Data : RaceTier.None);
    if (!races) assert.equal(truncated, false);
  });
}
