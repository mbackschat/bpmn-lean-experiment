/**
 * What the order check takes an entry to begin (`entry-witnesses.ts`): of an instance of a loop, all that a token's entry
 * begins, the Event Sub-Processes whose condition holds already among it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { refusalOf } from "./admission-refusal-support.ts";
import { entryWitnesses } from "./entry-witnesses.ts";

for (const { name, program, refused } of entryWitnesses) {
  test(`${refused === null ? "admits" : "refuses"} ${name}`, () => {
    assert.equal(refusalOf(program, true), refused);
  });
}
