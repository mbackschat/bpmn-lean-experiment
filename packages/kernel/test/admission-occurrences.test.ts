/**
 * Admission of the models whose race lies between two open occurrences of one element or between two joins one round fires
 * (`occurrence-race-witnesses.ts`): each is refused, and its twin, in which the same elements cannot meet, is admitted.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { refusalOf } from "./admission-refusal-support.ts";
import { occurrenceWitnesses } from "./occurrence-race-witnesses.ts";

for (const { name, program, refused } of occurrenceWitnesses) {
  test(`${refused === null ? "admits" : "refuses"} ${name}`, () => {
    assert.equal(refusalOf(program, true), refused);
  });
}
