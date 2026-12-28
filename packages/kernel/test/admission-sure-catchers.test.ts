/**
 * Which catcher the order check trusts to take an Error (`sure-catcher-witnesses.ts`): one the run offers it, so that the raise
 * ends a Scope and not the instance. A raise the run offers no catcher is refused beside work the same input runs.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { refusalOf } from "./admission-refusal-support.ts";
import { sureCatcherWitnesses } from "./sure-catcher-witnesses.ts";

for (const { name, program, refused } of sureCatcherWitnesses) {
  test(`${refused === null ? "admits" : "refuses"} ${name}`, () => {
    assert.equal(refusalOf(program, true), refused);
  });
}
