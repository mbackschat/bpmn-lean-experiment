/**
 * The B5 witness of the third K5b review (`packages/kernel/test/held-loop-item.test.ts`) under every catalog profile's own
 * options: no profile admits it, with the loop item counted as present or not. A profile that frames the catcher
 * (`LocalValues.activityLocals`, both CIB profiles, which also select `UndeclaredWrite.atInstanceRoot`) refuses it as
 * `flow.heldFrame`; `bpmn-2.0.2` refuses its interrupting Event Sub-Process under `InterruptedScopeEnd.terminated` first
 * (2026-12-20).
 */
import assert from "node:assert/strict";
import { readdirSync } from "node:fs";
import { test } from "node:test";

import { refusalOf } from "../../kernel/test/admission-refusal-support.ts";
import { named, variants, witness } from "../../kernel/test/held-loop-item-witness.ts";
import { profileKernelOptions } from "./kernel-program.ts";

const profiles = readdirSync(new URL("../../../profiles/", import.meta.url), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name).sort();

for (const profile of profiles) {
  test(`${profile}: the B5 witness is refused under the profile's own options, with or without a code variable`, () => {
    const options = profileKernelOptions(profile);
    for (const variant of variants.filter((each) => each.binding === options.multiInstanceBinding)) {
      for (const codeVariable of ["tag", null]) {
        const refusal = refusalOf(witness(variant, options, undefined, codeVariable));
        const label = `${named(variant)}, ${String(codeVariable)}`;
        if (options.localValues === "activityLocals") assert.equal(refusal, "flow.heldFrame", label);
        else assert.notEqual(refusal, null, label);
      }
    }
  });
}
