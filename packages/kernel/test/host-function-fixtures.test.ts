/**
 * The host-function kernel fixtures' program bodies are written by hand (`scripts/row-fixtures.ts` rewrites only their
 * options), and the oracle comparison that reads them runs outside the unit suite, so a wire-shape change that misses
 * them went unseen by the unit gate twice (A2, 2026-12-07: the form record and the structured-parameter source). This
 * suite holds each fixture to the current wire shape and to its expected answer through the TypeScript kernel; the
 * pairing replay adds the Lean kernel's answer.
 */
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { parseStrict, runFixture } from "./lean-paired.ts";

const directory = path.join(path.dirname(fileURLToPath(import.meta.url)), "fixtures", "host-functions");
const fixtureSuffix = ".kernel-fixture.json";
const fixtures = readdirSync(directory).filter((file) => file.endsWith(fixtureSuffix)).sort();

test("discovery finds the host-function kernel fixtures", () => {
  assert.ok(fixtures.length > 0, `no ${fixtureSuffix} file in ${directory}`);
});

for (const file of fixtures) {
  test(`host-function fixture ${file} decodes under the current wire shape and gives its expected answer`, () => {
    const decoded = parseStrict(readFileSync(path.join(directory, file), "utf8"));
    if (!decoded.ok) assert.fail(decoded.refusal);
    const expected = JSON.parse(readFileSync(path.join(directory, file.replace(fixtureSuffix, ".kernel-fixture.expected.json")), "utf8")) as unknown;
    assert.deepEqual(JSON.parse(JSON.stringify(runFixture(decoded.value))) as unknown, expected);
  });
}
