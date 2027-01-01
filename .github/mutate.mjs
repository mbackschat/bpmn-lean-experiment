// Takes one part of the change back in what was built, to show that the tests notice it. usage: mutate.mjs <part>
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";

const file = new URL("../platform/foundation/recovery-runtime/dist/postgresql-instance-readings.js", import.meta.url);
const [from, to] = {
  "notes-ignored": ["LEAST(CAST($3 AS bigint), NULLIF(noted_since_epoch_ms, ${latest}))", "CAST($3 AS bigint)"],
  "end-not-moved": ["this.look.endedAtEpochMs + this.sinceMs()", "this.look.endedAtEpochMs"],
}[process.argv[2]];
const text = readFileSync(file, "utf8");
assert.equal(text.split(from).length, 2, from);
writeFileSync(file, text.replace(from, () => to));
console.log(`READING RED IS WANTED HERE: taken back: ${process.argv[2]}`);
