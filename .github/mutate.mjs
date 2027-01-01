// Takes one part of the change back in what was built, to show that the tests notice it. usage: mutate.mjs old-statement | no-second-registration
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { oldDueReadingsSql } from "../platform/apps/recovery-worker/test/support/old-due-readings.ts";

const file = new URL("../platform/foundation/recovery-runtime/dist/postgresql-instance-readings.js", import.meta.url);
const text = readFileSync(file, "utf8");
const head = "export function dueReadingsSql(now = nowSql) {\n";
assert.equal(text.split(head).length, 2);
const changed = {
  "old-statement": () => text.replace(head, () => `${head}    return ${JSON.stringify(oldDueReadingsSql("@NOW@"))}.replaceAll("@NOW@", now);\n`),
  "no-second-registration": () => text.split("\n").filter((line) => !line.includes("...registrationTables.map(")).join("\n"),
}[process.argv[2]]();
assert.notEqual(changed, text);
writeFileSync(file, changed);
console.log(`READING RED IS WANTED HERE: taken back: ${process.argv[2]}`);
