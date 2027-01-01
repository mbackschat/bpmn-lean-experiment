// Takes one part of the change back in what was built, to show that the tests notice it. usage: mutate.mjs <part>
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";

const dist = (name) => new URL(`../platform/foundation/recovery-runtime/dist/${name}.js`, import.meta.url);
const swap = (name, ...pairs) => {
  let text = readFileSync(dist(name), "utf8");
  for (const [from, to] of pairs) {
    assert.equal(text.split(from).length, 2, from);
    text = text.replace(from, () => to);
  }
  writeFileSync(dist(name), text);
};
const readings = "postgresql-instance-readings";
({
  // A reading notes a part for both registrations, whether it saw them or not.
  "marks-both": () => swap(readings, ["    await settleOwedReading(session,",
    '    for (const table of registrationTables) await session.query({ text: `UPDATE ${table} SET has_part = true WHERE process_instance_id = $1`, values: [Buffer.from(reading.processInstanceId, "utf8")] });\n    await settleOwedReading(session,']),
  // That the instance was read counts for a registration that no reading saw.
  "any-reading-counts": () => swap(readings, ["WHERE NOT has_part AND observation IN ('active', 'indeterminate') AND ",
    "WHERE NOT has_part AND NOT EXISTS (SELECT 1 FROM ${readingsTable} AS read WHERE read.process_instance_id = ${table}.process_instance_id AND read.read_at_epoch_ms IS NOT NULL) AND observation IN ('active', 'indeterminate') AND "]),
  // A reading settles the events that came after it, too.
  "settles-later-events": () => swap("later-actions", [" AND ordinal <= CAST($2 AS bigint)", " AND CAST($2 AS bigint) IS NOT NULL"]),
  // PostgreSQL may go by its statistics again.
  "statistics-decide": () => {
    swap("later-actions", ["BETWEEN (SELECT ''::bytea) AND (SELECT decode(repeat('ff', 3000), 'hex'))", "IS NOT NULL"]);
    swap(readings, ["BETWEEN (SELECT ${from}) AND (SELECT ${to})", "BETWEEN ${from} AND ${to}"]);
  },
})[process.argv[2]]();
console.log(`READING RED IS WANTED HERE: taken back: ${process.argv[2]}`);
