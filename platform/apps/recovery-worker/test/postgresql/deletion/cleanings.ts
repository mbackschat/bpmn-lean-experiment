/**
 * What PostgreSQL cleaned up by itself, out of its own log: for each part of the trial and each table how often, how many dead rows, how long and with how much of the
 * processors, the disk and the write-ahead log. And what it refused.
 *
 * usage: node cleanings.ts <log of PostgreSQL>. Each cleaning alone begins with CLEANING, a sum with READING.
 */
import { readFile } from "node:fs/promises";

import { partMark } from "./processors.ts";

type Cleaning = Readonly<{ part: string; table: string; removed: number; kept: number; processorS: number; elapsedS: number; readMb: number; dirtiedMb: number; logMb: number }>;
const entries = (await readFile(process.argv[2]!, "utf8")).split(/\n(?=\d{4}-\d\d-\d\d )/u);
const numberIn = (text: string, pattern: RegExp): number => Number(pattern.exec(text)?.[1] ?? NaN);
const cleanings: Cleaning[] = [];
const refused = new Map<string, number>();
let [part, unread] = ["before the parts", 0];
for (const entry of entries) {
  const begins = entry.indexOf(partMark);
  if (begins >= 0 && / LOG: {2}/u.test(entry)) part = entry.slice(begins + partMark.length).split("\n")[0]!;
  const error = / (?:ERROR|FATAL|PANIC): {2}(.*)/u.exec(entry)?.[1];
  if (error !== undefined) refused.set(error, (refused.get(error) ?? 0) + 1);
  const table = / automatic (?:aggressive )?vacuum (?:to prevent wraparound )?of table "[^".]*_copy\.bpmn_platform\.([^"]*)"/u.exec(entry)?.[1];
  if (table === undefined) continue;
  const cleaning: Cleaning = {
    part, table, removed: numberIn(entry, /tuples: (\d+) removed/u), kept: numberIn(entry, /(\d+) are dead but not yet removable/u),
    processorS: numberIn(entry, /system usage: CPU: user: ([\d.]+) s/u) + numberIn(entry, /system usage: CPU: user: [\d.]+ s, system: ([\d.]+) s/u), elapsedS: numberIn(entry, /elapsed: ([\d.]+) s/u),
    readMb: numberIn(entry, /buffer usage: .*?(\d+) reads/u) / 128, dirtiedMb: numberIn(entry, /buffer usage: .*?(\d+) dirtied/u) / 128, logMb: numberIn(entry, /WAL usage: .*?(\d+) bytes/u) / 1_048_576,
  };
  if (Object.values(cleaning).some((value) => Number.isNaN(value))) { unread += 1; if (unread === 1) console.log(`READING cleaning: cannot be read: ${entry.replaceAll(/\s+/gu, " ").slice(0, 900)}`); continue; }
  cleanings.push(cleaning);
  console.log(`CLEANING ${entry.slice(0, 19)}, ${part}: ${table}: ${String(cleaning.removed)} dead rows removed, ${String(cleaning.kept)} still needed by somebody, ${cleaning.processorS.toFixed(2)} s of a processor in ${cleaning.elapsedS.toFixed(2)} s`);
}
const sumOf = (of: readonly Cleaning[]): string => {
  const all = (pick: (each: Cleaning) => number) => of.reduce((sum, each) => sum + pick(each), 0);
  return `${String(of.length)} times, ${String(all(({ removed }) => removed))} dead rows removed, at most ${String(of.reduce((most, { kept }) => Math.max(most, kept), 0))} still needed by somebody, ${all(({ processorS }) => processorS).toFixed(1)} s of a processor in ${all(({ elapsedS }) => elapsedS).toFixed(1)} s, the longest ${of.reduce((most, { elapsedS }) => Math.max(most, elapsedS), 0).toFixed(1)} s, read ${all(({ readMb }) => readMb).toFixed(0)} MB, changed ${all(({ dirtiedMb }) => dirtiedMb).toFixed(0)} MB, ${all(({ logMb }) => logMb).toFixed(1)} MB of write-ahead log`;
};
for (const [name, own] of Map.groupBy(cleanings, (each) => each.part)) {
  console.log(`READING cleaning, ${name}: all tables ${sumOf(own)}`);
  // Only these two are cleaned for new rows alone, which migration 0067 lets happen earlier.
  const second = own.filter(({ table }) => table === "audit_work_events" || table === "audit_incident_events");
  console.log(`READING cleaning, ${name}: the second records of the entries alone ${sumOf(second)}`);
}
for (const [table, own] of [...Map.groupBy(cleanings, (each) => each.table)].toSorted(([, one], [, other]) => other.length - one.length)) console.log(`READING cleaning of ${table}: ${sumOf(own)}`);
console.log(`READING cleaning: ${String(cleanings.length)} cleanings read, ${String(unread)} could not be read`);
for (const [error, times] of [...refused].slice(0, 20)) console.log(`READING PostgreSQL refused ${String(times)} times: ${error.slice(0, 300)}`);
