/** The daily check of the action history: what it finds that a look does not, and what it tells every day. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { isHistoryWhole } from "@bpmn-lean/platform-contracts";

import { damage, event, history } from "./support/two-records.ts";

const whole = (entries: number) => ({ isOver: true, entries, damaged: 0, missing: 0, isCompared: true, indexLosses: [], uncountedTables: [], isTold: false });

test("a whole history is checked to its end without a word, also an empty one and one that is not copied yet, as far as it is copied", async () => {
  assert.deepEqual(await history(0).check(), whole(0));
  assert.deepEqual(await history(2_500).check(), whole(2_500));
  const behind = history(12);
  for (const ordinal of [11, 12]) behind.records.second.delete(ordinal);
  behind.heads.second = 10;
  assert.deepEqual(await behind.check(), whole(10));
});

test("damage is found wherever it is, and told again at each check", async () => {
  const seen = history(1_200);
  damage(seen.records.first, 1, null);
  damage(seen.records.second, 1_001, JSON.stringify({ ...event(1_001), actorId: "somebody else" }));
  for (const record of [seen.records.first, seen.records.second]) damage(record, 700, null);
  const found = { ...whole(1_200), damaged: 2, missing: 1, isTold: true };
  assert.deepEqual(await seen.check(), found);
  assert.deepEqual(await seen.check(), found);
});

test("a check names the damaged and missing entries, and the next one after a repair none of them", async () => {
  const seen = history(2_500);
  const { first, second } = seen.records;
  const [kept, keptInBoth] = [first.get(3)!, [first.get(1_500)!, second.get(1_500)!] as const];
  damage(first, 3, null);
  damage(second, 1_200, "{");
  for (const record of [first, second]) damage(record, 1_500, null);
  // One portion in each attempt: what one found stays while the next one goes on.
  const numbers: (readonly number[])[] = [];
  for (let attempt = 1; attempt <= 3; attempt += 1) {
    await seen.check(0);
    numbers.push(seen.known());
  }
  assert.deepEqual(numbers, [[3], [3, 1_200, 1_500], [3, 1_200, 1_500]]);
  first.set(3, kept);
  second.set(1_200, history(1_200).records.second.get(1_200)!);
  await seen.check(0);
  assert.deepEqual(seen.known(), [1_200, 1_500], "what was not read again is not forgotten");
  first.set(1_500, keptInBoth[0]);
  second.set(1_500, keptInBoth[1]);
  for (let attempt = 2; attempt <= 3; attempt += 1) await seen.check(0);
  assert.deepEqual(seen.known(), []);
});

test("a check that has to end early forgets no entry that it did not read", async () => {
  const seen = history(2_500);
  damage(seen.records.first, 2_400, null);
  await seen.check();
  seen.heads.second = 2_499;
  assert.equal((await seen.check()).isCompared, false);
  assert.deepEqual(seen.known(), [2_400]);
});

test("an entry that both records hold alike and damaged is found, and one whose process the lists would not find by it", async () => {
  const alike = history(9);
  for (const record of [alike.records.first, alike.records.second]) damage(record, 4, "{}");
  assert.deepEqual(await alike.check(), { ...whole(9), damaged: 1, isTold: true });
  const column = history(9);
  column.records.first.set(4, { ...column.records.first.get(4)!, hosting_process_instance_id: Buffer.from("another") });
  // An event from before the column was added can have none.
  column.records.first.set(5, { ...column.records.first.get(5)!, hosting_process_instance_id: null });
  assert.deepEqual(await column.check(), { ...whole(9), damaged: 1, isTold: true });
});

test("an entry that stands twice in a record is damaged, though both of its rows are whole", async () => {
  for (const [place, kind] of [["first", "oneRecord"], ["second", "oneRecord"], ["both", "unreadable"]] as const) {
    const { records, twice, check, look, known } = history(1_200);
    for (const record of place === "both" ? [records.first, records.second] : [records[place]]) twice.set(record, [5, 1_100]);
    const { marks, completeness, nextCursor } = await look();
    assert.deepEqual([marks.map((mark) => mark.kind), completeness.damaged, nextCursor === null], [[kind], 2, false], place);
    assert.deepEqual(await check(), { ...whole(1_200), damaged: 2, isTold: true }, place);
    assert.deepEqual(known(), [5, 1_100], place);
  }
});

test("what the first record lost with its head is damaged, though no look at that record alone could tell", async () => {
  const seen = history(12);
  for (const ordinal of [11, 12]) seen.records.first.delete(ordinal);
  seen.heads.first = 10;
  assert.deepEqual(await seen.check(), { ...whole(12), damaged: 2, isTold: true });
  assert.deepEqual(seen.known(), [11, 12]);
});

test("a check goes on to the end behind any damage, names the first thousand entries and counts the others", async () => {
  const seen = history(5_000);
  for (let ordinal = 1_500; ordinal < 2_700; ordinal += 1) damage(seen.records.first, ordinal, null);
  damage(seen.records.second, 4_900, "{");
  for (const record of [seen.records.first, seen.records.second]) damage(record, 4_950, null);
  const found = { ...whole(5_000), damaged: 1_201, missing: 1, isTold: true };
  for (let day = 1; day <= 2; day += 1) {
    assert.deepEqual(await seen.check(), found);
    assert.deepEqual(seen.known(), Array.from({ length: 1_000 }, (_, index) => 1_500 + index));
  }
  // One portion in each attempt: the later ones know how many the earlier ones named.
  for (let attempt = 1; attempt <= 5; attempt += 1) await seen.check(0);
  assert.deepEqual([seen.known().length, seen.known().at(-1)], [1_000, 2_499]);
  // Cured among those that were named: as many others take their places.
  const cured = history(1_800).records.first;
  for (let ordinal = 1_500; ordinal < 1_800; ordinal += 1) seen.records.first.set(ordinal, cured.get(ordinal)!);
  assert.equal((await seen.check()).damaged, 901);
  assert.deepEqual([seen.known().length, seen.known()[0], seen.known().at(-1)], [902, 1_800, 4_950]);
});

test("where the database cannot read an entry, the check narrows it down, names it and goes on behind it", async () => {
  const seen = history(3_000);
  seen.unreadableEntries.set(seen.records.second, [1_500]);
  damage(seen.records.first, 2_400, null);
  assert.deepEqual(await seen.check(), { ...whole(3_000), damaged: 2, isTold: true });
  assert.deepEqual(seen.known(), [1_500, 2_400]);
  seen.unreadableEntries.clear();
  assert.equal((await seen.check()).damaged, 1);
  assert.deepEqual(seen.known(), [2_400], "once it can be read again it is named no more");
  const lost = history(3_000);
  lost.unreadable.add(lost.records.second);
  assert.deepEqual(await lost.check(), { ...whole(3_000), damaged: 3_000, isTold: true });
  // Only the first thousand are narrowed down, where each of 500 refusals leads to two statements. Each later portion is refused as a whole, and counted as such.
  assert.ok(lost.refusals() <= 1_003, `${String(lost.refusals())} statements to narrow it down`);
});

test("where the database cannot read the last page of a record, the check names the entries of that page alone", async () => {
  for (const record of ["first", "second"] as const) {
    const seen = history(20_000);
    seen.unreadableEntries.set(seen.records[record], Array.from({ length: 15 }, (_, index) => 19_986 + index));
    assert.equal((await seen.check()).damaged, 15, record);
  }
});

test("several lost pages of each record in one portion hide none of the entries beside them", async () => {
  for (const pages of [3, 5]) {
    const seen = history(1_000);
    const lost = Array.from({ length: pages }, (_, page) => Array.from({ length: 25 }, (_, index) => 101 + page * 150 + index)).flat();
    seen.unreadableEntries.set(seen.records.second, lost);
    seen.unreadableEntries.set(seen.records.first, lost.map((ordinal) => ordinal + 50));
    assert.equal((await seen.check()).damaged, 2 * lost.length);
  }
});

test("an index that lacks entries or cannot be read is named with their number and its table, and told every day", async () => {
  const seen = history(1_200);
  const [outbox, sink] = ["bpmn_platform.work_audit_outbox", "bpmn_platform.audit_work_events"];
  seen.lacking.set(seen.records.first, { "hosting_process_instance_id, ordinal": 2 });
  seen.lacking.set(seen.records.second, { "actor_id, ordinal": 1, "actor_id, action_kind, ordinal": 7, "task_process_instance_id, ordinal": null });
  const found = { ...whole(1_200), isTold: true, indexLosses: [
    { index: "bpmn_platform.audit_work_actor_ordinal_idx", table: sink, entries: 1 },
    { index: "bpmn_platform.audit_work_actor_kind_ordinal_idx", table: sink, entries: 7 },
    { index: "bpmn_platform.audit_work_task_process_ordinal_idx", table: sink, entries: null },
    { index: "bpmn_platform.work_audit_outbox_host_ordinal_idx", table: outbox, entries: 2 },
  ] };
  for (let day = 1; day <= 2; day += 1) assert.deepEqual(await seen.check(), found);
  const { completeness } = await seen.look();
  assert.deepEqual([completeness.damaged, completeness.incompleteIndexes, isHistoryWhole(completeness)], [0, 2, false], "those that begin with the person can serve a look at one, whatever else they hold");
  assert.equal((await seen.lookAtInstance("nobody's")).completeness.incompleteIndexes, 1);
  seen.lacking.clear();
  assert.deepEqual(await seen.check(), whole(1_200));
  assert.equal("incompleteIndexes" in (await seen.look()).completeness, false);
});

test("an entry that a record lost is no loss of its indexes", async () => {
  const seen = history(1_200);
  for (const ordinal of [3, 4]) damage(seen.records.second, ordinal, null);
  assert.deepEqual(await seen.check(), { ...whole(1_200), damaged: 2, isTold: true });
});

test("an index that leads to an entry which the database cannot read is not named for it, and the others are", async () => {
  const seen = history(1_200);
  seen.pages.readEntries = true;
  seen.unreadableEntries.set(seen.records.second, [5]);
  const [outbox, sink] = ["bpmn_platform.work_audit_outbox", "bpmn_platform.audit_work_events"];
  assert.deepEqual(await seen.check(), { ...whole(1_200), damaged: 1, isTold: true, uncountedTables: [sink] });
  seen.lacking.set(seen.records.first, { "hosting_process_instance_id, ordinal": 2 });
  seen.lacking.set(seen.records.second, { "task_process_instance_id, ordinal": null });
  assert.deepEqual(await seen.check(), { ...whole(1_200), damaged: 1, isTold: true, uncountedTables: [sink], indexLosses: [
    { index: "bpmn_platform.audit_work_task_process_ordinal_idx", table: sink, entries: null },
    { index: "bpmn_platform.work_audit_outbox_host_ordinal_idx", table: outbox, entries: 2 },
  ] });
});

test("an index that leads behind the end of its table is named, though the database names the table, and the key too where another index leads to every entry", async () => {
  const sink = "bpmn_platform.audit_work_events";
  const behindTheEnd = () => Object.assign(new Error(`could not read blocks 99999..99999 in file "base/1/${sink}": read only 0 of 8192 bytes`), { code: "XX001" });
  for (const [columns, index] of [["actor_id, ordinal", "bpmn_platform.audit_work_actor_ordinal_idx"], ["ordinal", `${sink}_pkey`]] as const) {
    const seen = history(1_200);
    seen.lacking.set(seen.records.second, { [columns]: behindTheEnd() });
    assert.deepEqual(await seen.check(), { ...whole(1_200), isTold: true, indexLosses: [{ index, table: sink, entries: null }] });
  }
});

test("where the database refuses an entry without naming a file, no index is blamed, but one that it names is", async () => {
  const seen = history(1_200);
  const sink = "bpmn_platform.audit_work_events";
  seen.unreadableEntries.set(seen.records.second, [5]);
  const refusals = (own: Readonly<Record<string, Error>>) => Object.fromEntries(["actor_id", "actor_id, action_kind", "hosting_process_instance_id", "task_process_instance_id", ""]
    .map((columns) => columns === "" ? "ordinal" : `${columns}, ordinal`)
    .map((columns) => [columns, own[columns] ?? Object.assign(new Error("could not access status of transaction 4042322160"), { code: "58P01" })]));
  seen.lacking.set(seen.records.second, refusals({}));
  assert.deepEqual(await seen.check(), { ...whole(1_200), damaged: 1, isTold: true, uncountedTables: [sink] });
  const index = "bpmn_platform.audit_work_host_ordinal_idx";
  for (const message of [`invalid page in block 3 of relation "base/1/${index}"`, 'index "audit_work_host_ordinal_idx" contains unexpected zero page at block 3']) {
    seen.lacking.set(seen.records.second, refusals({ "hosting_process_instance_id, ordinal": Object.assign(new Error(message), { code: "XX001" }) }));
    assert.deepEqual(await seen.check(), { ...whole(1_200), damaged: 1, isTold: true, uncountedTables: [sink], indexLosses: [{ index, table: sink, entries: null }] }, message);
  }
});

test("a key that the database cannot read, has not or does not use is named, and the other indexes are compared with the fullest of them", async () => {
  const table = "bpmn_platform.audit_work_events";
  const [key, ofPerson] = [`${table}_pkey`, { index: "bpmn_platform.audit_work_actor_ordinal_idx", table, entries: 2 }];
  for (const how of ["unreadable", "unusable"]) {
    const seen = history(9);
    seen.lacking.set(seen.records.second, { "actor_id, ordinal": 2, ...(how === "unreadable" ? { ordinal: null } : {}) });
    if (how === "unusable") seen.unusable.add(key);
    assert.deepEqual(await seen.check(), { ...whole(9), isTold: true, indexLosses: [ofPerson, { index: key, table, entries: null }] }, how);
    assert.equal((await seen.look()).completeness.incompleteIndexes, 2, "each entry is read by the key");
    assert.equal((await seen.lookAtInstance("nobody's")).completeness.incompleteIndexes, 1);
  }
});

test("what was put back while the indexes were counted is taken for no loss, and nor is what one of two counts found", async () => {
  const seen = history(9);
  const [lost, kept] = [seen.records.second.get(4)!, seen.records.second];
  kept.delete(4);
  // Behind the count of the first index, which begins with the person.
  seen.following.set("count", () => { kept.set(4, lost); });
  const { indexLosses, damaged } = await seen.check();
  assert.deepEqual([indexLosses, damaged], [[], 1]);
  seen.lacking.set(kept, { "actor_id, ordinal": 1 });
  assert.equal((await seen.check()).isTold, true);
});

test("entries whose first column is empty are counted in every index, also where a part ends among them", async () => {
  const seen = history(30);
  for (const [ordinal, row] of seen.records.first) if (ordinal % 3 === 0) seen.records.first.set(ordinal, { ...row, hosting_process_instance_id: null });
  for (const atMost of [Number.POSITIVE_INFINITY, 7, 1]) {
    seen.counts.atMost = atMost;
    assert.deepEqual(await seen.check(), whole(30), String(atMost));
  }
});

test("a part that the database takes too long to count is halved, in as many attempts as it takes, and nothing is compared anew", async () => {
  const seen = history(1_500);
  seen.counts.atMost = 400;
  let attempts = 1;
  for (; !(await seen.check(0)).isOver; attempts += 1) assert.ok(attempts < 200);
  const parts = seen.parts();
  assert.deepEqual(parts.slice(0, 8), [25_000, 12_500, 6_250, 3_125, 1_563, 782, 391, 782], "a quick part is followed by a longer one");
  assert.ok(attempts > 8 && attempts < 120, String(attempts));
  assert.deepEqual(await seen.check(), whole(1_500));
  seen.counts.atMost = 0;
  await assert.rejects(seen.check(), { code: "57014" });
});

test("where a head is lost or an entry stands behind one, the two records cannot be compared", async () => {
  const behindHead = history(9);
  behindHead.heads.first = behindHead.heads.second = 7;
  assert.equal((await behindHead.check()).isCompared, false);
});

test("a check without time left goes on where it was, and tells its result only at the end", async () => {
  const seen = history(2_500);
  damage(seen.records.first, 2, null);
  const attempts = [await seen.check(0), await seen.check(0), await seen.check(0)];
  assert.deepEqual(attempts.map(({ isOver, isTold }) => [isOver, isTold]), [[false, false], [false, false], [true, true]]);
  assert.equal(attempts[2]!.damaged, 1);
  assert.equal(attempts[0]!.entries, undefined, "no result is stored before the end");
});
