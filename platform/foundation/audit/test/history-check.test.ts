/** The daily check of the action history: what it finds that a look does not, and what it tells every day. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { isHistoryWhole } from "@bpmn-lean/platform-contracts";

import { damage, event, history } from "./support/two-records.ts";

const whole = (entries: number) => ({ isOver: true, entries, damaged: 0, missing: 0, isCompared: true, indexLosses: [], isTold: false });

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
  for (let ordinal = 1_500; ordinal < 1_800; ordinal += 1) seen.records.first.set(ordinal, history(1_800).records.first.get(ordinal)!);
  assert.equal((await seen.check()).damaged, 901);
  assert.deepEqual([seen.known().length, seen.known()[0], seen.known().at(-1)], [902, 1_800, 4_950]);
});

test("where the database cannot read an entry, the check narrows it down, notes it and goes on behind it", async () => {
  const seen = history(3_000);
  seen.unreadableEntries.set(seen.records.second, 1_500);
  damage(seen.records.first, 2_400, null);
  assert.deepEqual(await seen.check(), { ...whole(3_000), damaged: 2, isTold: true });
  assert.deepEqual([seen.unreadableToTheCheck(), seen.known()], [[1_500], [2_400]]);
  seen.unreadableEntries.clear();
  assert.equal((await seen.check()).damaged, 1);
  assert.deepEqual(seen.unreadableToTheCheck(), [], "once it can be read again it is noted no more");
  const lost = history(3_000);
  lost.unreadable.add(lost.records.second);
  assert.deepEqual(await lost.check(), { ...whole(3_000), damaged: 3_000, isTold: true });
  assert.ok(lost.refusals() <= 210, `${String(lost.refusals())} statements to narrow it down`);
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
  assert.deepEqual([completeness.damaged, completeness.incompleteIndexes, isHistoryWhole(completeness)], [0, 1, false], "only one of them serves a look at a person");
  assert.equal((await seen.lookAtInstance("nobody's")).completeness.incompleteIndexes, 1);
  seen.lacking.clear();
  assert.deepEqual(await seen.check(), whole(1_200));
  assert.equal("incompleteIndexes" in (await seen.look()).completeness, false);
});

test("an entry that a record lost is no loss of its indexes, and where the key of a table cannot be read nothing is said of them", async () => {
  const seen = history(1_200);
  for (const ordinal of [3, 4]) damage(seen.records.second, ordinal, null);
  assert.deepEqual(await seen.check(), { ...whole(1_200), damaged: 2, isTold: true });
  const unreadable = history(9);
  unreadable.lacking.set(unreadable.records.second, { ordinal: null, "actor_id, ordinal": 2 });
  assert.deepEqual(await unreadable.check(), whole(9));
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
