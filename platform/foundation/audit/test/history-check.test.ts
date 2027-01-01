/** The daily check of the action history: what it finds that a look does not, and what it tells every day. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { damage, event, history } from "./support/two-records.ts";

const whole = (entries: number) => ({ isOver: true, entries, damaged: 0, missing: 0, isCompared: true, isTold: false });

test("a whole history is checked to its end without a word, also an empty one and one that is not copied yet", async () => {
  assert.deepEqual(await history(0).check(), whole(0));
  assert.deepEqual(await history(2_500).check(), whole(2_500));
  const behind = history(12);
  for (const ordinal of [11, 12]) behind.records.second.delete(ordinal);
  behind.heads.second = 10;
  assert.deepEqual(await behind.check(), whole(12));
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
  seen.unreadable.add(seen.records.second);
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

test("a damaged entry that waits for its copy is found too", async () => {
  const seen = history(12);
  for (const ordinal of [11, 12]) seen.records.second.delete(ordinal);
  seen.heads.second = 10;
  damage(seen.records.first, 11, "{");
  assert.deepEqual(await seen.check(), { ...whole(12), damaged: 1, isTold: true });
});

test("records that cannot be compared entry by entry are told as that", async () => {
  const unreadable = history(9);
  unreadable.unreadable.add(unreadable.records.second);
  assert.deepEqual(await unreadable.check(), { ...whole(9), isCompared: false, isTold: true });
  const lost = history(3_000);
  lost.records.second.clear();
  const { isCompared, isTold, isOver } = await lost.check();
  assert.deepEqual([isCompared, isTold, isOver], [false, true, true]);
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
