/** What a look compares of a history that is longer than the newest entries, and what it says of the older ones. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { isHistoryWhole } from "@bpmn-lean/platform-contracts";

import { damage, event, history } from "./support/two-records.ts";

const head = 10_600;
/** The last of the newest ten thousand, counted by number from the top. */
const lastOfNewest = head - 9_999;
const unchecked = { newestCompared: 10_000, lastCheck: null } as const;

test("of the newest ten thousand entries each look finds every damaged one, and of the others only those that it shows", async () => {
  const { records, look } = history(head);
  damage(records.first, lastOfNewest, null);
  const expected = { comparison: "compared", damaged: 1, missing: 0, notCopied: 0, older: unchecked } as const;
  const newest = await look({ order: "newestFirst" });
  assert.deepEqual([newest.marks, newest.completeness], [[], expected]);
  // Number 10,001 from the top.
  damage(records.first, lastOfNewest - 1, null);
  assert.deepEqual((await look({ order: "newestFirst" })).completeness, expected);
  damage(records.first, 2, null);
  const oldest = await look();
  assert.deepEqual(oldest.events.slice(0, 3), [1, 2, 3].map(event));
  assert.deepEqual([oldest.marks, oldest.completeness], [[{ kind: "oneRecord", position: 1 }], { ...expected, damaged: 2 }]);
});

test("a short history is compared whole, and the answer leaves nothing open", async () => {
  assert.equal("older" in (await history(10_000).look()).completeness, false);
  assert.deepEqual((await history(10_001).look()).completeness.older, unchecked);
});

test("what the daily check found is known to every look and judged anew, so a repaired entry loses its mark at once", async () => {
  const { records, look, check } = history(head);
  const kept = records.first.get(40)!;
  damage(records.first, 40, null);
  for (const record of [records.first, records.second]) damage(record, 300, null);
  assert.equal((await look({ order: "newestFirst" })).completeness.damaged, 0);
  await check();
  const { marks, completeness } = await look({ order: "newestFirst" });
  assert.deepEqual([marks, completeness.damaged, completeness.missing], [[], 1, 1]);
  assert.deepEqual(completeness.older, { newestCompared: 10_000, lastCheck: { through: head, beganAt: "1970-01-01T00:00:00.001Z", isLate: false, unmarked: 0 } });
  const oldest = await look();
  assert.deepEqual(oldest.marks, [{ kind: "oneRecord", position: 39 }]);
  records.first.set(40, kept);
  const repaired = await look();
  assert.deepEqual([repaired.marks, repaired.completeness.damaged, repaired.completeness.missing], [[], 0, 1]);
});

test("a look names how many entries the check counted and no look marks, because there are too many or the database cannot read them", async () => {
  const unreadable = history(head);
  unreadable.unreadableEntries.set(unreadable.records.first, 300);
  await unreadable.check();
  const { marks, completeness } = await unreadable.look({ order: "newestFirst" });
  assert.deepEqual([marks, completeness.comparison, completeness.damaged, completeness.older?.lastCheck?.unmarked], [[], "compared", 0, 1]);
  assert.equal(isHistoryWhole(completeness), false);
  const many = history(12_500);
  for (let ordinal = 1; ordinal <= 1_200; ordinal += 1) damage(many.records.first, ordinal, null);
  await many.check();
  const found = (await many.look({ order: "newestFirst" })).completeness;
  assert.deepEqual([found.damaged, found.older?.lastCheck?.unmarked], [1_000, 200]);
});

test("a check that could not compare the records says nothing of the older entries", async () => {
  const { heads, look, check } = history(head);
  heads.second = head - 1;
  await check();
  heads.second = head;
  assert.deepEqual((await look()).completeness.older, unchecked);
});

test("damage is told once, whichever pages show it, and again where a repaired entry is damaged anew", async () => {
  const { records, look, told } = history(head);
  const kept = records.first.get(2)!;
  damage(records.first, 2, null);
  for (const order of [undefined, "newestFirst", undefined] as const) await look(order === undefined ? {} : { order });
  assert.equal(told.length, 1);
  records.first.set(2, kept);
  await look();
  damage(records.first, 2, null);
  await look();
  assert.equal(told.length, 2);
});

test("a look reads the same number of entries however long the history is", async () => {
  const read = async (length: number) => {
    const seen = history(length);
    await seen.look({ order: "newestFirst" });
    return seen.sent();
  };
  const expected = ["heads", "known", "search", "shown", "entries", "entries"];
  assert.deepEqual([await read(10_500), await read(30_000)], [expected, expected]);
});

test("an old entry of an instance that one record lost is shown from the other and marked at once, whichever it is", async () => {
  for (const lost of ["first", "second"] as const) {
    const { records, lookAtInstance } = history(head);
    const concerned = [3, 9].map((ordinal) => ({ ...event(ordinal), hostingProcessInstanceId: "order-7" }));
    for (const [index, ordinal] of [3, 9].entries()) {
      for (const record of [records.first, records.second]) {
        record.set(ordinal, { ...record.get(ordinal)!, event_json: JSON.stringify(concerned[index]), hosting_process_instance_id: Buffer.from("order-7") });
      }
    }
    assert.deepEqual((await lookAtInstance("order-7")).marks, []);
    damage(records[lost], 3, null);
    const { events, marks, completeness } = await lookAtInstance("order-7");
    assert.deepEqual([events, marks, completeness.damaged], [concerned, [{ kind: "oneRecord", position: 0 }], 1], lost);
  }
});
