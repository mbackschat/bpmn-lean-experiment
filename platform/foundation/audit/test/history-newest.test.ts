/** What a look compares of a history that is longer than the newest entries, and what it says of the older ones. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { DiagnosedFailure, FailureDiagnosis, unmarkedEntries } from "@bpmn-lean/platform-contracts";

import { damage, event, history } from "./support/two-records.ts";

const head = 10_600;
/** The last of the newest ten thousand, counted by number from the top. */
const lastOfNewest = head - 9_999;
const unchecked = { newestCompared: 10_000, upTo: head - 10_000, lastCheck: { state: "none", isLate: false } } as const;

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
  assert.deepEqual((await history(10_001).look()).completeness.older, { ...unchecked, upTo: 1 });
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
  assert.deepEqual(completeness.older, { newestCompared: 10_000, upTo: 600, lastCheck: { state: "compared", through: head, beganAt: "1970-01-01T00:00:00.001Z", isLate: false, unmarked: 0 } });
  const oldest = await look();
  assert.deepEqual(oldest.marks, [{ kind: "oneRecord", position: 39 }]);
  records.first.set(40, kept);
  const repaired = await look();
  assert.deepEqual([repaired.marks, repaired.completeness.damaged, repaired.completeness.missing], [[], 0, 1]);
});

test("of the damage that the check found a look reads what its page or the newest entries reach, and counts the rest as the check did", async () => {
  const { records, look, lookAtInstance, check, asked } = history(head);
  const kept = records.first.get(200)!;
  for (let ordinal = 101; ordinal <= 400; ordinal += 1) damage(records.first, ordinal, null);
  for (const record of [records.first, records.second]) damage(record, 401, null);
  records.second.set(300, { ...records.second.get(300)!, event_json: "{" });
  damage(records.first, head - 100, null);
  await check();
  const newest = await look({ order: "newestFirst" });
  assert.deepEqual([newest.marks, newest.completeness.damaged, newest.completeness.missing, asked().length], [[], 301, 1, 51 + 1]);
  records.first.set(200, kept);
  assert.equal((await look({ order: "newestFirst" })).completeness.damaged, 301, "what was repaired is counted until a page reaches it or the next check ends");
  // Nobody can say whose a damaged or missing entry is, so a page that is not filled reads all of them.
  const { marks, completeness } = await lookAtInstance("nobody's");
  assert.deepEqual([marks, completeness.damaged, completeness.missing, asked().length], [[{ kind: "unreadable", position: 0, count: 1 }, { kind: "missing", position: 0, count: 1 }], 1, 1, 302]);
});

/** The entries of one page of a table, as they lie there. */
const onePage = (from: number) => Array.from({ length: 25 }, (_, index) => from + index);

test("entries that the database cannot read in one record are shown from the other, each marked, and hide nothing else from anybody", async () => {
  for (const lost of ["first", "second"] as const) for (const readEntries of [false, true]) {
    const why = `${lost}, a page reads ${readEntries ? "its entries" : "the index alone"}`;
    const { records, unreadableEntries, pages, look, lookAtInstance, sent } = history(head);
    pages.readEntries = readEntries;
    const [newest, older] = [onePage(head - 30), onePage(10)];
    unreadableEntries.set(records[lost], [...older, ...newest]);
    const ofNewest = await look({ order: "newestFirst" });
    assert.deepEqual(ofNewest.events, Array.from({ length: 50 }, (_, index) => event(head - index)), why);
    assert.deepEqual(ofNewest.marks, newest.toReversed().map((ordinal) => ({ kind: "oneRecord", position: head - ordinal })), why);
    assert.deepEqual([ofNewest.completeness.comparison, ofNewest.completeness.damaged, ofNewest.completeness.missing], ["compared", 25, 0], why);
    assert.ok(sent().length < 200, `${String(sent().length)} statements`);
    const ofOldest = await look();
    assert.deepEqual([ofOldest.events, ofOldest.marks.length, ofOldest.completeness.damaged], [Array.from({ length: 50 }, (_, index) => event(index + 1)), 25, 50], why);
    const ofAnother = await lookAtInstance("nobody's");
    assert.deepEqual([ofAnother.events, ofAnother.marks, ofAnother.completeness.damaged], [[], [], 0], `${why}: nothing of them concerns another instance`);
  }
});

test("an entry that the database can read in no record stands unreadable in its place, and the daily check has every look count it", async () => {
  const { records, unreadableEntries, look, check } = history(head);
  for (const record of [records.first, records.second]) unreadableEntries.set(record, [3, head - 2]);
  const newest = await look({ order: "newestFirst" });
  assert.deepEqual([newest.events.length, newest.marks, newest.completeness.damaged], [49, [{ kind: "unreadable", position: 2, count: 1 }], 1]);
  await check();
  const { marks, completeness } = await look();
  assert.deepEqual([marks, completeness.damaged, unmarkedEntries(completeness)], [[{ kind: "unreadable", position: 2, count: 1 }], 2, 0]);
});

test("in a short history too each record makes up for what the other lost, and a record of which hardly anything can be read is left aside", async () => {
  const short = history(100);
  const [ofFirst, ofSecond] = [onePage(1), onePage(20)];
  short.unreadableEntries.set(short.records.first, ofFirst).set(short.records.second, ofSecond);
  const { events, marks, completeness } = await short.look();
  assert.deepEqual([events.length, marks.find(({ kind }) => kind === "unreadable"), completeness.comparison, completeness.damaged], [44, { kind: "unreadable", position: 19, count: 6 }, "compared", 44]);
  const scattered = history(head);
  scattered.unreadableEntries.set(scattered.records.first, Array.from({ length: 1_000 }, (_, index) => 10 * (index + 1)));
  const alone = await scattered.look();
  assert.deepEqual([alone.events.length, alone.marks, alone.completeness.comparison], [50, [], "oneRecordUsable"]);
  assert.ok(scattered.refusals() < 600, String(scattered.refusals()));
});

test("where the database can read nothing of a record, a look finds that out in a few statements and shows the other alone", async () => {
  const { records, unreadable, look, refusals } = history(head);
  unreadable.add(records.second);
  assert.equal((await look()).completeness.comparison, "oneRecordUsable");
  assert.ok(refusals() < 40, String(refusals()));
});

test("a look names how many entries the check counted and no look marks, because there are too many", async () => {
  const many = history(12_500);
  for (let ordinal = 1; ordinal <= 1_200; ordinal += 1) damage(many.records.first, ordinal, null);
  await many.check();
  const found = (await many.look({ order: "newestFirst" })).completeness;
  assert.deepEqual([found.damaged, unmarkedEntries(found)], [1_000, 200]);
});

test("a check that could not compare the records is told apart from none at all, and one that never ends is late", async () => {
  const { heads, look, check } = history(head);
  heads.second = head - 1;
  await check();
  heads.second = head;
  const beganAt = "1970-01-01T00:00:00.001Z";
  assert.deepEqual((await look()).completeness.older, { ...unchecked, lastCheck: { state: "notComparable", beganAt, isLate: false } });
  const begun = history(head);
  await begun.check(0);
  begun.passDays();
  assert.deepEqual((await begun.look()).completeness.older, { ...unchecked, lastCheck: { state: "none", isLate: true } });
});

test("a look during a check that is under way says when the last one went how far, and knows what both found", async () => {
  const { records, look, check } = history(head);
  const kept = records.first.get(40)!;
  for (const ordinal of [40, 5_000]) damage(records.first, ordinal, null);
  await check();
  records.first.set(40, kept);
  damage(records.first, 300, null);
  // The first thousand entries of the next check.
  await check(0);
  const { completeness } = await look({ order: "newestFirst" });
  assert.deepEqual([completeness.damaged, completeness.older?.lastCheck], [2, { state: "compared", through: head, beganAt: "1970-01-01T00:00:00.001Z", isLate: false, unmarked: 0 }]);
});

test("where more than ten thousand entries came since the last check, the answer names up to where nobody compared", async () => {
  const { records, heads, look, check } = history(12_000);
  for (const record of [records.first, records.second]) for (let ordinal = 501; ordinal <= 12_000; ordinal += 1) record.delete(ordinal);
  heads.first = heads.second = 500;
  await check();
  const grown = history(12_000);
  for (const [before, now] of [[records.first, grown.records.first], [records.second, grown.records.second]] as const) for (const [ordinal, row] of now) before.set(ordinal, row);
  heads.first = heads.second = 12_000;
  damage(records.first, 1_500, null);
  const { completeness } = await look({ order: "newestFirst" });
  assert.deepEqual([completeness.damaged, completeness.older?.upTo, completeness.older?.lastCheck], [0, 2_000, { state: "compared", through: 500, beganAt: "1970-01-01T00:00:00.001Z", isLate: false, unmarked: 0 }]);
});

test("what the daily check found among the newest entries, or of a short history, every look says too", async () => {
  for (const length of [200, head]) {
    const { records, look, check } = history(length);
    const [alike, beside] = [length - 20, length - 10];
    for (const record of [records.first, records.second]) damage(record, alike, "{}");
    records.first.set(beside, { ...records.first.get(beside)!, hosting_process_instance_id: Buffer.from("another") });
    assert.equal((await look()).completeness.damaged, 0, "no look finds these before");
    assert.equal((await check()).damaged, 2);
    assert.equal((await look()).completeness.damaged, 2);
    const { marks } = await look({ order: "newestFirst" });
    assert.deepEqual(marks.map((mark) => mark.kind), ["inDoubt", "unreadable"]);
  }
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
  const expected = ["heads", "search", "known", "shown", "entries", "entries"];
  // Of the newest ten thousand of 70,000, one is number 65,536.
  assert.deepEqual([await read(10_500), await read(70_000)], [expected, expected]);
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

test("a stretch of many hundred entries that one record lost among the older ones leaves a page of one person to the other record", async () => {
  for (const order of ["oldestFirst", "newestFirst"] as const) {
    const seen = history(30_000);
    seen.pages.readEntries = true;
    const from = order === "oldestFirst" ? 11 : 19_001;
    seen.unreadableEntries.set(seen.records.second, Array.from({ length: 900 }, (_, index) => from + index));
    const { completeness, events } = await seen.look(order === "oldestFirst" ? {} : { order, afterOrdinal: 19_950 });
    assert.deepEqual([completeness.comparison, events.length], ["compared", 50], order);
    assert.ok(seen.refusals() > 50 && seen.refusals() <= 4_000, `${String(seen.refusals())} refusals`);
  }
});

test("where the database cannot read the last page of a record, a look is refused for the entries of that page alone", async () => {
  const seen = history(20_000);
  seen.pages.readEntries = true;
  const ofPage = Array.from({ length: 15 }, (_, index) => 19_986 + index);
  seen.unreadableEntries.set(seen.records.second, ofPage);
  const { completeness, events } = await seen.look({ order: "newestFirst" });
  assert.deepEqual([completeness.comparison, completeness.damaged, events.length], ["compared", ofPage.length, 50]);
  assert.ok(seen.refusals() < 150, `${String(seen.refusals())} refusals`);
  // An entry that differs beside it is found by its number, which has to be read too.
  damage(seen.records.first, 19_900, "{}");
  assert.equal((await seen.look({ order: "newestFirst" })).completeness.damaged, ofPage.length + 1);
});

const numbers = (first: number, count: number) => Array.from({ length: count }, (_, index) => first + index);

/** A look at a page over many entries that the second record lost, while each refusal of the database takes `refusalMs`. */
async function slowly(context: TestContext, seen: ReturnType<typeof history>, refusalMs: number, query: Parameters<ReturnType<typeof history>["look"]>[0]) {
  const beginsMs = performance.now();
  const clock = context.mock.method(performance, "now", () => beginsMs + seen.refusals() * refusalMs);
  try {
    return { reading: await seen.look(query), failure: null };
  } catch (error: unknown) {
    return { reading: null, failure: (error as Error).cause instanceof DiagnosedFailure ? ((error as Error).cause as DiagnosedFailure).diagnosis : error };
  } finally {
    clock.mock.restore();
  }
}

test("a look at a page beside many lost entries has 20 seconds to find them, then the other record alone is asked, and without that the answer names the time", async (context) => {
  const look = async (refusalMs: number, lostByFirst: readonly number[]) => {
    const seen = history(30_000);
    seen.pages.readEntries = true;
    seen.unreadableEntries.set(seen.records.second, numbers(19_001, 900));
    if (lostByFirst.length > 0) seen.unreadableEntries.set(seen.records.first, lostByFirst);
    const { reading, failure } = await slowly(context, seen, refusalMs, { order: "newestFirst", afterOrdinal: 19_905 });
    return { failure, told: reading && [reading.completeness.comparison, reading.events.length, reading.completeness.damaged], tookMs: seen.refusals() * refusalMs };
  };
  assert.deepEqual((await look(6, [25_000])).told, ["compared", 50, 901]);
  const late = await look(20, []);
  assert.deepEqual(late.told, ["oneRecordUsable", 50, 0]);
  assert.ok(late.tookMs > 19_000 && late.tookMs < 21_000, `${String(late.tookMs)} ms`);
  const refused = await look(20, [25_000]);
  assert.deepEqual([refused.told, refused.failure], [null, FailureDiagnosis.ActionHistoryTooLong]);
});

test("no entry counts as damaged that a look had no time to read", async (context) => {
  const answers: string[] = [];
  for (const refusalMs of [0.1, 8, 14]) {
    const seen = history(30_000);
    seen.pages.readEntries = true;
    seen.unreadableEntries.set(seen.records.second, numbers(19_001, 900));
    seen.unreadableEntries.set(seen.records.first, [...numbers(18_996, 3), ...numbers(19_300, 200)]);
    const { reading, failure } = await slowly(context, seen, refusalMs, { afterOrdinal: 18_990 });
    answers.push(reading === null ? String(failure) : `${String(reading.completeness.damaged)} damaged, ${String(reading.marks.filter(({ kind }) => kind === "unreadable").length)} unreadable`);
  }
  assert.deepEqual(answers, ["903 damaged, 0 unreadable", "903 damaged, 0 unreadable", FailureDiagnosis.ActionHistoryTooLong]);
});

test("an entry that the selection of a page was refused, but that can be read, is whole", async () => {
  const seen = history(30_000);
  seen.pages.readEntries = true;
  seen.pages.ofSelection = numbers(19_001, 30);
  const { completeness, events, marks } = await seen.look({ order: "newestFirst", afterOrdinal: 19_040 });
  assert.deepEqual([completeness.comparison, completeness.damaged, events.length, marks], ["compared", 0, 50, []]);
});
