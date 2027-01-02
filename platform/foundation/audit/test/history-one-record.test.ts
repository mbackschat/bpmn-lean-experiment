/** What a look shows where the second record does not reach as far as the first, or where only one of the two can be used. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { damage, event, history } from "./support/two-records.ts";

const compared = { comparison: "compared", damaged: 0, missing: 0, notCopied: 0 } as const;
const alone = { ...compared, comparison: "oneRecordUsable" } as const;
const standsAtOdds = (error: Error) => error.cause instanceof DiagnosedFailure && error.cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees;

const tookTooLong = (error: Error) => error.cause instanceof DiagnosedFailure && error.cause.diagnosis === FailureDiagnosis.ActionHistoryTooLong && error.cause.cause instanceof Error;

/** A history of which the last `count` entries wait for their delivery. */
function undelivered(head: number, count: number) {
  const made = history(head);
  for (let ordinal = head - count + 1; ordinal <= head; ordinal += 1) damage(made.records.second, ordinal, null);
  made.heads.second = head - count;
  return made;
}

test("entries that are not copied yet are shown from the first record in their order, and are not damaged", async () => {
  const { look, told } = undelivered(4, 2);
  const marks = [{ kind: "notCopied", position: 2 }, { kind: "notCopied", position: 3 }];
  assert.deepEqual(await look(), { events: [1, 2, 3, 4].map(event), marks, nextCursor: null, completeness: { ...compared, notCopied: 2 } });
  const newest = await look({ order: "newestFirst" });
  assert.deepEqual([newest.events, newest.marks.map(({ position }) => position)], [[4, 3, 2, 1].map(event), [0, 1]]);
  assert.deepEqual(told, [{ ...compared, notCopied: 2 }], "told once");
});

test("an entry that is damaged before it was copied, and one that is gone, are marked as such among those not copied", async () => {
  const { records, look } = undelivered(5, 3);
  damage(records.first, 3, "{");
  damage(records.first, 4, null);
  assert.deepEqual(await look(), {
    events: [1, 2, 5].map(event), nextCursor: null, completeness: { ...compared, damaged: 1, missing: 1, notCopied: 1 },
    marks: [{ kind: "unreadable", position: 2, count: 1 }, { kind: "missing", position: 2, count: 1 }, { kind: "notCopied", position: 2 }],
  });
});

test("the last entries that the first record lost with its head are shown from the second and marked", async () => {
  const { records, heads, look } = history(3);
  damage(records.first, 3, null);
  heads.first = 2;
  const { events, marks, completeness } = await look();
  assert.deepEqual([events, marks, completeness], [[1, 2, 3].map(event), [{ kind: "oneRecord", position: 2 }], { ...compared, damaged: 1 }]);
});

test("where one record cannot be used, the other is shown alone, and the answer says so", async () => {
  for (const [lost, kept] of [["first", "second"], ["second", "first"]] as const) {
    const damages: readonly (readonly [string, (made: ReturnType<typeof history>) => void])[] = [
      ["its head set back alone", ({ heads }) => { heads[lost] = 1; }],
      ["more than a thousand entries gone", ({ records }) => { for (let ordinal = 1; ordinal <= 1_001; ordinal += 1) records[lost].delete(ordinal); }],
      ["none of it that the database can read", ({ records, unreadable }) => { unreadable.add(records[lost]); }],
    ];
    for (const [why, apply] of damages) {
      const made = history(1_010);
      apply(made);
      damage(made.records[kept], 5, "{");
      const seen = await made.look();
      assert.deepEqual([seen.events.length, seen.marks, seen.completeness], [49, [{ kind: "unreadable", position: 4, count: 1 }], { ...alone, damaged: 1 }], `${lost}: ${why}`);
      assert.deepEqual(seen.events[48], event(50));
      await made.look();
      assert.equal(made.told.length, 1, "told once");
    }
  }
});

/** Texts that a search for the entries of an actor does not find, and that say nothing of whom they concern. */
const silentTexts: readonly (readonly [string, string])[] = [
  ["empty", "{}"],
  ["a member under another name", JSON.stringify(event(3)).replace('"actorId"', '"actorIx"')],
  ["another order than every event is written in", `{"actorId":"somebody else","eventId":"3"}`],
  ["a value of another kind", JSON.stringify({ ...event(3), actorId: 7 })],
  ["cut off", JSON.stringify(event(3)).slice(0, -1)],
];
const unreadableMark = { kind: "unreadable", position: 2, count: 1 };

test("a damaged entry that waits for its copy and does not tell whom it concerns is never left out without a mark", async () => {
  for (const [why, text] of silentTexts) {
    const { records, look, told } = undelivered(4, 2);
    damage(records.first, 3, text);
    const { events, marks, completeness } = await look();
    assert.deepEqual([events, marks, completeness], [[1, 2, 4].map(event), [unreadableMark, { kind: "notCopied", position: 2 }], { ...compared, damaged: 1, notCopied: 1 }], why);
    await look();
    assert.equal(told.length, 1, "told once");
  }
});

test("a waiting entry whose text names another actor is left out, and one that nobody can read is shown whomever it names", async () => {
  const { records, look } = undelivered(5, 3);
  damage(records.first, 3, JSON.stringify({ ...event(3), actorId: "somebody else" }));
  damage(records.first, 4, JSON.stringify({ ...event(4), actorId: "somebody else", recordedAt: "yesterday" }));
  const { events, marks, completeness } = await look();
  assert.deepEqual([events, marks, completeness], [[1, 2, 5].map(event), [unreadableMark, { kind: "notCopied", position: 2 }], { ...compared, damaged: 1, notCopied: 2 }]);
});

test("a waiting entry is in doubt where the process beside it is another than the one that it names", async () => {
  const { records, look } = undelivered(4, 2);
  records.first.set(3, { ...records.first.get(3)!, hosting_process_instance_id: Buffer.from("another") });
  // An event from before the column was added can have none.
  records.first.set(4, { ...records.first.get(4)!, hosting_process_instance_id: null });
  const { events, marks, completeness } = await look();
  assert.deepEqual([events, marks, completeness], [[1, 2, 4].map(event), [{ kind: "inDoubt", position: 2, versions: [event(3)] }, { kind: "notCopied", position: 2 }], { ...compared, damaged: 1, notCopied: 1 }]);
});

test("an entry beside which another process stands is found by that one too, as the lists would find it", async () => {
  const { records, lookAtInstance } = undelivered(3, 3);
  records.first.set(2, { ...records.first.get(2)!, hosting_process_instance_id: Buffer.from("another") });
  const { events, marks, completeness } = await lookAtInstance("another");
  assert.deepEqual([events, marks, completeness], [[], [{ kind: "inDoubt", position: 0, versions: [event(2)] }], { ...compared, damaged: 1 }]);
});

test("where more than a thousand waiting entries are damaged, the second record is shown alone, and they count as not copied", async () => {
  const damaged = (count: number) => {
    const made = undelivered(count + 10, count);
    for (let ordinal = 11; ordinal <= count + 10; ordinal += 1) damage(made.records.first, ordinal, "{");
    return made;
  };
  assert.deepEqual((await damaged(1_000).look()).completeness, { ...compared, damaged: 1_000 });
  const { events, marks, completeness } = await damaged(1_001).look();
  assert.deepEqual([events.length, marks, completeness], [10, [], { ...alone, notCopied: 1_001 }]);
});

test("a record that goes on behind its own head is found out at once, and no entry of the other counts as waiting", async () => {
  for (const [lost, kept] of [["second", "first"], ["first", "second"]] as const) {
    const { heads, late, look, sent } = history(3_000);
    heads[lost] = 1;
    // Each of these would read the whole history, and "late" has the look fail where one of them is sent.
    for (const kind of ["portion", "search"]) late.add(kind);
    const { events, completeness } = await look();
    assert.deepEqual([events.length, completeness], [50, alone], kept);
    assert.ok(sent().length <= 8, `${kept}: ${String(sent())}`);
  }
});

test("where very many entries wait, those behind the first ten thousand are judged by the database, and it leaves out none that it cannot judge", async () => {
  const { records, look, sent } = undelivered(12_010, 12_000);
  const unreadable = JSON.stringify({ ...event(1), actorId: "somebody else", recordedAt: "yesterday" });
  // The last one that is read whatever its text says, and one that is left out because its text names somebody else.
  for (const ordinal of [10_010, 10_012]) damage(records.first, ordinal, unreadable);
  // The first one that the database judges, and another.
  for (const ordinal of [10_011, 11_000]) damage(records.first, ordinal, "{}");
  damage(records.first, 12_000, null);
  const { events, marks, completeness } = await look({ order: "newestFirst" });
  assert.deepEqual([events.length, marks.find(({ kind }) => kind === "missing"), completeness], [49, { kind: "missing", position: 10, count: 1 }, { ...compared, damaged: 3, missing: 1, notCopied: 11_996 }]);
  assert.equal(sent().filter((kind) => kind === "portion").length, 10);
});

test("an entry that waits for its copy and that the database cannot read stands unreadable in its place, however many wait", async () => {
  const { records, unreadableEntries, look } = undelivered(12_010, 12_000);
  // One that is read by itself, and one behind the ten thousand of which that is so.
  unreadableEntries.set(records.first, [12, 11_990]);
  const counts = { ...compared, damaged: 2, notCopied: 11_998 };
  const oldest = await look();
  assert.deepEqual([oldest.events.length, oldest.marks[1], oldest.completeness], [49, { kind: "unreadable", position: 11, count: 1 }, counts]);
  const newest = await look({ order: "newestFirst" });
  assert.deepEqual([newest.events.length, newest.marks.find(({ kind }) => kind === "unreadable"), newest.completeness], [49, { kind: "unreadable", position: 20, count: 1 }, counts]);
});

test("a look whose request ends reads no further portion of the waiting entries, and no second record", async () => {
  const waiting = undelivered(3_000, 2_500);
  const ends = new AbortController();
  waiting.following.set("portion", () => { ends.abort(); });
  await assert.rejects(waiting.look({}, ends.signal), /unavailable/u);
  assert.equal(waiting.sent().filter((kind) => kind === "portion").length, 1);
  const oneRecord = history(4);
  oneRecord.heads.second = 1;
  const endsLater = new AbortController();
  oneRecord.following.set("count", () => { endsLater.abort(); });
  await assert.rejects(oneRecord.look({}, endsLater.signal), /unavailable/u);
  assert.equal(oneRecord.sent().filter((kind) => kind === "count").length, 1);
});

test("an action that is stored while only one record can be used does not close the history", async () => {
  for (const [lost, kept] of [["second", "first"], ["first", "second"]] as const) {
    const { records, heads, unreadable, following, look } = history(4);
    unreadable.add(records[lost]);
    let isStored = false;
    const store = () => {
      if (!isStored) records[kept].set(5, history(5).records[kept].get(5)!);
      heads[kept] = 5;
      isStored = true;
    };
    for (const kind of ["head", "count"]) following.set(kind, store);
    const { events, marks, completeness } = await look();
    assert.deepEqual([events, marks, completeness, isStored], [[1, 2, 3, 4].map(event), [], alone, true], kept);
    assert.equal((await look()).events.length, 5, "the next look shows it");
  }
});

test("with one usable record too, a damaged entry that does not tell whom it concerns is never left out without a mark", async () => {
  for (const [lost, kept] of [["first", "second"], ["second", "first"]] as const) {
    for (const [why, text] of silentTexts) {
      const { records, unreadable, look } = history(4);
      unreadable.add(records[lost]);
      damage(records[kept], 3, text);
      const { events, marks, completeness } = await look();
      assert.deepEqual([events, marks, completeness], [[1, 2, 4].map(event), [unreadableMark], { ...alone, damaged: 1 }], `${kept}: ${why}`);
    }
  }
});

test("where the first record was put back alone from an old backup, the longer one is shown, and only if the shorter is exactly its beginning", async () => {
  const putBack = () => {
    const made = history(1_200);
    for (let ordinal = 101; ordinal <= 1_200; ordinal += 1) damage(made.records.first, ordinal, null);
    made.heads.first = 100;
    return made;
  };
  const { events, marks, completeness } = await putBack().look({ order: "newestFirst" });
  assert.deepEqual([events.length, events[0], marks, completeness], [50, event(1_200), [], alone]);
  const another = putBack();
  damage(another.records.first, 50, JSON.stringify({ ...event(50), recordedAt: "2001-01-01T00:00:00.000Z" }));
  await assert.rejects(another.look(), standsAtOdds);
});

test("where the database takes too long for both records, the look fails and nothing else does", async () => {
  for (const byDatabase of [false, true]) {
    const { heads, late, ends, look } = history(3);
    ends.byDatabase = byDatabase;
    heads.first = heads.second = 1;
    late.add("count");
    await assert.rejects(look(), tookTooLong);
  }
  // A rejection that nobody waits for ends the process, and the test runner reports it as a failure of this test.
  await new Promise((resolve) => { setImmediate(resolve); });
});

test("where no record can be read, the look is refused with the words for that", async () => {
  const { records, unreadable, look } = history(3);
  unreadable.add(records.first).add(records.second);
  await assert.rejects(look(), standsAtOdds);
});

test("damage that an earlier look found behind the present end is not counted", async () => {
  const { records, heads, look } = history(5);
  damage(records.second, 5, "{");
  assert.equal((await look()).completeness.damaged, 1);
  damage(records.first, 5, null);
  damage(records.second, 5, null);
  heads.first = heads.second = 4;
  const { events, marks, completeness } = await look();
  assert.deepEqual([events, marks, completeness], [[1, 2, 3, 4].map(event), [], compared]);
});

test("an entry behind both heads closes the history, also where an earlier look found it damaged", async () => {
  const { records, heads, look } = history(5);
  damage(records.second, 5, "{");
  await look();
  heads.first = heads.second = 4;
  await assert.rejects(look(), standsAtOdds);
});

test("newer entries that stand in the unusable record alone are counted", async () => {
  const { records, unreadable, look } = undelivered(4, 2);
  unreadable.add(records.first);
  const { events, marks, completeness } = await look();
  assert.deepEqual([events, marks, completeness], [[1, 2].map(event), [], { ...alone, notCopied: 2 }]);
});

test("a history stays closed where both records are complete and differ in more than a thousand entries, and where neither is complete", async () => {
  const many = history(1_010);
  for (let ordinal = 1; ordinal <= 1_001; ordinal += 1) damage(many.records.second, ordinal, JSON.stringify({ ...event(ordinal), recordedAt: "2001-01-01T00:00:00.000Z" }));
  await assert.rejects(many.look(), standsAtOdds);
  const neither = history(3);
  neither.heads.first = 1;
  neither.heads.second = 1;
  await assert.rejects(neither.look(), standsAtOdds);
});

test("where entries wait and the database cannot read the last page, those of that page alone are marked", async () => {
  const { records, unreadableEntries, look } = undelivered(3_000, 2_500);
  unreadableEntries.set(records.first, [2_999, 3_000]);
  const { completeness } = await look({ order: "newestFirst" });
  assert.deepEqual([completeness.comparison, completeness.damaged], ["compared", 2]);
});

test("a look at two sound records that takes too long is refused with the words for that, and another failure as it is", async () => {
  const { late, look, unreadable, records } = history(3);
  late.add("shown");
  await assert.rejects(look(), tookTooLong);
  late.clear();
  assert.equal((await look()).events.length, 3);
  unreadable.add(records.first).add(records.second);
  await assert.rejects(look(), standsAtOdds);
});
