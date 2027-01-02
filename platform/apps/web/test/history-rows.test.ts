import assert from "node:assert/strict";
import test from "node:test";

import type { HistoryCompleteness, HistoryMark } from "@bpmn-lean/platform-contracts";

import { completenessText, historyRows, historyTone, joinedHistory, mappedHistory } from "../src/history-rows.ts";
import { momentText } from "../src/moment-text.ts";

type Event = Readonly<{ eventId: string }>;
const event = (eventId: string): Event => ({ eventId });
const shown = (history: Readonly<{ events: readonly Event[]; marks: readonly HistoryMark<Event>[] }>) =>
  historyRows(history).map((row) => [row.event?.eventId ?? null, row.note]);

test("every mark stands in its place among the events of all pages read", () => {
  const first = { events: [event("1"), event("2")], marks: [{ kind: "missing", position: 1, count: 2 }, { kind: "oneRecord", position: 1 }] } as const;
  const second = { events: [event("3")], marks: [{ kind: "unreadable", position: 0, count: 1 }, { kind: "inDoubt", position: 1, versions: [event("4a"), event("4b")] }, { kind: "inDoubt", position: 1, versions: [] }] } as const;
  const rows = historyRows(joinedHistory<Event>(first, second));
  assert.deepEqual(rows.map((row) => [row.event?.eventId ?? null, row.note?.slice(0, 25) ?? null]), [
    ["1", null], [null, "2 entries are missing her"], ["2", "This entry is damaged in "], [null, "One entry here cannot be "], ["3", null],
    ["4a", "Version 1 of 2 of one ent"], ["4b", "Version 2 of 2 of one ent"], [null, "One entry here is in doub"],
  ]);
  assert.equal(new Set(rows.map(({ id }) => id)).size, rows.length);
});

test("an entry that is not copied yet is shown with a note of its own", () => {
  assert.deepEqual(shown({ events: [event("1"), event("2")], marks: [{ kind: "notCopied", position: 1 }] }), [["1", null], ["2", "This entry is safe and keeps its place. It is not copied into its second record yet."]]);
});

test("deleted entries are told in their place, and above a selection that cannot tell whose they were", () => {
  const marks = [{ kind: "deleted", position: 0, count: 1 }, { kind: "deleted", position: 1, count: 12_000 }] as const;
  assert.deepEqual(shown({ events: [event("1")], marks }), [[null, "One entry was deleted here together with its ended instance."], ["1", null], [null, "12,000 entries were deleted here together with their ended instances."]]);
  const completeness = { comparison: "compared", damaged: 0, missing: 0, notCopied: 0, hasDeleted: true } as const;
  assert.equal(completenessText(completeness, false), "All entries of this history were compared with their second record and agree with it.");
  assert.match(completenessText(completeness, true), /agree with it\. Entries that were deleted together with their ended instances are not shown here/u);
  assert.equal(historyTone(completeness), historyTone({ comparison: "compared", damaged: 0, missing: 0, notCopied: 0 }));
});

test("the versions of an entry in doubt are shown like events", () => {
  const history = mappedHistory<Event, Event>({ events: [event("1")], marks: [{ kind: "inDoubt", position: 1, versions: [event("2")] }] }, ({ eventId }) => event(`shown ${eventId}`));
  assert.deepEqual(shown(history), [["shown 1", null], ["shown 2", "This entry is in doubt: what is stored of it does not agree."]]);
});

test("the sentence on top says whether the history is whole, and what was compared", () => {
  assert.equal(completenessText({ comparison: "compared", damaged: 0, missing: 0, notCopied: 0 }, false), "All entries of this history were compared with their second record and agree with it.");
  assert.match(completenessText({ comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 }, false), /local mode they are not compared/u);
  assert.match(completenessText({ comparison: "compared", damaged: 1, missing: 2, notCopied: 0 }, false), /^This history is incomplete: 1 entry is damaged and 2 entries are missing\. /u);
  assert.match(completenessText({ comparison: "oneRecordRead", damaged: 0, missing: 1, notCopied: 0 }, false), /^This history is incomplete: 1 entry is missing\. /u);
  assert.match(completenessText({ comparison: "compared", damaged: 0, missing: 0, notCopied: 2 }, false), /^No entry of this history is damaged or missing\. 2 entries are not copied into their second record yet and could not be compared\. They are safe and keep their places, which are marked\./u);
  assert.match(completenessText({ comparison: "compared", damaged: 1, missing: 0, notCopied: 1 }, false), /^This history is incomplete: 1 entry is damaged\. .*1 entry is not copied/u);
  assert.match(completenessText({ comparison: "oneRecordUsable", damaged: 0, missing: 0, notCopied: 3 }, false), /^Only one of the two records of this history can be used.*3 newer entries are not shown/u);
});

test("of a long history the sentence says what was compared now and when the rest was", () => {
  const whole = { comparison: "compared", damaged: 0, missing: 0, notCopied: 0 } as const;
  const beganAt = "2027-01-02T05:10:00.000Z";
  const at = momentText(new Date(beganAt));
  const older = { newestCompared: 10_000, upTo: 90_000, lastCheck: { state: "compared", through: 99_000, beganAt, isLate: false, unmarked: 0 } } as const;
  const now = "The newest 10,000 entries and those shown here were compared with their second record now";
  const complete = `This history is complete, as far as it was checked. ${now}, all others up to number 99,000 on ${at}.`;
  assert.equal(completenessText({ ...whole, older }, false), complete);
  assert.equal(completenessText({ ...whole, older }, true), `${complete} An entry lost since ${at} would not show here yet.`);
  assert.equal(completenessText({ ...whole, older: { ...older, lastCheck: { ...older.lastCheck, isLate: true } } }, false), `${complete} That should happen every day. Tell whoever runs the platform.`);
  const sentence = (lastCheck: NonNullable<HistoryCompleteness["older"]>["lastCheck"], isFiltered = false, upTo = 90_000) =>
    completenessText({ ...whole, older: { ...older, upTo, lastCheck } }, isFiltered).replace(`This history is complete, as far as it was checked. ${now}`, "");
  assert.equal(sentence({ state: "none", isLate: false }, true), ". The older ones, numbers 1 to 90,000, were not checked yet. One of them that was lost would not show here.");
  assert.equal(sentence({ state: "none", isLate: true }), ". The older ones, numbers 1 to 90,000, were not checked yet. That should happen every day. Tell whoever runs the platform.");
  assert.equal(sentence({ state: "notComparable", beganAt, isLate: false }, true), `. The last check of the older ones, on ${at}, could not compare the two records. Tell whoever runs the platform. One of them that was lost would not show here.`);
  assert.equal(sentence(older.lastCheck, true, 120_500), `, all others up to number 99,000 on ${at}. Numbers 99,001 to 120,500 are not checked yet. An entry lost since ${at} would not show here yet.`);
  assert.equal(sentence({ ...older.lastCheck, through: 0 }, true), ". The older ones, numbers 1 to 90,000, were not checked yet. One of them that was lost would not show here.");
  assert.ok(completenessText({ ...whole, damaged: 1, older }, false).endsWith(`Tell whoever runs the platform. ${now}, all others up to number 99,000 on ${at}.`));
  assert.deepEqual([historyTone(whole), historyTone({ ...whole, damaged: 1 })], ["sound", "alarm"]);
  const tones = [
    [older.lastCheck, "sound"], [{ state: "none", isLate: false }, "open"], [{ ...older.lastCheck, through: 0 }, "open"],
    [{ state: "none", isLate: true }, "alarm"], [{ state: "notComparable", beganAt, isLate: false }, "alarm"], [{ ...older.lastCheck, isLate: true }, "alarm"], [{ ...older.lastCheck, unmarked: 1 }, "alarm"],
  ] as const;
  for (const [lastCheck, tone] of tones) assert.equal(historyTone({ ...whole, older: { ...older, lastCheck } }), tone, JSON.stringify(lastCheck));
  const lacking = "Entries can be missing here without a mark, because an index of the database lacks some. Tell whoever runs the platform.";
  assert.equal(completenessText({ ...whole, incompleteIndexes: 1 }, true), lacking);
  assert.equal(historyTone({ ...whole, incompleteIndexes: 1 }), "alarm");
  assert.ok(completenessText({ ...whole, damaged: 1, incompleteIndexes: 2 }, true).endsWith("entries are shown. Entries can be missing here without a mark, because 2 indexes of the database lack some. Tell whoever runs the platform."));
  const counted = (unmarked: number, damaged = 0) => completenessText({ ...whole, damaged, older: { ...older, lastCheck: { ...older.lastCheck, unmarked } } }, false);
  assert.ok(counted(1).startsWith("This history is incomplete: the last check found 1 damaged or missing entry, which is marked only where a page reaches it. Tell whoever runs the platform. "), counted(1));
  assert.ok(counted(1_200, 1).startsWith("This history is incomplete: 1 entry is damaged. Each is marked in its place, also where only some entries are shown. Besides, the last check found 1,200 more damaged or missing entries, which are marked only where a page reaches them. Tell"), counted(1_200, 1));
});
