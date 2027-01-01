import assert from "node:assert/strict";
import test from "node:test";

import type { HistoryMark } from "@bpmn-lean/platform-contracts";

import { completenessText, historyRows, joinedHistory, mappedHistory } from "../src/history-rows.ts";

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

test("the versions of an entry in doubt are shown like events", () => {
  const history = mappedHistory<Event, Event>({ events: [event("1")], marks: [{ kind: "inDoubt", position: 1, versions: [event("2")] }] }, ({ eventId }) => event(`shown ${eventId}`));
  assert.deepEqual(shown(history), [["shown 1", null], ["shown 2", "This entry is in doubt: what is stored of it does not agree."]]);
});

test("the sentence on top says whether the history is whole, and what was compared", () => {
  assert.equal(completenessText({ comparison: "compared", damaged: 0, missing: 0, notCopied: 0 }), "All entries of this history were compared with their second record and agree with it.");
  assert.match(completenessText({ comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 }), /local mode they are not compared/u);
  assert.match(completenessText({ comparison: "compared", damaged: 1, missing: 2, notCopied: 0 }), /^This history is incomplete: 1 entry is damaged and 2 entries are missing\. /u);
  assert.match(completenessText({ comparison: "oneRecordRead", damaged: 0, missing: 1, notCopied: 0 }), /^This history is incomplete: 1 entry is missing\. /u);
  assert.match(completenessText({ comparison: "compared", damaged: 0, missing: 0, notCopied: 2 }), /^No entry of this history is damaged or missing\. 2 entries are not copied into their second record yet and could not be compared\. They are safe and keep their places, which are marked\./u);
  assert.match(completenessText({ comparison: "compared", damaged: 1, missing: 0, notCopied: 1 }), /^This history is incomplete: 1 entry is damaged\. .*1 entry is not copied/u);
  assert.match(completenessText({ comparison: "oneRecordUsable", damaged: 0, missing: 0, notCopied: 3 }), /^Only one of the two records of this history can be used.*3 newer entries are not shown/u);
});
