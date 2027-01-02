import assert from "node:assert/strict";
import { test } from "node:test";

import { currentListSizes, decodePublicIncidentSnapshot, decodeWorkTaskSnapshot, publicAgedReadings, publicUnreadInstances, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { PublicUnreadInstance } from "@bpmn-lean/platform-contracts";

const definition = {
  processId: "Process_1",
  version: 1,
  source: { kind: "bpmnSource", id: "source-1", sha256: "a".repeat(64), byteLength: 7, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "profile-1",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const;

function unread(processInstanceId: string, cause: UnreadCause, sinceEpochMs: number): PublicUnreadInstance {
  return { hostingInstance: { processInstanceId, definition }, cause, sinceEpochMs };
}

const note = publicUnreadInstances([
  unread("b", UnreadCause.Unreadable, 9), unread("a", UnreadCause.Unanswered, 7), unread("c", UnreadCause.Unanswered, 3),
  unread("d", UnreadCause.NotReadYet, 5),
]);

test("the note of a list counts each cause from its earliest failed reading and names the instances in order", () => {
  assert.deepEqual(note?.causes, [
    { cause: "notReadYet", processInstances: 1, sinceEpochMs: 5 },
    { cause: "unanswered", processInstances: 2, sinceEpochMs: 3 }, { cause: "unreadable", processInstances: 1, sinceEpochMs: 9 },
  ]);
  assert.deepEqual(note?.instances?.map(({ hostingInstance }) => hostingInstance.processInstanceId), ["a", "b", "c"], "one not read yet is only counted");
  assert.deepEqual(publicUnreadInstances([unread("d", UnreadCause.NotReadYet, 5)]), { causes: [{ cause: "notReadYet", processInstances: 1, sinceEpochMs: 5 }] });
  const [completed, silent] = [unread("d", UnreadCause.TaskCompleted, 5), unread("a", UnreadCause.Unanswered, 7)];
  const beside = publicUnreadInstances([completed, silent]);
  assert.deepEqual([beside?.causes.map(({ cause }) => cause), beside?.instances?.length], [["taskCompleted", "unanswered"], 1], "nor is one with a completed task named");
  for (const decode of lists) assert.deepEqual(decode({ unread: beside }).unread, beside);
  assert.equal(publicUnreadInstances([]), null);
});

test("the task list says that it lacks instances without a record or could not search all business keys, or nothing of them", () => {
  for (const mark of ["unrecordedInstances", "unsearchedBusinessKeys"]) {
    assert.deepEqual(decodeWorkTaskSnapshot({ tasks: [], [mark]: true }), { tasks: [], [mark]: true });
    for (const value of [false, undefined, null, 1]) assert.throws(() => decodeWorkTaskSnapshot({ tasks: [], [mark]: value }), TypeError);
  }
});

const lists = [
  (over: object) => decodeWorkTaskSnapshot({ tasks: [], ...over }),
  (over: object) => decodePublicIncidentSnapshot({ incidents: [], ...over }),
];

test("an instance that nobody can name is counted among the unreadable ones", () => {
  const named = publicUnreadInstances([unread("a", UnreadCause.Unreadable, 7), unread("b", UnreadCause.Unanswered, 8)], [5, 6]);
  assert.deepEqual(named?.causes, [
    { cause: "unanswered", processInstances: 1, sinceEpochMs: 8 }, { cause: "unreadable", processInstances: 3, sinceEpochMs: 5 },
  ]);
  assert.equal(named?.unnamed, 2);
  const alone = publicUnreadInstances([], [5]);
  assert.deepEqual(alone, { causes: [{ cause: "unreadable", processInstances: 1, sinceEpochMs: 5 }], unnamed: 1 });
  for (const decode of lists) {
    assert.deepEqual(decode({ unread: named }).unread, named);
    assert.deepEqual(decode({ unread: alone }).unread, alone);
    for (const unnamed of [0, 1, 3, null]) assert.throws(() => decode({ unread: { ...named, unnamed } }), TypeError);
  }
});

test("instances that somebody else has counted join the cause that they belong to, and none of them is named", () => {
  const counted = [{ cause: UnreadCause.NotReadYet, processInstances: 4, sinceEpochMs: 8 }, { cause: UnreadCause.TaskCompleted, processInstances: 2, sinceEpochMs: 1 }, { cause: UnreadCause.NotReadYet, processInstances: 3, sinceEpochMs: 2 }] as const;
  const joined = publicUnreadInstances([unread("d", UnreadCause.NotReadYet, 5), unread("a", UnreadCause.Unanswered, 7)], [6], counted);
  assert.deepEqual(joined?.causes, [
    { cause: "notReadYet", processInstances: 8, sinceEpochMs: 2 }, { cause: "taskCompleted", processInstances: 2, sinceEpochMs: 1 },
    { cause: "unanswered", processInstances: 1, sinceEpochMs: 7 }, { cause: "unreadable", processInstances: 1, sinceEpochMs: 6 },
  ]);
  assert.deepEqual([joined?.instances?.length, joined?.unnamed], [1, 1]);
  for (const decode of lists) assert.deepEqual(decode({ unread: joined }).unread, joined);
});

test("a list names the instances that failed the longest ago and counts the others", () => {
  const { namedInstances } = currentListSizes;
  const id = (index: number) => String(index).padStart(4, "0");
  // The later its identity, the longer ago it failed.
  const failed = Array.from({ length: namedInstances + 2 }, (_, index) => unread(id(index), index === 1 ? UnreadCause.Unknown : UnreadCause.Unanswered, 1_000 - index));
  const told = publicUnreadInstances([...failed, unread("new", UnreadCause.NotReadYet, 1)], [7]);
  assert.deepEqual([told?.instances?.length, told?.omittedInstances, told?.unnamed], [namedInstances, 2, 1]);
  assert.deepEqual([told?.instances?.[0].hostingInstance.processInstanceId, told?.causes.map(({ processInstances }) => processInstances)], [id(2), [1, namedInstances + 1, 1, 1]]);
  assert.equal(publicUnreadInstances(failed.slice(2))?.omittedInstances, undefined);
  const { instances, omittedInstances: _omitted, ...without } = told!;
  for (const decode of lists) {
    // Compared as text, because it is long.
    assert.equal(JSON.stringify(decode({ unread: told }).unread), JSON.stringify(told));
    for (const invalid of [
      { ...told, omittedInstances: 1 }, { ...told, omittedInstances: 0 }, { ...without, instances }, { ...without, omittedInstances: 2 }, { ...told, instances: failed.slice(2, 5) },
      { ...told, causes: told!.causes.filter(({ cause }) => cause !== "unreadable"), omittedInstances: 1 },
      { ...told, causes: told!.causes.map((each) => each.cause === "unanswered" ? { ...each, sinceEpochMs: each.sinceEpochMs + 1 } : each) },
    ]) assert.throws(() => decode({ unread: invalid }), TypeError);
  }
});

test("both lists say how many records are lost, or nothing of it", () => {
  for (const decode of lists) {
    assert.equal((decode({ lostRecords: 2 }) as { lostRecords?: number }).lostRecords, 2);
    for (const lostRecords of [0, -1, undefined, null, "1"]) assert.throws(() => decode({ lostRecords }), TypeError);
  }
  const [tasks, incidents] = lists;
  assert.deepEqual(tasks!({ lostRecordsNotCounted: true }), { tasks: [], lostRecordsNotCounted: true });
  for (const invalid of [{ lostRecordsNotCounted: false }, { lostRecordsNotCounted: true, lostRecords: 2 }]) assert.throws(() => tasks!(invalid), TypeError);
  assert.deepEqual(incidents!({ lostTaskRecords: 2 }), { incidents: [], lostTaskRecords: 2 }, "the incidents say it of the tasks too");
  for (const lostTaskRecords of [0, -1, undefined, null, "1"]) assert.throws(() => incidents!({ lostTaskRecords }), TypeError);
  assert.throws(() => tasks!({ lostTaskRecords: 2 }), TypeError);
});

test("a list is aged by its readings that are older than permitted, and silent when no newer one of anybody exists", () => {
  const at = { openInstances: 5, nowEpochMs: 100, maxAgeMs: 30 };
  assert.equal(publicAgedReadings([70, 100], { ...at, lastReadingEpochMs: 100 }), null);
  assert.equal(publicAgedReadings([], { ...at, lastReadingEpochMs: 0 }), null);
  assert.deepEqual(publicAgedReadings([69, 50, 80], { ...at, lastReadingEpochMs: 80 }),
    { processInstances: 2, ofProcessInstances: 5, oldestEpochMs: 50, nothingReadSinceEpochMs: null });
  assert.deepEqual(publicAgedReadings([50, 60], { ...at, lastReadingEpochMs: 60 }),
    { processInstances: 2, ofProcessInstances: 5, oldestEpochMs: 50, nothingReadSinceEpochMs: 60 });
});

test("both lists carry their age and what they leave out, and refuse every other shape", () => {
  const aged = { processInstances: 2, ofProcessInstances: 5, oldestEpochMs: 50, nothingReadSinceEpochMs: 60 };
  for (const decode of lists) {
    assert.deepEqual(decode({ aged }).aged, aged);
    assert.deepEqual(decode({ aged: { ...aged, nothingReadSinceEpochMs: null } }).aged?.nothingReadSinceEpochMs, null);
    for (const invalid of [
      undefined, null, {}, { ...aged, processInstances: 0 }, { ...aged, processInstances: 6 }, { ...aged, nothingReadSinceEpochMs: 49 }, { ...aged, message: "secret" },
    ]) assert.throws(() => decode({ aged: invalid }), TypeError);
  }
  for (const decode of lists) {
    assert.equal(decode({ everyInstanceAskedSinceEpochMs: 50 }).everyInstanceAskedSinceEpochMs, 50);
    assert.equal(Object.hasOwn(decode({}), "everyInstanceAskedSinceEpochMs"), false);
    for (const invalid of [undefined, null, -1, 1.5, "50"]) assert.throws(() => decode({ everyInstanceAskedSinceEpochMs: invalid }), TypeError);
  }
  const [tasks, incidents] = lists;
  for (const more of [{ allTasks: { counted: 101 } }, { allTasks: { counted: 0 } }, { allTasks: { counted: 1_000, isMore: true }, nextPage: "W_-9" }]) assert.deepEqual(tasks!(more), { tasks: [], ...more });
  for (const more of [
    { allTasks: undefined }, { allTasks: 101 }, { allTasks: {} }, { allTasks: { counted: -1 } }, { allTasks: { counted: 1.5 } }, { allTasks: { counted: 1, isMore: false } },
    { allTasks: { counted: 1, other: true } }, { nextPage: "W_-9" }, { allTasks: { counted: 101 }, nextPage: "a b" }, { allTasks: { counted: 101 }, nextPage: null }, { omittedTasks: 1 },
  ]) assert.throws(() => tasks!(more), TypeError, JSON.stringify(more));
  assert.deepEqual(incidents!({ omittedIncidents: 1, omittedHeldSteps: 2 }), { incidents: [], omittedIncidents: 1, omittedHeldSteps: 2 });
  for (const omitted of [0, -1, 1.5, null]) {
    assert.throws(() => incidents!({ omittedIncidents: omitted }), TypeError);
    assert.throws(() => incidents!({ omittedHeldSteps: omitted }), TypeError);
  }
});

test("both lists carry the note, with or without the instances, and refuse every other shape", () => {
  assert.ok(note?.instances);
  const [cause] = note.causes;
  const [instance] = note.instances;
  for (const read of [
    (value: unknown) => decodeWorkTaskSnapshot({ tasks: [], unread: value }).unread,
    (value: unknown) => decodePublicIncidentSnapshot({ incidents: [], unread: value }).unread,
  ]) {
    assert.deepEqual(read(note), note);
    assert.deepEqual(read({ causes: note.causes }), { causes: note.causes });
    for (const invalid of [
      undefined, null, {}, { causes: [] }, { causes: note.causes.toReversed() }, { causes: [cause, cause] },
      { causes: [{ ...cause, cause: "weather" }] }, { causes: [{ ...cause, processInstances: 0 }] }, { causes: [{ ...cause, sinceEpochMs: -1 }] },
      { causes: [{ ...cause, message: "secret" }] },
      { ...note, instances: [] }, { ...note, instances: note.instances.toReversed() }, { ...note, instances: [instance] },
      { ...note, instances: note.instances.map((item) => ({ ...item, message: "secret" })) },
    ]) assert.throws(() => read(invalid), TypeError);
  }
});
