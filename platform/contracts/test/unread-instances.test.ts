import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicIncidentSnapshot, decodeWorkTaskSnapshot, publicUnreadInstances, UnreadCause } from "@bpmn-lean/platform-contracts";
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
  assert.deepEqual(note?.instances?.map(({ hostingInstance }) => hostingInstance.processInstanceId), ["a", "b", "c", "d"]);
  assert.equal(publicUnreadInstances([]), null);
});

test("the task list says that it lacks instances without a record, or nothing of them", () => {
  assert.deepEqual(decodeWorkTaskSnapshot({ tasks: [], unrecordedInstances: true }), { tasks: [], unrecordedInstances: true });
  for (const unrecordedInstances of [false, undefined, null, 1]) assert.throws(() => decodeWorkTaskSnapshot({ tasks: [], unrecordedInstances }), TypeError);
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
