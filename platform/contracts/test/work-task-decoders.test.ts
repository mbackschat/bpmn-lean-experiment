import assert from "node:assert/strict";
import test from "node:test";

import {
  candidateGroupOf,
  decodeCanonicalWorkAuditTimestamp,
  decodePublicTaskDetail,
  decodePublicWorkTask,
  decodeWorkAuditPage,
  decodeWorkClaimRequest,
  decodeWorkClaimResult,
  decodeWorkCompletionRequest,
  decodeWorkCompletionResult,
  decodeWorkApiErrorResponse,
  decodeWorkFreeRequest,
  decodeWorkReleaseResult,
  decodeWorkTaskSnapshot,
  isHistoryWhole,
  PublicApiErrorCode,
  WorkApiErrorCodes,
} from "@bpmn-lean/platform-contracts";
import { wholeHistory } from "@bpmn-lean/platform-contracts/testing";

const definition = {
  processId: "approval-process",
  version: 1,
  source: {
    kind: "bpmnSource",
    id: "approval.bpmn",
    sha256: "a".repeat(64),
    byteLength: 123,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  },
  semanticProfile: "cib-seven-2.2.0:user-task-assignment-form-metadata",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const;

const workTask = {
  task: {
    id: {
      processInstanceId: "process-child",
      elementId: "Task_Review",
      activation: 1,
    },
    name: "Review request",
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  },
  hostingInstance: {
    processInstanceId: "process-root",
    definition,
  },
  claimGeneration: 0,
  claim: null,
  claimableByCurrentActor: true,
} as const;

test("rejects private host addressing recursively from a Work snapshot", () => {
  assert.throws(
    () => decodeWorkTaskSnapshot({
      tasks: [{ ...workTask, workflowId: "private-workflow-address" }],
    }),
    /public fields/u,
  );
});

test("decodes a complete Work snapshot in the order the server gives, with each task once", () => {
  const laterTask = {
    ...workTask,
    task: {
      ...workTask.task,
      id: { ...workTask.task.id, activation: 2 },
    },
  };
  const input = { tasks: [workTask, laterTask] };

  assert.deepEqual(decodeWorkTaskSnapshot(input), input);
  assert.deepEqual(decodeWorkTaskSnapshot({ tasks: [laterTask, workTask] }).tasks, [laterTask, workTask]);
  assert.throws(() => decodeWorkTaskSnapshot({ tasks: [workTask, laterTask, workTask] }), /each task once/u);
  assert.throws(
    () => decodeWorkTaskSnapshot({
      tasks: [{
        ...workTask,
        task: {
          ...workTask.task,
          id: { ...workTask.task.id, activation: Number.MAX_SAFE_INTEGER + 1 },
        },
      }],
    }),
    /positive safe integer/u,
  );
});

test("a task names the business keys that are known, and that of the original process only where it is another", () => {
  const key = { processId: "Order", businessKey: "4711" };
  const named = (businessKeys: unknown, processInstanceId = "called-1") =>
    ({ tasks: [{ ...workTask, task: { ...workTask.task, id: { ...workTask.task.id, processInstanceId } }, businessKeys }] });
  const own = workTask.hostingInstance.processInstanceId;
  for (const input of [named({ thisProcess: key, originalProcess: key }), named({ originalProcess: key }), named({ thisProcess: key }), named({ thisProcess: key }, own), named({ thisProcess: key, between: [key, key], originalProcess: key }), named({ between: [key] })]) {
    assert.deepEqual(decodeWorkTaskSnapshot(input), input);
  }
  for (const wrong of [named({}), named({ originalProcess: key }, own), named({ thisProcess: { ...key, businessKey: "" } }), named({ thisProcess: { businessKey: "4711" } }), named({ caller: key }), named({ between: [] }), named({ between: key }), named({ between: [key] }, own), named(null)]) {
    assert.throws(() => decodeWorkTaskSnapshot(wrong), TypeError);
  }
});

test("a task says that a release loses it, and only of a task that somebody holds", () => {
  const held = { ...workTask, claimGeneration: 1, claim: { actorId: "anna", generation: 1 }, claimableByCurrentActor: false, lostByRelease: true };
  assert.deepEqual(decodePublicWorkTask(held), held);
  for (const wrong of [{ ...held, lostByRelease: false }, { ...held, claim: null }]) assert.throws(() => decodePublicWorkTask(wrong), TypeError);
});

test("a notice says that another release stored it, and only that it did", () => {
  const notice = { hostingInstance: workTask.hostingInstance, entry: { processInstanceId: "process-child", elementId: "Step", reason: "assignee" } };
  const snapshot = (beforeUpdate: unknown) => ({ tasks: [], unsupportedTasks: [notice, { ...notice, beforeUpdate }] });
  assert.deepEqual(decodeWorkTaskSnapshot(snapshot(true)), snapshot(true));
  for (const wrong of [false, null, 1]) assert.throws(() => decodeWorkTaskSnapshot(snapshot(wrong)), TypeError);
});

test("only a task of a list says that it may be over, and only that it may", () => {
  const listed = (mayBeOver: unknown) => ({ tasks: [{ ...workTask, mayBeOver }] });
  assert.deepEqual(decodeWorkTaskSnapshot(listed(true)), listed(true));
  for (const wrong of [false, null, "taskCompleted"]) assert.throws(() => decodeWorkTaskSnapshot(listed(wrong)), TypeError);
  assert.throws(() => decodePublicWorkTask({ ...workTask, mayBeOver: true }), TypeError, "a task read by itself is known to be open");
});

test("a snapshot tells tasks it cannot present by step and fixed reason alone, in canonical order", () => {
  const notice = (elementId: string, reason: string) => ({
    hostingInstance: workTask.hostingInstance, entry: { processInstanceId: "process-child", elementId, reason },
  });
  const twice = notice("Step", "assignee");
  const snapshot = { tasks: [], unsupportedTasks: [twice, twice, notice("Step_B", "assignee")] };
  assert.deepEqual(decodeWorkTaskSnapshot(snapshot), snapshot);
  for (const invalid of [
    [],
    [notice("Step_B", "assignee"), twice],
    [notice("Step", "weather")],
    [{ ...twice, entry: { ...twice.entry, value: "private" } }],
    null,
  ]) {
    assert.throws(() => decodeWorkTaskSnapshot({ tasks: [], unsupportedTasks: invalid }), TypeError);
  }
});

const valueVersions = ["RBNvo1WzZ4oRRq0W9-hkng"] as const;

test("a completion of a generated form submits a string, a Boolean, null or what is stored, and nothing beside `kept`", () => {
  const request = (value: unknown) => ({ taskId: workTask.task.id, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value }] });
  for (const value of [{ kind: "string", value: "yes" }, { kind: "boolean", value: false }, { kind: "null" }, { kind: "kept" }]) {
    assert.deepEqual(decodeWorkCompletionRequest(request(value)), request(value));
  }
  for (const value of [{ kind: "kept", value: "yes" }, { kind: "absent" }, { kind: "unsupported" }, { kind: "integer", value: 5 }]) {
    assert.throws(() => decodeWorkCompletionRequest(request(value)), TypeError);
  }
});

test("requires one version for the value of each field", () => {
  const field = { key: "approved", type: "boolean", currentValue: { kind: "absent" }, compatibility: "compatible" };
  for (const invalid of [undefined, [], [...valueVersions, ...valueVersions], ["short"], [7]]) {
    assert.throws(() => decodePublicTaskDetail({ workTask, form: { fields: [field], ...(invalid === undefined ? {} : { valueVersions: invalid }) } }), TypeError);
  }
});

test("rejects a Boolean field whose current string value is called compatible", () => {
  assert.throws(
    () => decodePublicTaskDetail({
      workTask,
      form: {
        fields: [{
          key: "approved",
          type: "boolean",
          currentValue: { kind: "string", value: "false" },
          compatibility: "compatible",
        }],
        valueVersions,
      },
    }),
    /compatibility/u,
  );
});

test("preserves absent, null, false, and string false without coercion", () => {
  const details = [
    {
      workTask,
      form: {
        fields: [{
          key: "approved",
          type: "boolean",
          currentValue: { kind: "absent" },
          compatibility: "compatible",
        }],
        valueVersions,
      },
    },
    {
      workTask,
      form: {
        fields: [{
          key: "approved",
          type: "boolean",
          currentValue: { kind: "null" },
          compatibility: "compatible",
        }],
        valueVersions,
      },
    },
    {
      workTask,
      form: {
        fields: [{
          key: "approved",
          type: "boolean",
          currentValue: { kind: "boolean", value: false },
          compatibility: "compatible",
        }],
        valueVersions,
      },
    },
    {
      workTask,
      form: {
        fields: [{
          key: "approved",
          type: "boolean",
          currentValue: { kind: "string", value: "false" },
          compatibility: "incompatible",
        }],
        valueVersions,
      },
    },
    {
      workTask,
      form: {
        fields: [{
          key: "approved",
          type: "boolean",
          currentValue: { kind: "unsupported" },
          compatibility: "incompatible",
        }],
        valueVersions,
      },
    },
  ] as const;

  for (const detail of details) {
    assert.deepEqual(decodePublicTaskDetail(detail), detail);
  }
  assert.throws(
    () => decodePublicTaskDetail({
      workTask,
      form: {
        fields: [{
          key: "other-key",
          type: "boolean",
          currentValue: { kind: "null" },
          compatibility: "compatible",
        }],
        valueVersions,
      },
    }),
    /must match the published metadata field/u,
  );
});

test("keeps absent metadata distinct from null and refuses private nested fields", () => {
  const metadataFreeTask = {
    ...workTask,
    task: {
      id: workTask.task.id,
      name: workTask.task.name,
      state: workTask.task.state,
    },
  };
  const input = { workTask: metadataFreeTask, form: null };

  assert.deepEqual(decodePublicTaskDetail(input), input);
  assert.throws(
    () => decodePublicTaskDetail({
      workTask: {
        ...metadataFreeTask,
        task: { ...metadataFreeTask.task, metadata: null },
      },
      form: null,
    }),
    /metadata must be an object/u,
  );
  assert.throws(
    () => decodePublicTaskDetail({
      ...input,
      form: { fields: [], locator: "private" },
    }),
    /must be null without published form metadata/u,
  );
});

test("a task whose model names no group says so by having none, with a form or without", () => {
  const { metadata, ...task } = workTask.task;
  assert.ok("form" in metadata);
  const withForm = { ...workTask, task: { ...task, metadata: { form: metadata.form } } };
  assert.deepEqual(decodePublicWorkTask(withForm), withForm);
  assert.deepEqual([workTask, withForm, { ...workTask, task }].map((shown) => candidateGroupOf(decodePublicWorkTask(shown).task)), [metadata.assignment.candidates[0].id, null, null]);
  for (const wrong of [{}, { assignment: null }, { form: metadata.form, group: "reviewers" }, { assignment: { candidates: [] } }]) {
    assert.throws(() => decodePublicWorkTask({ ...workTask, task: { ...task, metadata: wrong } }));
  }
});

test("decodes exact claim, release, and completion requests and results", () => {
  const taskId = workTask.task.id;
  const claimRequest = { actionId: "claim-1", expectedGeneration: 0 };
  const claimResult = {
    taskId,
    claim: { actorId: "demo-user", generation: 1 },
  };
  const releaseResult = {
    taskId,
    claimGeneration: 2,
    released: true,
  };
  const completionRequest = {
    taskId,
    expectedClaimGeneration: 1,
    submittedValues: [{ key: "approved", value: { kind: "boolean", value: false } }],
  };

  assert.deepEqual(decodeWorkClaimRequest(claimRequest), claimRequest);
  assert.deepEqual(decodeWorkClaimResult(claimResult), claimResult);
  assert.deepEqual(decodeWorkReleaseResult(releaseResult), releaseResult);
  assert.deepEqual(decodeWorkCompletionRequest(completionRequest), completionRequest);
  assert.throws(
    () => decodeWorkCompletionRequest({
      ...completionRequest,
      submittedValues: [{
        key: "approved",
        value: { kind: "string", value: "false", privateType: "boolean" },
      }],
    }),
    /public fields/u,
  );
  assert.throws(
    () => decodeWorkClaimRequest({ ...claimRequest, actorId: "caller-chosen" }),
    /public fields/u,
  );
});

test("a freed task names whose claim was taken, and a task that was given back names nobody", () => {
  const taskId = workTask.task.id;
  const request = { taskId, heldBy: "ada", generation: 1 };
  assert.deepEqual(decodeWorkFreeRequest(request), request);
  for (const wrong of [{ taskId, generation: 1 }, { ...request, heldBy: "" }, { ...request, generation: 0 }, { ...request, actorId: "caller-chosen" }]) {
    assert.throws(() => decodeWorkFreeRequest(wrong), JSON.stringify(wrong));
  }
  const result = { taskId, claimGeneration: 2, released: true, heldBy: "ada" };
  assert.deepEqual(decodeWorkReleaseResult(result), result);
  assert.throws(() => decodeWorkReleaseResult({ ...result, heldBy: null }));

  const event = (action: object) => ({
    events: [{ eventId: "event-1", actorId: "olga", recordedAt: "2026-08-12T12:34:56.789Z", hostingProcessInstanceId: "root", taskId, action }], nextCursor: null, ...wholeHistory,
  });
  const freed = event({ kind: "release", actionId: "free-1", outcome: "released", heldBy: "ada" });
  assert.deepEqual(decodeWorkAuditPage(freed), freed);
  assert.throws(() => decodeWorkAuditPage(event({ kind: "claim", actionId: "claim-1", outcome: "claimed", heldBy: "ada" })), /public fields/u);
});

test("decodes every closed completion result without inventing engine success", () => {
  const taskId = workTask.task.id;
  const results = [
    { state: "committed", actionId: "complete-1", taskId },
    {
      state: "rejected",
      actionId: "complete-2",
      taskId,
      engineResult: { kind: "semantic", outcome: "rolledBack" },
    },
    {
      state: "rejected",
      actionId: "complete-3",
      taskId,
      engineResult: { kind: "processClosed" },
    },
    {
      state: "rejected",
      actionId: "complete-6",
      taskId,
      engineResult: { kind: "notTaken" },
    },
    { state: "rejected", actionId: "complete-8", taskId, engineResult: { kind: "notTaken", waitsForService: true } },
    ...(["taskNotOpen", "valueTooLarge", "resultNotStorable", "tooMuchData", "tooMuchForScript", "tooManySteps", "tooManyTimers", "keyMissing", "keyEmpty", "keyNotText", "endsWithOutputs"] as const).map((reason) => ({
      state: "rejected", actionId: "complete-7", taskId, engineResult: { kind: "semantic", outcome: "unsupported", reason },
    } as const)),
    { state: "indeterminate", actionId: "complete-4", taskId },
  ] as const;

  for (const result of results) {
    assert.deepEqual(decodeWorkCompletionResult(result), result);
  }
  for (const engineResult of [{ kind: "notTaken", waitsForService: false }, { kind: "notTaken", waitsForService: "yes" },
    { kind: "notTaken", code: "host.capacity.updates" }, { kind: "processClosed", waitsForService: true }]) {
    assert.throws(() => decodeWorkCompletionResult({ state: "rejected", actionId: "complete-8", taskId, engineResult }), TypeError);
  }
  assert.throws(
    () => decodeWorkCompletionResult({
      state: "rejected",
      actionId: "complete-5",
      taskId,
      engineResult: { kind: "semantic", outcome: "committed" },
    }),
    /outcome is not public/u,
  );
  for (const reason of ["value-outside-domain", "host.capacity.state", null, undefined]) {
    assert.throws(() => decodeWorkCompletionResult({
      state: "rejected", actionId: "complete-8", taskId, engineResult: { kind: "semantic", outcome: "rejected", reason },
    }), /reason is not public/u, "an engine's own code is no public reason");
  }
});

test("decodes exact audit events, actions, cursors, and canonical timestamps", () => {
  const baseEvent = {
    eventId: "event-1",
    actorId: "demo-user",
    recordedAt: "2026-08-12T12:34:56.789Z",
    hostingProcessInstanceId: "process-root",
    taskId: workTask.task.id,
  } as const;
  const events = [
    { ...baseEvent, action: { kind: "claim", actionId: "claim-1", outcome: "claimed" } },
    {
      ...baseEvent,
      eventId: "event-2",
      action: { kind: "release", actionId: "release-1", outcome: "idempotent" },
    },
    {
      ...baseEvent,
      eventId: "event-3",
      action: { kind: "completion", actionId: "complete-1", outcome: "indeterminate" },
    },
  ] as const;
  const page = { events, nextCursor: "v1.b3JkaW5hbC0z", ...wholeHistory };

  assert.deepEqual(decodeWorkAuditPage(page), page);
  assert.equal(
    decodeCanonicalWorkAuditTimestamp(baseEvent.recordedAt),
    baseEvent.recordedAt,
  );
  for (const invalid of [
    "2026-08-12T12:34:56Z",
    "2026-08-12T14:34:56.789+02:00",
    "2026-02-30T12:34:56.789Z",
  ]) {
    assert.throws(
      () => decodeWorkAuditPage({
        events: [{ ...events[0], recordedAt: invalid }],
        nextCursor: null,
        ...wholeHistory,
      }),
      /canonical millisecond UTC instant/u,
    );
  }
  assert.throws(
    () => decodeWorkAuditPage({ events, nextCursor: "v1.padded=", ...wholeHistory }),
    /unpadded v1 base64url cursor/u,
  );
  assert.throws(
    () => decodeWorkAuditPage({ events: [events[0], events[0]], nextCursor: null, ...wholeHistory }),
    /must not repeat an event identity/u,
  );
});

test("Work errors accept the exact extended code set and reject private fields", () => {
  assert.deepEqual(WorkApiErrorCodes, [
    "invalidRequest",
    "methodNotAllowed",
    "unsupportedMediaType",
    "payloadTooLarge",
    "notFound",
    "internalFailure",
    "conflict",
    "forbidden",
    "formValidationFailed",
    "formValueIncompatible",
    "workSnapshotUnavailable",
    "operatorNeeded",
    "completionUnderway",
    "instanceDeleted",
  ]);
  for (const code of WorkApiErrorCodes) {
    if (code === "formValidationFailed") continue;
    const input = { error: { code, message: `${code} response` } };
    assert.deepEqual(
      decodeWorkApiErrorResponse(input),
      input,
    );
  }
  assert.throws(
    () => decodeWorkApiErrorResponse(
      {
        error: {
          code: PublicApiErrorCode.WorkSnapshotUnavailable,
          message: "Snapshot unavailable.",
          locator: "private",
        },
      },
    ),
    /public fields/u,
  );
});

test("decodes the marks of a history in their order, and refuses an answer that hides them", () => {
  const [first, second] = ["event-1", "event-2"].map((eventId) => ({
    eventId, actorId: "demo-user", recordedAt: "2026-08-12T12:34:56.789Z", hostingProcessInstanceId: "process-root", taskId: workTask.task.id,
    action: { kind: "claim", actionId: `claim-${eventId}`, outcome: "claimed" },
  }));
  const marks = [
    { kind: "missing", position: 0, count: 2 }, { kind: "oneRecord", position: 1 }, { kind: "inDoubt", position: 2, versions: [first, second] },
    { kind: "inDoubt", position: 2, versions: [] }, { kind: "unreadable", position: 2, count: 1 },
  ];
  const page = { events: [first, second], nextCursor: null, marks, completeness: { comparison: "compared", damaged: 4, missing: 2, notCopied: 0 } };
  assert.deepEqual(decodeWorkAuditPage(page), page);
  const older = { newestCompared: 10_000, upTo: 15_000, lastCheck: { state: "compared", through: 20_000, beganAt: "2027-01-02T05:10:00.000Z", isLate: false, unmarked: 0 } };
  for (const told of [older, { ...older, lastCheck: { state: "none", isLate: true } }, { ...older, lastCheck: { state: "notComparable", beganAt: older.lastCheck.beganAt, isLate: false } }]) assert.deepEqual(decodeWorkAuditPage({ ...page, completeness: { ...page.completeness, older: told } }).completeness.older, told);
  const lacking = { marks: [], completeness: { comparison: "compared", damaged: 0, missing: 0, notCopied: 0, incompleteIndexes: 1 } };
  assert.deepEqual(decodeWorkAuditPage({ ...page, ...lacking }), { ...page, ...lacking });
  const unmarked = { comparison: "compared", damaged: 0, missing: 0, notCopied: 0, older: { ...older, lastCheck: { ...older.lastCheck, unmarked: 1 } } };
  for (const told of [{ marks: [], completeness: unmarked }, { marks: [marks[1]], completeness: unmarked }]) assert.deepEqual(decodeWorkAuditPage({ ...page, ...told }), { ...page, ...told }, "what the check counted makes no history whole");
  const sound = { comparison: "compared", damaged: 0, missing: 0, notCopied: 0 };
  const deleted = { marks: [{ kind: "deleted", position: 1, count: 40_000 }], completeness: { ...sound, hasDeleted: true } };
  for (const told of [deleted, { ...deleted, marks: [] }]) assert.deepEqual(decodeWorkAuditPage({ ...page, ...told }), { ...page, ...told }, "deleted entries are no damage");
  assert.equal(isHistoryWhole(decodeWorkAuditPage({ ...page, ...deleted }).completeness), true);
  for (const wrong of [
    { ...deleted, completeness: sound }, { ...deleted, completeness: { ...sound, hasDeleted: false } }, { ...deleted, marks: [{ kind: "deleted", position: 1, count: 0 }] },
    { ...deleted, marks: [...deleted.marks, { kind: "notCopied", position: 1 }] },
    { marks: undefined }, { completeness: undefined }, { completeness: wholeHistory.completeness }, { completeness: { ...page.completeness, comparison: "guessed" } },
    { completeness: { ...page.completeness, damaged: -1 } }, { completeness: { ...page.completeness, older: undefined } }, { completeness: { ...page.completeness, incompleteIndexes: 0 } },
    ...[{}, { ...older, newestCompared: 0 }, { ...older, upTo: 0 }, { ...older, lastCheck: null }, { newestCompared: 1, upTo: 1 }, { ...older, lastCheck: { state: "none" } }, { ...older, lastCheck: { ...older.lastCheck, state: "notComparable" } },
      { ...older, lastCheck: { ...older.lastCheck, state: "begun" } }, { ...older, lastCheck: { ...older.lastCheck, beganAt: "yesterday" } }, { ...older, lastCheck: { ...older.lastCheck, damaged: 1 } }]
      .map((told) => ({ completeness: { ...page.completeness, older: told } })), { marks: [marks[1], marks[0]] }, { marks: [{ kind: "oneRecord", position: 2 }] },
    { marks: [{ kind: "missing", position: 3, count: 1 }] }, { marks: [{ kind: "missing", position: 0, count: 0 }] }, { marks: [{ kind: "lost", position: 0 }] },
    { marks: [{ kind: "inDoubt", position: 0, versions: [{}] }] }, { marks: [{ kind: "oneRecord", position: 0, count: 1 }] },
  ]) assert.throws(() => decodeWorkAuditPage({ ...page, ...wrong }), TypeError, JSON.stringify(wrong));
});
