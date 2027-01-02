import assert from "node:assert/strict";
import test from "node:test";

import {
  ScriptFailure,
  decodeIncidentActionRequest,
  decodeIncidentActionResult,
  decodeIncidentActionApiResponse,
  decodeIncidentAuditApiResponse,
  decodeIncidentAuditPage,
  decodeIncidentAuditRequest,
  decodeIncidentDetailApiResponse,
  decodeIncidentListApiResponse,
  decodePublicIncident,
  decodePublicIncidentSnapshot,
  IncidentActionApiErrorCodes,
  IncidentAuditApiErrorCodes,
  IncidentDetailApiErrorCodes,
  IncidentListApiErrorCodes,
  IncidentSnapshotUnavailableMessage,
  PublicApiErrorCode,
} from "@bpmn-lean/platform-contracts";
import { wholeHistory } from "@bpmn-lean/platform-contracts/testing";

const source = {
  kind: "bpmnSource",
  id: "incident.bpmn",
  sha256: "a".repeat(64),
  byteLength: 512,
  declaredEncoding: "UTF-8",
  decodedAs: "UTF-8",
} as const;

const hostingInstance = {
  processInstanceId: "process-1",
  definition: {
    processId: "IncidentProcess",
    version: 1,
    source,
    semanticProfile: "cib-seven-2.2.0:service-task-incident-cancellation",
    startCapabilities: { messageStarts: [], timerStarts: [] },
    sourceOverlay: null,
  },
} as const;

const occurrence = {
  processInstanceId: "process-1",
  elementId: "ServiceTask_Fail",
  activation: 1,
} as const;
const incidentId = { effectId: occurrence, generation: 1 } as const;
const retry = { kind: "retryIncident", incidentId } as const;
const cancel = {
  kind: "cancelIncidentProcess",
  processInstanceId: "process-1",
  incidentId,
} as const;
const incident = {
  hostingInstance,
  incident: {
    kind: "effectExecutionFailed",
    id: incidentId,
    effect: {
      id: occurrence,
      descriptor: { protocol: "cibDelegate", operation: "fail" },
      withheldInputs: 0,
    },
  },
  availableInteractions: [retry, cancel],
} as const;

test("decodes the exact incident and canonical snapshot", () => {
  assert.deepEqual(decodePublicIncident(incident), incident);
  assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [incident] }), {
    incidents: [incident],
  });
});

test("an incident counts the input values of its step, and has no member for one or for its name", () => {
  const given = (effect: object) => ({ ...incident, incident: { ...incident.incident, effect: { ...incident.incident.effect, ...effect } } });
  for (const withheldInputs of [0, 1, 3, Number.MAX_SAFE_INTEGER]) assert.deepEqual(decodePublicIncident(given({ withheldInputs })), given({ withheldInputs }));
  for (const withheldInputs of [-1, 0.5, "3", null, undefined, [], ["secret"]]) assert.throws(() => decodePublicIncident(given({ withheldInputs })), TypeError);
  for (const other of [{ arguments: [] }, { arguments: ["secret"] }, { names: ["secret"] }]) assert.throws(() => decodePublicIncident(given(other)), TypeError);
  assert.throws(() => decodePublicIncidentSnapshot({
    incidents: [], unsupportedIncidents: [{ hostingInstance, entry: { processInstanceId: "process-1", elementId: "Step", reason: "effectArguments" } }],
  }), TypeError, "input values are no reason for a notice");
});

test("an incident and a notice tell how a Script failed in the engine's fixed words, and nothing else", () => {
  const step = { processInstanceId: "process-1", elementId: "Step", reason: "occurrenceRole" };
  const list = (scriptFailure: unknown) => ({
    incidents: [{ ...incident, incident: { ...incident.incident, script: true, scriptFailure } }],
    unsupportedIncidents: [{ hostingInstance, entry: { ...step, scriptFailure } }],
  });
  for (const failure of Object.values(ScriptFailure)) assert.deepEqual(decodePublicIncidentSnapshot(list(failure)), list(failure));
  for (const wrong of ["scriptValue", "script-error-thrown", "Error: secret", null, undefined]) {
    const { incidents, unsupportedIncidents } = list(wrong);
    assert.throws(() => decodePublicIncidentSnapshot({ incidents }), TypeError);
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], unsupportedIncidents }), TypeError);
  }
});

test("an incident of a Script says so with or without a reason, and no other one has a reason", () => {
  const of = (more: object) => ({ ...incident, incident: { ...incident.incident, ...more } });
  assert.deepEqual(decodePublicIncident(of({ script: true })), of({ script: true }));
  for (const wrong of [{ script: false }, { script: undefined }, { script: "javascript" }, { scriptFailure: "scriptThrew" }]) {
    assert.throws(() => decodePublicIncident(of(wrong)), TypeError);
  }
});

test("only an incident of a list says that it may be over, and only that it may", () => {
  const listed = (mayBeOver: unknown) => ({ incidents: [{ ...incident, mayBeOver }] });
  assert.deepEqual(decodePublicIncidentSnapshot(listed(true)), listed(true));
  for (const wrong of [false, null, "retryIncident"]) assert.throws(() => decodePublicIncidentSnapshot(listed(wrong)), TypeError);
  assert.throws(() => decodePublicIncident({ ...incident, mayBeOver: true }), TypeError, "neither a stored incident nor one read by itself does");
});

test("each entry of the list may name its step and the business keys by which a search found it, and no entry read by itself does", () => {
  const key = { processId: "Order", businessKey: "4711" };
  const texts = { stepName: "Charge the card", businessKeys: { thisProcess: key } };
  const step = { processInstanceId: "process-child", elementId: "Step" };
  const listed = (over: object) => ({
    incidents: [{ ...incident, ...over }],
    heldSteps: [{ hostingInstance, heldStep: { id: { life: "life-1", number: 1, occurrence: { ...step, activation: 1 } }, heldAt: "2026-12-28T01:02:03.004Z", reason: "stepFailed", received: "none" }, ...over }],
    unsupportedIncidents: [{ hostingInstance, entry: { ...step, reason: "timer" }, ...over }],
  });
  const marks = { lostStepNames: true, unsearchedBusinessKeys: true, unsearchedStepNames: true };
  for (const snapshot of [listed(texts), listed({ ...texts, mayBeOver: undefined }), { ...listed({}), ...marks }]) {
    const own = JSON.parse(JSON.stringify(snapshot)) as typeof snapshot;
    assert.deepEqual(decodePublicIncidentSnapshot(own), own);
  }
  const { incidents: _none, ...called } = listed({ businessKeys: { between: [key], originalProcess: key } });
  assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [], ...called }), { incidents: [], ...called });
  for (const wrong of [{ stepName: "" }, { stepName: null }, { businessKeys: {} }, { businessKeys: { thisProcess: "4711" } }, { name: "Charge" }]) {
    for (const member of ["incidents", "heldSteps", "unsupportedIncidents"] as const) assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], [member]: listed(wrong)[member] }), TypeError);
  }
  assert.throws(() => decodePublicIncidentSnapshot({ incidents: [{ ...incident, businessKeys: { originalProcess: key } }] }), TypeError, "an incident of the started instance has no other process");
  for (const mark of ["lostStepNames", "unsearchedBusinessKeys", "unsearchedStepNames"]) assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], [mark]: false }), TypeError);
  assert.throws(() => decodePublicIncident({ ...incident, stepName: "Charge the card" }), TypeError);
});

test("decodes an incident of any positive generation and ties its interactions to that generation", () => {
  const generation = 3;
  const laterId = { effectId: occurrence, generation } as const;
  const later = {
    ...incident,
    incident: { ...incident.incident, id: laterId },
    availableInteractions: [
      { ...retry, incidentId: laterId },
      { ...cancel, incidentId: laterId },
    ],
  } as const;
  assert.deepEqual(decodePublicIncident(later), later);
  assert.deepEqual(decodeIncidentActionRequest(later.availableInteractions[0]), later.availableInteractions[0]);
  assert.throws(
    () => decodePublicIncident({ ...later, availableInteractions: [retry, cancel] }),
    /incident identity/u,
  );
  for (const invalid of [0, -1, 1.5, "1", null, Number.MAX_SAFE_INTEGER + 1]) {
    assert.throws(
      () => decodePublicIncident({ ...later, incident: { ...later.incident, id: { ...laterId, generation: invalid } } }),
      /generation must be a positive safe integer/u,
      String(invalid),
    );
  }
});

test("rejects nested identity drift and private locator fields", () => {
  assert.throws(
    () => decodePublicIncident({
      ...incident,
      incident: {
        ...incident.incident,
        effect: {
          ...incident.incident.effect,
          id: { ...occurrence, elementId: "ServiceTask_Other" },
        },
      },
    }),
    /effect identity must equal incident identity/u,
  );
  assert.throws(
    () => decodePublicIncident({ ...incident, locator: "private-host-address" }),
    /public fields/u,
  );
});

test("rejects Cancel Process identity drift", () => {
  assert.throws(
    () => decodePublicIncident({
      ...incident,
      availableInteractions: [
        retry,
        { ...cancel, processInstanceId: "another-process" },
      ],
    }),
    /Cancel Process identity must equal the hosting Process identity/u,
  );
});

test("an incident in a called instance keeps both identities, its Cancel names the hosting one, and a process of another file is told", () => {
  const incidentId = { effectId: { ...occurrence, processInstanceId: "call:9:process-1:3:Pay:1" }, generation: 1 };
  const calledProcess = { processId: "Payment", version: 2, sourceSha256: "a".repeat(64) };
  const called = (more: object, processInstanceId: string = hostingInstance.processInstanceId) => ({
    hostingInstance,
    incident: { ...incident.incident, id: incidentId, effect: { ...incident.incident.effect, id: incidentId.effectId }, ...more },
    availableInteractions: [{ ...retry, incidentId }, { ...cancel, processInstanceId, incidentId }],
  });
  for (const given of [called({}), called({ calledProcess })]) {
    assert.deepEqual(decodePublicIncident(given), given);
    assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [given, incident] }).incidents, [given, incident]);
    for (const interaction of given.availableInteractions) assert.deepEqual(decodeIncidentActionRequest(interaction), interaction);
  }
  assert.throws(() => decodePublicIncident(called({}, incidentId.effectId.processInstanceId)), /hosting Process identity/u, "a called instance is not cancelled alone");
  for (const wrong of [null, { processId: "Payment", version: 2 }, { ...calledProcess, version: 0 }, { ...calledProcess, deployment: 7 }]) {
    assert.throws(() => decodePublicIncident(called({ calledProcess: wrong })), TypeError);
    const entry = { processInstanceId: "called", elementId: "Step", reason: "timer" };
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], unsupportedIncidents: [{ hostingInstance, entry: { ...entry, calledProcess: wrong } }] }), TypeError);
  }
});

test("requires strict scalar-order incident snapshots", () => {
  const later = {
    ...incident,
    hostingInstance: {
      ...hostingInstance,
      processInstanceId: "process-🚀",
    },
    incident: {
      ...incident.incident,
      id: {
        effectId: { ...occurrence, processInstanceId: "process-🚀" },
        generation: 1,
      },
      effect: {
        ...incident.incident.effect,
        id: { ...occurrence, processInstanceId: "process-🚀" },
      },
    },
    availableInteractions: [{
      kind: "retryIncident",
      incidentId: {
        effectId: { ...occurrence, processInstanceId: "process-🚀" },
        generation: 1,
      },
    }],
  } as const;
  assert.deepEqual(
    decodePublicIncidentSnapshot({ incidents: [incident, later] }).incidents,
    [incident, later],
  );
  assert.throws(
    () => decodePublicIncidentSnapshot({ incidents: [later, incident] }),
    /canonical strict ascending order/u,
  );
});

test("a snapshot tells incidents it cannot present by step and fixed reason alone, in canonical order", () => {
  const notice = (elementId: string, reason: string) => ({
    hostingInstance, entry: { processInstanceId: "process-child", elementId, reason },
  });
  const twice = notice("Step", "timer");
  const snapshot = { incidents: [], unsupportedIncidents: [twice, twice, notice("Step_B", "timer")] };
  assert.deepEqual(decodePublicIncidentSnapshot(snapshot), snapshot);
  for (const invalid of [
    [],
    [notice("Step_B", "timer"), twice],
    [notice("Step", "weather")],
    [{ ...twice, entry: { ...twice.entry, value: "private" } }],
    null,
  ]) {
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], unsupportedIncidents: invalid }), TypeError);
  }
});

test("decodes only exact published action requests and closed results", () => {
  assert.deepEqual(decodeIncidentActionRequest(retry), retry);
  assert.deepEqual(decodeIncidentActionRequest(cancel), cancel);
  const results = [
    { state: "committed", actionId: "action-1", interaction: retry },
    {
      state: "rejected",
      actionId: "action-2",
      interaction: cancel,
      engineResult: { kind: "semantic", outcome: "rolledBack" },
    },
    {
      state: "rejected",
      actionId: "action-3",
      interaction: cancel,
      engineResult: { kind: "processClosed", status: "cancelled" },
    },
    { state: "indeterminate", actionId: "action-4", interaction: retry },
    { state: "outcomeUnknown", actionId: "action-6", interaction: retry },
    {
      state: "rejected",
      actionId: "action-5",
      interaction: retry,
      engineResult: { kind: "processClosed", status: "failed" },
    },
  ] as const;
  for (const result of results) {
    assert.deepEqual(decodeIncidentActionResult(result), result);
  }
  assert.throws(
    () => decodeIncidentActionResult({
      ...results[0],
      engineResult: { kind: "processClosed", status: "cancelled" },
    }),
    /public fields/u,
  );
});

test("decodes canonical incident audit and rejects partial exact identity filters", () => {
  const auditEvent = {
    eventId: "event-1",
    actorId: "operator-1",
    recordedAt: "2026-08-14T09:30:00.000Z",
    hostingProcessInstanceId: "process-1",
    incidentId,
    actionId: "action-1",
    actionKind: "retryIncident",
    outcome: "reserved",
  } as const;
  const page = { events: [auditEvent], nextCursor: "v1.MQ", ...wholeHistory } as const;
  assert.deepEqual(decodeIncidentAuditPage(page), page);
  assert.deepEqual(decodeIncidentAuditRequest({
    actorId: "operator-1",
    hostingProcessInstanceId: "process-1",
    incidentProcessInstanceId: "process-1",
    incidentElementId: "ServiceTask_Fail",
    incidentActivation: 1,
    incidentGeneration: 1,
    actionKind: "retryIncident",
    cursor: "v1.MQ",
    limit: 100,
  }), {
    actorId: "operator-1",
    hostingProcessInstanceId: "process-1",
    incidentProcessInstanceId: "process-1",
    incidentElementId: "ServiceTask_Fail",
    incidentActivation: 1,
    incidentGeneration: 1,
    actionKind: "retryIncident",
    cursor: "v1.MQ",
    limit: 100,
  });
  assert.throws(
    () => decodeIncidentAuditRequest({ incidentElementId: "ServiceTask_Fail" }),
    /all be present or all be absent/u,
  );
  const identity = {
    incidentProcessInstanceId: "process-1",
    incidentElementId: "ServiceTask_Fail",
    incidentActivation: 1,
  } as const;
  assert.deepEqual(decodeIncidentAuditRequest({ ...identity, incidentGeneration: 7 }),
    { ...identity, incidentGeneration: 7 });
  for (const incidentGeneration of [0, -1, 1.5, "2", Number.MAX_SAFE_INTEGER + 1]) {
    assert.throws(() => decodeIncidentAuditRequest({ ...identity, incidentGeneration }), /positive safe integer/u);
  }
  assert.throws(
    () => decodeIncidentAuditPage({
      events: [{ ...auditEvent, recordedAt: "2026-08-14T09:30:00Z" }],
      nextCursor: null,
      ...wholeHistory,
    }),
    /canonical millisecond UTC instant/u,
  );
});

test("keeps exact route error subsets, and takes every sentence with a code of the route", () => {
  assert.deepEqual(IncidentListApiErrorCodes, [
    "invalidRequest",
    "methodNotAllowed",
    "forbidden",
    "incidentSnapshotUnavailable",
    "internalFailure",
  ]);
  assert.deepEqual(IncidentDetailApiErrorCodes, [
    ...IncidentListApiErrorCodes,
    "notFound",
    "instanceDeleted",
  ]);
  assert.deepEqual(IncidentActionApiErrorCodes, [
    "invalidRequest",
    "methodNotAllowed",
    "unsupportedMediaType",
    "payloadTooLarge",
    "conflict",
    "cancelUnderway",
    "forbidden",
    "notFound",
    "instanceDeleted",
    "incidentSnapshotUnavailable",
    "internalFailure",
  ]);
  assert.deepEqual(IncidentAuditApiErrorCodes, [
    "invalidRequest",
    "methodNotAllowed",
    "forbidden",
    "operatorNeeded",
    "internalFailure",
  ]);

  const unavailable = {
    error: {
      code: PublicApiErrorCode.IncidentSnapshotUnavailable,
      message: IncidentSnapshotUnavailableMessage,
    },
  } as const;
  assert.deepEqual(decodeIncidentListApiResponse(unavailable), unavailable);
  const entryNotKnown = { error: { ...unavailable.error, message: "Whether this incident is still current is not known." } };
  for (const decode of [decodeIncidentListApiResponse, decodeIncidentDetailApiResponse, decodeIncidentActionApiResponse]) {
    assert.deepEqual(decode(entryNotKnown), entryNotKnown);
  }
  assert.throws(
    () => decodeIncidentDetailApiResponse({
      error: { code: "payloadTooLarge", message: "not a detail error" },
    }),
    /not allowed by this route/u,
  );
  assert.deepEqual(decodeIncidentActionApiResponse({
    error: { code: "conflict", message: "Conflict." },
  }), {
    error: { code: "conflict", message: "Conflict." },
  });
  assert.throws(
    () => decodeIncidentActionApiResponse({
      error: { code: "workSnapshotUnavailable", message: "Not of this route." },
    }),
    /not allowed by this route/u,
  );
  assert.deepEqual(decodeIncidentAuditApiResponse({
    error: { code: "forbidden", message: "Forbidden." },
  }), {
    error: { code: "forbidden", message: "Forbidden." },
  });
  assert.throws(
    () => decodeIncidentAuditApiResponse({
      error: {
        code: "incidentSnapshotUnavailable",
        message: IncidentSnapshotUnavailableMessage,
      },
    }),
    /not allowed by this route/u,
  );
});
