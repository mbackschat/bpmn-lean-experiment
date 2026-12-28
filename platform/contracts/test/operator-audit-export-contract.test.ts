import assert from "node:assert/strict";
import test from "node:test";

import {
  decodeOperatorAuditExport,
  operatorAuditExportFormat,
  OperatorAuditMaximumCanonicalResponseBytes,
  OperatorAuditMaximumEventsPerStream,
  OperatorAuditMaximumStoredJsonBytesPerStream,
  serializeOperatorAuditExport,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  OperatorAuditExport,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

const definition = {
  processId: "OrderProcess",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "order.bpmn",
    sha256: "a".repeat(64),
    byteLength: 1024,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  },
  semanticProfile: "cib-seven-2.2.0:parallel-user-task-metadata-composition",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const satisfies DeployedDefinitionVersion;

const instance = {
  processInstanceId: "hosting-instance/1",
  definition,
} as const satisfies PublicProcessInstanceIdentity;

const workEvent = {
  eventId: "work-event-1",
  actorId: "worker-1",
  recordedAt: "2026-08-15T12:00:02.000Z",
  hostingProcessInstanceId: instance.processInstanceId,
  taskId: {
    processInstanceId: "semantic-subprocess-1",
    elementId: "ReviewOrder",
    activation: 1,
  },
  action: { kind: "completion", actionId: "complete-1", outcome: "committed" },
} as const;

const incidentEvent = {
  eventId: "incident-event-1",
  actorId: "operator-1",
  recordedAt: "2026-08-15T12:00:01.000Z",
  hostingProcessInstanceId: instance.processInstanceId,
  incidentId: {
    effectId: {
      processInstanceId: instance.processInstanceId,
      elementId: "ChargeCard",
      activation: 1,
    },
    generation: 1,
  },
  actionId: "retry-1",
  actionKind: "retryIncident",
  outcome: "committed",
} as const;

function exportValue(): OperatorAuditExport {
  return {
    format: operatorAuditExportFormat,
    instance,
    work: { headEventId: workEvent.eventId, events: [workEvent] },
    incidentActions: {
      headEventId: incidentEvent.eventId,
      events: [incidentEvent],
    },
    release: null,
  };
}

test("decodes independently ordered Work and incident-action streams", () => {
  const value = exportValue();
  assert.deepEqual(decodeOperatorAuditExport(value, instance), value);
  assert.equal(value.work.events[0]?.recordedAt, "2026-08-15T12:00:02.000Z");
  assert.equal(value.incidentActions.events[0]?.recordedAt, "2026-08-15T12:00:01.000Z");
});

test("tells who released the instance, and nothing of the engine's host", () => {
  const release = { releaseId: "0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b", actorId: "operator-1", recordedAt: "2026-08-15T12:00:03.000Z", cause: "expected", temporalPutBack: true } as const;
  const value = { ...exportValue(), release };
  assert.deepEqual(decodeOperatorAuditExport(value, instance), value);
  for (const wrong of [undefined, { ...release, cause: "lost" }, { ...release, releaseId: "one" }, { ...release, temporalPutBack: undefined }, { ...release, firstRunId: "run" }]) {
    assert.throws(() => decodeOperatorAuditExport({ ...exportValue(), release: wrong }, instance), TypeError);
  }
});

test("preserves each source array and never canonicalizes a cross-stream chronology", () => {
  const laterWork = {
    ...workEvent,
    eventId: "work-event-2",
    recordedAt: "2026-08-15T11:59:59.000Z",
    action: { ...workEvent.action, actionId: "complete-2" },
  } as const;
  const laterIncident = {
    ...incidentEvent,
    eventId: "incident-event-2",
    recordedAt: workEvent.recordedAt,
    actionId: "retry-2",
  } as const;
  const ordered = {
    ...exportValue(),
    work: {
      headEventId: laterWork.eventId,
      events: [workEvent, laterWork],
    },
    incidentActions: {
      headEventId: laterIncident.eventId,
      events: [incidentEvent, laterIncident],
    },
  } as const;
  const bytes = serializeOperatorAuditExport(ordered, instance);
  const independentlyReversed = [{
    ...ordered,
    work: {
      headEventId: workEvent.eventId,
      events: [laterWork, workEvent],
    },
  }, {
    ...ordered,
    incidentActions: {
      headEventId: incidentEvent.eventId,
      events: [laterIncident, incidentEvent],
    },
  }] as const;
  for (const mutation of independentlyReversed) {
    assert.notDeepEqual(serializeOperatorAuditExport(mutation, instance), bytes);
  }
});

test("rejects identity, event, head, and closed-shape corruption", () => {
  const value = exportValue();
  const corruptions = [
    { ...value, instance: { ...instance, processInstanceId: "other-instance" } },
    {
      ...value,
      work: {
        ...value.work,
        events: [{ ...workEvent, hostingProcessInstanceId: "other-instance" }],
      },
    },
    {
      ...value,
      incidentActions: {
        headEventId: workEvent.eventId,
        events: [{ ...incidentEvent, eventId: workEvent.eventId }],
      },
    },
    {
      ...value,
      work: {
        headEventId: workEvent.eventId,
        events: [workEvent, { ...workEvent, eventId: "work-event-2" }],
      },
    },
    {
      ...value,
      work: {
        ...value.work,
        events: [{ ...workEvent, workflowId: "private-workflow" }],
      },
    },
    { ...value, privateOrdinal: 42 },
  ];
  for (const corruption of corruptions) {
    assert.throws(() => decodeOperatorAuditExport(corruption, instance));
  }
  assert.throws(() => decodeOperatorAuditExport({
    ...value,
    work: { headEventId: null, events: [workEvent] },
  }, instance));
  assert.throws(() => decodeOperatorAuditExport({
    ...value,
    work: { headEventId: workEvent.eventId, events: [] },
  }, instance));
  assert.throws(() => decodeOperatorAuditExport({
    ...value,
    work: {
      headEventId: null,
      events: Array.from(
        { length: OperatorAuditMaximumEventsPerStream + 1 },
        (_, index) => ({ ...workEvent, eventId: `work-event-${index}` }),
      ),
    },
  }, instance), /event ceiling/u);
});

test("rejects every private host-field class recursively across the export", () => {
  const value = exportValue();
  const mutations = [
    { label: "engine locator", value: { ...value, locator: "private:instance" } },
    { label: "Workflow ID", value: { ...value, instance: { ...instance, workflowId: "workflow-1" } } },
    { label: "Run ID", value: { ...value, instance: { ...instance, runId: "run-1" } } },
    { label: "Task Queue", value: { ...value, instance: { ...instance, taskQueue: "queue-1" } } },
    { label: "Event History", value: { ...value, work: { ...value.work, eventHistory: [1] } } },
    { label: "Workflow Task", value: { ...value, work: { ...value.work, events: [{ ...workEvent, workflowTask: 7 }] } } },
    { label: "Activity attempt", value: { ...value, work: { ...value.work, events: [{ ...workEvent, action: { ...workEvent.action, activityAttempt: 2 } }] } } },
    { label: "Temporal retry", value: { ...value, incidentActions: { ...value.incidentActions, temporalRetry: 3 } } },
    { label: "transport payload", value: { ...value, incidentActions: { ...value.incidentActions, events: [{ ...incidentEvent, transportPayload: "opaque" }] } } },
    { label: "private ordinal", value: { ...value, privateOrdinal: 42 } },
    { label: "database path", value: { ...value, instance: { ...instance, definition: { ...definition, databasePath: "/private/audit.sqlite" } } } },
    { label: "source cursor", value: { ...value, incidentActions: { ...value.incidentActions, cursor: "private-cursor" } } },
  ] as const;

  for (const mutation of mutations) {
    assert.throws(
      () => decodeOperatorAuditExport(mutation.value, instance),
      TypeError,
      mutation.label,
    );
  }
});

test("publishes the exact v1 resource ceilings", () => {
  assert.equal(OperatorAuditMaximumEventsPerStream, 10_000);
  assert.equal(OperatorAuditMaximumStoredJsonBytesPerStream, 8_000_000);
  assert.equal(OperatorAuditMaximumCanonicalResponseBytes, 16_777_216);
});
