/** The cancellation of an instance: it names the instance and no step, in its request, its answer and its audit. */
import assert from "node:assert/strict";
import test from "node:test";

import {
  decodeIncidentActionRequest,
  decodeIncidentActionResult,
  decodeIncidentAuditEvent,
  decodeIncidentAuditRequest,
  incidentAuditSubjectColumns,
  incidentAuditSubjectParts,
} from "@bpmn-lean/platform-contracts";

const cancel = { kind: "cancelInstance", processInstanceId: "instance" } as const;
const effectId = { processInstanceId: "instance", elementId: "Step", activation: 1 } as const;
const incidentId = { effectId, generation: 2 } as const;
const heldStepId = { life: "life-1", number: 3, occurrence: { ...effectId, processInstanceId: "called" } } as const;

test("a cancellation names its instance and nothing else", () => {
  assert.deepEqual(decodeIncidentActionRequest(cancel), cancel);
  for (const invalid of [{ kind: cancel.kind }, { ...cancel, processInstanceId: "" }, { ...cancel, incidentId }, { ...cancel, reason: "text" }]) {
    assert.throws(() => decodeIncidentActionRequest(invalid), TypeError);
  }
});

test("only a cancellation can find too many steps open", () => {
  const refused = { state: "rejected", actionId: "action", interaction: cancel, engineResult: { kind: "tooManyOpenSteps" } } as const;
  assert.deepEqual(decodeIncidentActionResult(refused), refused);
  assert.throws(() => decodeIncidentActionResult({ ...refused, engineResult: { kind: "tooManyOpenSteps", limit: 1 } }), /public fields/u);
  for (const interaction of [
    { kind: "retryIncident", incidentId },
    { kind: "cancelIncidentProcess", processInstanceId: "instance", incidentId },
    { kind: "releaseHeldStep", heldStepId },
  ]) assert.throws(() => decodeIncidentActionResult({ ...refused, interaction }), /the action does not name/u);
  assert.throws(() => decodeIncidentActionResult({ ...refused, engineResult: { kind: "heldStepOver" } }), /the action does not name/u);
});

test("an instance that stopped without an end refuses every action, and tells no status", () => {
  for (const interaction of [
    cancel,
    { kind: "retryIncident", incidentId },
    { kind: "cancelIncidentProcess", processInstanceId: "instance", incidentId },
    { kind: "releaseHeldStep", heldStepId },
  ]) {
    const stopped = { state: "rejected", actionId: "action", interaction, engineResult: { kind: "processStopped" } } as const;
    assert.deepEqual(decodeIncidentActionResult(stopped), stopped);
    assert.throws(() => decodeIncidentActionResult({ ...stopped, engineResult: { kind: "processStopped", status: "running" } }), /public fields/u);
    assert.throws(() => decodeIncidentActionResult({ ...stopped, engineResult: { kind: "processClosed", status: "running" } }), /not terminal/u);
  }
});

test("a cancellation's audit event has no step, and its filter finds it by its kind", () => {
  const event = {
    eventId: "event", actorId: "operator", recordedAt: "2026-12-28T01:02:03.004Z", hostingProcessInstanceId: "instance",
    actionId: "action", actionKind: "cancelInstance", outcome: "reserved",
  } as const;
  assert.equal(JSON.stringify(decodeIncidentAuditEvent(event)), JSON.stringify(event));
  assert.throws(() => decodeIncidentAuditEvent({ ...event, incidentId }), /public fields/u);
  assert.throws(() => decodeIncidentAuditEvent({ ...event, heldStepId }), /public fields/u);
  assert.throws(() => decodeIncidentAuditEvent({ ...event, actionKind: "retryIncident" }), /public fields/u);
  assert.equal(decodeIncidentAuditRequest({ limit: 10, actionKind: "cancelInstance" }).actionKind, "cancelInstance");
});

test("a subject is told by its kind, and its columns are empty exactly where it has no such part", () => {
  const none = {
    incident_process_instance_id: null, incident_element_id: null, incident_activation: null, incident_generation: null,
    held_step_life: null, held_step_number: null,
  };
  const instance = { actionKind: "cancelInstance" } as const;
  const incident = { actionKind: "retryIncident", incidentId } as const;
  const held = { actionKind: "releaseHeldStep", heldStepId } as const;
  assert.deepEqual([instance, incident, held].map(incidentAuditSubjectParts), [
    { kind: "instance" },
    { kind: "incident", occurrence: effectId, generation: 2 },
    { kind: "heldStep", occurrence: heldStepId.occurrence, life: "life-1", number: 3 },
  ]);
  assert.deepEqual(incidentAuditSubjectColumns(instance), none);
  assert.deepEqual(incidentAuditSubjectColumns(incident), {
    ...none, incident_process_instance_id: "instance", incident_element_id: "Step", incident_activation: 1, incident_generation: 2,
  });
  assert.deepEqual(incidentAuditSubjectColumns(held), {
    ...none, incident_process_instance_id: "called", incident_element_id: "Step", incident_activation: 1, held_step_life: "life-1", held_step_number: 3,
  });
});
