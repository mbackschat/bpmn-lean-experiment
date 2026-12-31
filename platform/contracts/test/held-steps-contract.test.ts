/** A held step beside the incidents: its own identity, its fixed words, its release and that release's audit. */
import assert from "node:assert/strict";
import test from "node:test";

import {
  decodeHeldSteps,
  decodeIncidentActionRequest,
  decodeIncidentActionResult,
  decodeIncidentAuditEvent,
  decodeIncidentAuditRequest,
  decodePublicIncidentSnapshot,
  HeldStepReason,
  HeldStepReceived,
  HeldStepRole,
  isSameHold,
  publicHeldSteps,
} from "@bpmn-lean/platform-contracts";
import type { HeldStep, PublicHeldStepId } from "@bpmn-lean/platform-contracts";

function hosting(processInstanceId: string) {
  return {
    processInstanceId,
    definition: {
      processId: "Process", version: 1, semanticProfile: "profile", sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
      source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    },
  } as const;
}

const id: PublicHeldStepId = { life: "life-1", number: 2, occurrence: { processInstanceId: "called", elementId: "Step", activation: 1 } };
const held: HeldStep = { id, heldAt: "2026-12-28T01:02:03.004Z", reason: "answerTooLarge", received: "answer" };
const numbered = (number: number): HeldStep => ({ ...held, id: { ...id, number } });

test("a snapshot tells each held step apart from its incidents, in canonical order", () => {
  const heldSteps = publicHeldSteps([
    { hostingInstance: hosting("b"), heldStep: numbered(1) },
    { hostingInstance: hosting("a"), heldStep: numbered(3) },
    { hostingInstance: hosting("a"), heldStep: numbered(2) },
  ])!;
  assert.deepEqual(heldSteps.map(({ hostingInstance, heldStep }) => [hostingInstance.processInstanceId, heldStep.id.number]), [["a", 2], ["a", 3], ["b", 1]]);
  const snapshot = { incidents: [], heldSteps };
  assert.deepEqual(decodePublicIncidentSnapshot(snapshot), snapshot);
  assert.equal(publicHeldSteps([]), null);
  const [first, second] = heldSteps;
  const marked = { incidents: [], heldSteps: [first, { ...second, mayBeOver: true }] };
  assert.deepEqual(decodePublicIncidentSnapshot(marked), marked);
  for (const invalid of [[], null, [second, first], [first, first], [{ ...first, incident: {} }], [{ ...first, mayBeOver: false }]]) {
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], heldSteps: invalid }), TypeError);
  }
});

test("a held step says when, why and what had arrived in fixed words, and carries no text or value", () => {
  for (const reason of Object.values(HeldStepReason)) for (const received of Object.values(HeldStepReceived)) {
    const step = { ...held, reason, received };
    assert.deepEqual(decodeHeldSteps([step]), [step]);
  }
  for (const role of Object.values(HeldStepRole)) {
    const step = { ...held, id: { ...id, occurrence: { ...id.occurrence, role } } };
    assert.deepEqual(decodeHeldSteps([step]), [step]);
  }
  assert.deepEqual(decodeHeldSteps([{ ...held, script: true }]), [{ ...held, script: true }]);
  for (const invalid of [
    { ...held, script: false },
    { ...held, message: "the handler's text" },
    { ...held, reason: "the handler's text" },
    { ...held, received: "value" },
    { ...held, heldAt: "yesterday" },
    { ...held, id: { ...id, number: 0 } },
    { ...held, id: { ...id, life: "" } },
    { ...held, id: { ...id, occurrence: { ...id.occurrence, role: "another" } } },
  ]) assert.throws(() => decodeHeldSteps([invalid]), TypeError);
  assert.throws(() => decodeHeldSteps([numbered(2), numbered(2)]), /ascend by number/u);
});

test("one hold is one number in one life", () => {
  assert.equal(isSameHold(id, structuredClone(id)), true);
  assert.equal(isSameHold(id, { ...id, number: 3 }), false);
  assert.equal(isSameHold(id, { ...id, life: "life-2" }), false);
});

test("a release names its hold whole, and only a release can find its hold over", () => {
  const release = { kind: "releaseHeldStep", heldStepId: id } as const;
  const retry = { kind: "retryIncident", incidentId: { effectId: id.occurrence, generation: 1 } } as const;
  assert.deepEqual(decodeIncidentActionRequest(release), release);
  assert.throws(() => decodeIncidentActionRequest({ ...release, incidentId: retry.incidentId }), /public fields/u);
  const over = { state: "rejected", actionId: "action", interaction: release, engineResult: { kind: "heldStepOver" } } as const;
  assert.deepEqual(decodeIncidentActionResult(over), over);
  assert.throws(() => decodeIncidentActionResult({ ...over, interaction: retry }), /the action does not name/u);
});

test("a release's audit event names the hold, in the hosting instance or in one it called, and no incident", () => {
  const event = {
    eventId: "event", actorId: "operator", recordedAt: "2026-12-28T01:02:03.004Z", hostingProcessInstanceId: "hosting",
    heldStepId: id, actionId: "action", actionKind: "releaseHeldStep", outcome: "reserved",
  } as const;
  assert.equal(JSON.stringify(decodeIncidentAuditEvent(event)), JSON.stringify(event));
  const { heldStepId: _, ...withoutHold } = event;
  const incidentId = { effectId: { ...id.occurrence, processInstanceId: "hosting" }, generation: 1 };
  assert.throws(() => decodeIncidentAuditEvent({ ...withoutHold, incidentId }), /public fields/u);
  assert.throws(() => decodeIncidentAuditEvent({ ...event, actionKind: "retryIncident" }), /public fields/u);
  assert.deepEqual(decodeIncidentAuditRequest({ actionKind: "releaseHeldStep" }), { actionKind: "releaseHeldStep" });
});
