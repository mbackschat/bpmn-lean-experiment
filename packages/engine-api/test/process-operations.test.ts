/**
 * Incident operations: a technical failure under a profile that turns it into an incident, once its runs pass the
 * default retries, shows as an incident wait with its generation; Retry reopens the effect; an operation naming a generation that is not open reaches the kernel,
 * which rejects it as stale in the same step that would apply it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EngineIncidentObservationStatus,
  EngineIncidentOperationKind,
  engineProcessLocatorForCanonicalProcess,
  observeEngineProcessIncidents,
  startBpmnDefinitionVersion,
  submitEngineIncidentOperation,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { ChainState } from "@bpmn-lean/temporal-host/host";

import { deployed, incidentProfile, limits, sha256, testHost, testPopulation, type TestHost } from "./support.ts";

const occurrence = { processInstanceId: "incident-instance", elementId: "ServiceTask_Record", activation: 1 };
const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "incident-instance");
const workflowId = decodeURIComponent(locator.slice("bpmn-process:".length));

/**
 * The `service-task-effect` probe's process without its `camunda:asyncBefore`, which the incident operations do not read
 * and whose job the start would leave standing before the effect.
 */
const effectProcess = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions_ServiceTaskEffectProbe" targetNamespace="https://bpmn-lean.local/engine-api/process-operations">
  <bpmn:process id="Process_ServiceTaskEffectProbe" isExecutable="true">
    <bpmn:startEvent id="StartEvent_1"/>
    <bpmn:serviceTask id="ServiceTask_Record" implementation="urn:bpmn-lean:effect:probe-v1"
      camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>
    <bpmn:endEvent id="EndEvent_1"/>
    <bpmn:sequenceFlow id="Flow_StartToService" sourceRef="StartEvent_1" targetRef="ServiceTask_Record"/>
    <bpmn:sequenceFlow id="Flow_ServiceToEnd" sourceRef="ServiceTask_Record" targetRef="EndEvent_1"/>
  </bpmn:process>
</bpmn:definitions>`);

async function failed(): Promise<TestHost> {
  const host = testHost();
  const bytes = effectProcess;
  const start = await startBpmnDefinitionVersion(await deployed({
    host,
    bytes,
    sourceId: "effect",
    expectedSha256: await sha256(bytes),
    profile: incidentProfile,
    expectedProcessId: "Process_ServiceTaskEffectProbe",
    version: 1,
    processInstanceId: "incident-instance",
    initialVariables: [],
    limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  // CIB's three default retries (`JobEntity.DEFAULT_RETRIES`): the third failed run raises the incident.
  for (const run of [1, 2, 3]) {
    const failure = await host.processes.arrive(workflowId,
      { kind: "effectResult", commandId: `fail-${String(run)}`, occurrence, outcome: { kind: "technicalFailure" } });
    assert.equal(failure.outcome, "committed");
  }
  return host;
}

test("a technical failure shows as one open incident with its generation", async () => {
  const host = await failed();
  const observed = await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" });
  assert.equal(observed.status, EngineIncidentObservationStatus.Observed);
  if (observed.status !== EngineIncidentObservationStatus.Observed) return;
  assert.equal(observed.incidents.length, 1);
  assert.deepEqual(observed.incidents[0]?.id, occurrence);
  assert.equal(observed.incidents[0]?.detail.kind, "incident");
  assert.equal(observed.incidents[0]?.detail["generation"], 1);
});

test("Retry of the open generation commits and closes the incident", async () => {
  const host = await failed();
  const retried = await submitEngineIncidentOperation({
    host, locator, hostingProcessInstanceId: "incident-instance",
    operation: { kind: EngineIncidentOperationKind.RetryIncident, commandId: "retry-1", incident: { occurrence, generation: 1 } },
  }, Infinity);
  assert.deepEqual(retried, { kind: "semantic", commandId: "retry-1", outcome: "committed", code: null });
  const observed = await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" });
  assert.deepEqual(observed, { status: EngineIncidentObservationStatus.Observed, incidents: [] });
});

test("an operation on a generation that is not open is rejected by the kernel as stale and changes nothing", async () => {
  const host = await failed();
  const before = await host.processes.hostView(workflowId);
  for (const kind of [EngineIncidentOperationKind.RetryIncident, EngineIncidentOperationKind.CancelIncidentProcess]) {
    const stale = await submitEngineIncidentOperation({
      host, locator, hostingProcessInstanceId: "incident-instance",
      operation: { kind, commandId: `${kind}-2`, incident: { occurrence, generation: 2 } },
    }, Infinity);
    assert.deepEqual(stale, { kind: "semantic", commandId: `${kind}-2`, outcome: "rejected", code: "incident-generation-stale" });
  }
  assert.deepEqual(await host.processes.hostView(workflowId), before);
});

test("an operation for an instance the locator does not name is unknown, sent to nobody, whether the instance there runs or ended", async () => {
  const host = await failed();
  const cancel = (hostingProcessInstanceId: string, commandId: string) => submitEngineIncidentOperation({
    host, locator, hostingProcessInstanceId,
    operation: { kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId, incident: { occurrence, generation: 1 } },
  }, Infinity);
  const before = await host.processes.hostView(workflowId);
  assert.deepEqual(await cancel("another", "cancel-1"), { kind: "processUnknown", commandId: "cancel-1", processInstanceId: "another" });
  assert.deepEqual(await host.processes.hostView(workflowId), before);
  assert.deepEqual(await cancel("incident-instance", "cancel-2"), { kind: "semantic", commandId: "cancel-2", outcome: "committed", code: null });
  assert.deepEqual(await cancel("another", "cancel-3"), { kind: "processUnknown", commandId: "cancel-3", processInstanceId: "another" });
});

test("an instance that ended or halted is closed though its chain still runs, and a halt that could not be read is no answer", async () => {
  /** What the incidents of `host`'s instance read as while its chain runs on for Signals it owes, `hostView` answering so. */
  const observed = async (host: TestHost, hostView: TestHost["processes"]["hostView"]) => {
    const { processes } = host;
    const running: EngineHost["processes"] = {
      start: (request) => processes.start(request), command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
      observation: (id) => processes.observation(id), publication: (...given) => processes.publication(...given), hostView,
      describe: async (id) => { const described = await processes.describe(id); return described && { ...described, chain: ChainState.Running }; },
    };
    return (await observeEngineProcessIncidents({ host: { ...host, processes: running }, locator, hostingProcessInstanceId: "incident-instance" })).status;
  };
  const open = await failed();
  const halt = { commandId: "host:population", outcome: "unsupported", code: "host.population.registrationCapacity" };
  assert.equal(await observed(open, (id) => open.processes.hostView(id)), EngineIncidentObservationStatus.Observed);
  assert.equal(await observed(open, async (id) => ({ ...await open.processes.hostView(id), halt })), EngineIncidentObservationStatus.Closed);
  assert.equal(await observed(open, () => Promise.reject(new Error("no Worker answers"))), EngineIncidentObservationStatus.Unavailable);
  const ended = await failed();
  await submitEngineIncidentOperation({ host: ended, locator, hostingProcessInstanceId: "incident-instance",
    operation: { kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId: "cancel", incident: { occurrence, generation: 1 } } }, Infinity);
  assert.equal(await observed(ended, (id) => ended.processes.hostView(id)), EngineIncidentObservationStatus.Closed);
});

test("Cancel ends the process when the profile lets an incident cancel it, and sent again is told so", async () => {
  const host = await failed();
  const cancel = (commandId: string) => submitEngineIncidentOperation({
    host, locator, hostingProcessInstanceId: "incident-instance",
    operation: { kind: EngineIncidentOperationKind.CancelIncidentProcess, commandId, incident: { occurrence, generation: 1 } },
  }, Infinity);
  const committed = { kind: "semantic", commandId: "cancel-1", outcome: "committed", code: null };
  assert.deepEqual(await cancel("cancel-1"), committed);
  assert.deepEqual(await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "incident-instance" }),
    { status: EngineIncidentObservationStatus.Closed });
  assert.deepEqual(await cancel("cancel-1"), committed);
  assert.deepEqual(await cancel("cancel-2"),
    { kind: "processClosed", commandId: "cancel-2", receipt: { processInstanceId: "incident-instance", status: "cancelled" } });
});
