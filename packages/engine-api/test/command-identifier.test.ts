/**
 * The length of a command identifier: names of instances and records are derived of it, one for each instance a command
 * starts, so a longer one than any other identifier is refused where the engine API takes a command, before anything is sent.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionMessageStartStatus,
  EngineDefinitionStartStatus,
  EngineIncidentOperationKind,
  EnginePopulationCommandStatus,
  EnginePopulationResultStatus,
  EngineMessagePublicationMode,
  broadcastEngineSignal,
  cancelEngineProcess,
  compileBpmnDefinition,
  completeWork,
  engineCommandIdentifierTooLongCode,
  engineDefinitionMessageStartWorkflowId,
  engineProcessLocatorForCanonicalProcess,
  evaluateEngineStartConditions,
  observeEnginePopulationResult,
  prepareBpmnDefinitionMessageStart,
  publishEngineMessage,
  releaseEngineHold,
  removeEngineProcessVariables,
  setEngineProcessVariables,
  startBpmnDefinitionVersion,
  submitEngineIncidentOperation,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

/** 1,024 bytes in 512 characters, and the same with one byte more. */
const longest = "ä".repeat(512);
const longer = `${longest}x`;

const instance = "instance";
const address = (host: EngineHost) => ({ host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, instance), hostingProcessInstanceId: instance });
const occurrence = { processInstanceId: instance, elementId: "Task", activation: 1 };

const taskProcess = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:t">
  <bpmn:process id="Work" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:userTask id="Task"/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Task"/><bpmn:sequenceFlow id="f2" sourceRef="Task" targetRef="End"/>
  </bpmn:process></bpmn:definitions>`);

async function running(processInstanceId = instance): Promise<TestHost> {
  const host = testHost();
  const started = await startBpmnDefinitionVersion(await deployed({ host, bytes: taskProcess, sourceId: "work", expectedSha256: await sha256(taskProcess),
    profile: standardProfile, expectedProcessId: "Work", version: 1, processInstanceId, initialVariables: [], limits }));
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
  return host;
}

const instanceCommands = {
  completion: (host: EngineHost, commandId: string) => completeWork({ ...address(host), completion: { commandId, taskId: occurrence, values: [] } }, Infinity),
  retry: (host: EngineHost, commandId: string) => submitEngineIncidentOperation({ ...address(host),
    operation: { kind: EngineIncidentOperationKind.RetryIncident, commandId, incident: { occurrence, generation: 1 } } }, Infinity),
  cancellation: (host: EngineHost, commandId: string) => cancelEngineProcess({ ...address(host), commandId }, Infinity),
  "setting variables": (host: EngineHost, commandId: string) => setEngineProcessVariables({ ...address(host), commandId, subject: { processInstanceId: instance },
    values: [{ name: "n", value: { kind: "integer", value: 1 } }] }, Infinity),
  "removing variables": (host: EngineHost, commandId: string) => removeEngineProcessVariables({ ...address(host), commandId, subject: { processInstanceId: instance }, names: ["n"] }, Infinity),
};

for (const [what, send] of Object.entries(instanceCommands)) {
  test(`a command to an instance, ${what}, is taken under an identifier of 1,024 bytes and refused under a longer one before it is sent`, async () => {
    const host = await running();
    const before = await host.processes.hostView(engineWorkflowId());
    const silent = { ...host, processes: { command: () => Promise.reject(new Error("sent")) } } as unknown as EngineHost;
    assert.deepEqual(await send(silent, longer), { kind: "semantic", commandId: longer, outcome: "rejected", code: engineCommandIdentifierTooLongCode });
    assert.deepEqual(await host.processes.hostView(engineWorkflowId()), before);
    const taken = await send(host, longest);
    assert.ok(taken.kind === "semantic" && taken.code !== engineCommandIdentifierTooLongCode, JSON.stringify(taken));
  });
}

const engineWorkflowId = () => decodeURIComponent(engineProcessLocatorForCanonicalProcess(testPopulation, instance).slice("bpmn-process:".length));

test("the release of a held step is refused under a longer identifier before it is sent", async () => {
  const host = await running();
  const silent = { ...host, processes: { release: () => Promise.reject(new Error("sent")) } } as unknown as EngineHost;
  const hold = { life: "life", number: 1, occurrence };
  assert.deepEqual(await releaseEngineHold({ ...address(silent), commandId: longer, hold }, Infinity),
    { kind: "refused", commandId: longer, code: engineCommandIdentifierTooLongCode });
  assert.deepEqual(await releaseEngineHold({ ...address(host), commandId: longest, hold }, Infinity), { kind: "over", commandId: longest });
});

const populationCommands = {
  publication: (host: EngineHost, commandId: string) => publishEngineMessage({ host, commandId, message: { kind: "name", name: "m" }, definition: null, criteria: [],
    payload: null, variables: [], businessKey: null, mode: EngineMessagePublicationMode.ExecutionsOnly }),
  broadcast: (host: EngineHost, commandId: string) => broadcastEngineSignal({ host, commandId, signal: { kind: "name", name: "s" }, variables: [] }),
  evaluation: (host: EngineHost, commandId: string) => evaluateEngineStartConditions({ host, commandId, definition: null, variables: [], businessKey: null }),
};

for (const [what, send] of Object.entries(populationCommands)) {
  test(`the ${what} is taken under an identifier of 1,024 bytes, and one under a longer identifier is refused with the limit named and recorded nowhere`, async () => {
    const host = await running();
    const refused = await send(host, longer);
    assert.ok(refused.status === EnginePopulationCommandStatus.Refused);
    assert.equal(refused.failure.code, engineCommandIdentifierTooLongCode);
    assert.match(refused.failure.evidence, /1025 bytes.*at most 1024/u);
    assert.deepEqual(await observeEnginePopulationResult({ host, commandId: longer }), { status: EnginePopulationResultStatus.Unknown });
    assert.equal((await send(host, longest)).status, EnginePopulationCommandStatus.Resolved);
  });
}

// What an earlier version took keeps its answer: the repeat of a command that the population holds is that command.
test("a broadcast the population already holds under a longer identifier is answered when it is repeated", async () => {
  const host = await running();
  await host.population.command("broadcast", { commandId: longer, address: { name: "s" }, variables: [] });
  const recorded = await observeEnginePopulationResult({ host, commandId: longer });
  assert.ok(recorded.status === EnginePopulationResultStatus.Settled);
  const repeated = await populationCommands.broadcast(host, longer);
  assert.ok(repeated.status === EnginePopulationCommandStatus.Resolved);
  assert.deepEqual(repeated.result.resolution, recorded.result.resolution);
});

test("a Message start is refused under a longer identifier with the limit named", async () => {
  const host = testHost();
  const bytes = await scenarioBytes("message-start-event/process.bpmn");
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "m", profile: standardProfile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error("not admitted");
  const request = await deployed({ host, bytes, sourceId: "m", expectedSha256: await sha256(bytes), expectedByteLength: bytes.byteLength, profile: standardProfile,
    expectedProcessId: compiled.definition.ref.definitionKey, version: 1, expectedStarts: compiled.capabilities.starts,
    messageStart: { startEventId: "MessageStart_ApprovalRequest", channel: { kind: "operationMessage", interfaceId: "Interface_ProcessMessages",
      interfaceOperationId: "Operation_ReceiveApprovalRequest", messageId: "Message_ApprovalRequest" } } as const,
    processInstanceId: "m", commandId: longest, workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "m"), limits });
  assert.equal((await prepareBpmnDefinitionMessageStart(request)).status, EngineDefinitionMessageStartStatus.Admitted);
  const refused = await prepareBpmnDefinitionMessageStart({ ...request, commandId: longer });
  assert.ok(refused.status === EngineDefinitionMessageStartStatus.Rejected);
  assert.equal(refused.failure.code, engineCommandIdentifierTooLongCode);
  assert.match(refused.failure.evidence, /1025 bytes.*at most 1024/u);
});

// The engine names such a start's command after its instance, so its identifier is six bytes longer than the instance's.
test("an instance is started under an identity of 1,024 bytes", async () => {
  await running("i".repeat(1_024));
});
