/** Compilation in Product 2's terms: its definition identity, its start capabilities, and its catalog's profiles. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { EngineDefinitionCompilationStatus, compileBpmnDefinition } from "@bpmn-lean/engine-api";
import {
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
  unknownProfileCode,
} from "@bpmn-lean/platform-engine-gateway";

import { limits, profileRelations, register, scenarioBytes, sha256, standardProfile, testHost } from "./support.ts";

const { platformCompilationResult } = await import(new URL("../dist/definition-compilation-result.js", import.meta.url).href) as
  typeof import("../src/definition-compilation-result.ts");

function gateway(): BpmnEngineGateway {
  return new BpmnEngineGateway({ ...limits, host: testHost(), profileRelations });
}

test("an accepted Message start definition carries Product 2's identity and its operation-channel start", async () => {
  const bytes = await scenarioBytes("message-start-event/process.bpmn");
  const digest = await sha256(bytes);
  const result = await gateway().compileDefinition({
    bytes, resources: [], sourceId: "approval", semanticProfile: standardProfile, expectedSha256: digest });
  assert.equal(result.status, DefinitionCompilationStatus.Accepted);
  if (result.status !== DefinitionCompilationStatus.Accepted) return;
  assert.deepEqual(result.source, {
    kind: "bpmnSource",
    id: "approval",
    sha256: digest,
    byteLength: bytes.byteLength,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  });
  assert.deepEqual(result.diagnostics, []);
  assert.deepEqual(result.notices, []);
  assert.equal(result.definition.semanticProfile, standardProfile);
  assert.equal(result.definition.sourceOverlay, null);
  assert.deepEqual(result.startCapabilities.messageStarts, [{
    startEventId: "MessageStart_ApprovalRequest",
    channel: {
      kind: "operationMessage",
      interfaceId: "Interface_ProcessMessages",
      interfaceOperationId: "Operation_ReceiveApprovalRequest",
      messageId: "Message_ApprovalRequest",
    },
  }]);
  assert.deepEqual(result.startCapabilities.timerStarts, []);
});

test("a Message start without an Operation is published by its Message, whose name the notices tell", async () => {
  const source = (semanticProfile: string) => ({ bytes: new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
<message id="M" name="Order received"/><process id="P" isExecutable="true"><startEvent id="S"><messageEventDefinition messageRef="M"/></startEvent>
<sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`), resources: [], sourceId: "s", semanticProfile, expectedSha256: undefined });
  const result = await gateway().compileDefinition(source(standardProfile));
  assert.equal(result.status, DefinitionCompilationStatus.Accepted);
  if (result.status !== DefinitionCompilationStatus.Accepted) return;
  assert.deepEqual(result.startCapabilities.messageStarts, [{ startEventId: "S", channel: { kind: "directMessage", messageId: "M" } }]);
  assert.deepEqual((await gateway().readDefinitionNotices(source(standardProfile)))?.messageNames, [{ messageId: "M", name: "Order received" }]);
});

test("the notices of a source and its tasks are read whatever admission says, and a source that cannot be read tells none", async () => {
  const refused = new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
<process id="P" isExecutable="false"><userTask id="Review"/></process></definitions>`);
  const request = (bytes: Uint8Array, semanticProfile: string = standardProfile) =>
    ({ bytes, resources: [], sourceId: "s", semanticProfile, expectedSha256: undefined });
  assert.equal((await gateway().compileDefinition(request(refused))).status, DefinitionCompilationStatus.Rejected);
  const read = await gateway().readDefinitionNotices(request(refused));
  assert.deepEqual([read?.notices, read?.userTasks.map(({ elementId }) => elementId), read?.declared.length], [[], ["Review"], 1]);
  assert.equal(await gateway().readDefinitionNotices(request(new TextEncoder().encode("<definitions/>"))), null);
  assert.equal(await gateway().readDefinitionNotices(request(refused, "unknown")), null);
});

test("a compilation and the later reading tell the days of history that the engine read, whatever admission says of the value", async () => {
  const request = (value: string, isExecutable = true) => ({ bytes: new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
id="D" targetNamespace="urn:t"><process id="P" isExecutable="${String(isExecutable)}" camunda:historyTimeToLive="${value}"><startEvent id="S"/><sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`),
  resources: [], sourceId: "s", semanticProfile: "days", expectedSha256: undefined });
  const reading = new BpmnEngineGateway({ ...limits, host: testHost(), profileRelations: (profile) => profile === "days" ? ["CIB-AGR-0034"] : null });
  const compiled = await reading.compileDefinition(request("P5D"));
  assert.ok(compiled.status === DefinitionCompilationStatus.Accepted, JSON.stringify(compiled));
  assert.deepEqual(compiled.historyDays, { kind: "days", days: 5 });
  assert.deepEqual((await reading.readDefinitionNotices(request("P1Y", false)))?.historyDays, { kind: "notUnderstood", text: "P1Y" });
});

test("an accepted compilation carries the engine's notices, in order and unchanged", async () => {
  const compiled = await compileBpmnDefinition({
    bytes: await scenarioBytes("user-task-preserved-notation/process.bpmn"),
    sourceId: "approval",
    profile: { id: standardProfile, relations: [] },
    limits: { maxBytes: limits.maxSourceBytes },
  });
  assert.equal(compiled.status, EngineDefinitionCompilationStatus.Accepted);
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) return;
  // The reader cannot yet produce a notice, so two are stated on the engine's answer.
  const notices = [
    { code: "reader.dataArrowIgnored", element: "Task_Review", detail: "DataObjectReference_1" },
    { code: "reader.futureNotice", element: "Task_Review", detail: "Flow_1" },
  ];
  const result = platformCompilationResult({ ...compiled, notices, unbound: [] });
  assert.equal(result.status, DefinitionCompilationStatus.Accepted);
  if (result.status !== DefinitionCompilationStatus.Accepted) return;
  assert.deepEqual(result.notices, notices);
});

test("a Timer start is published with the delay the kernel resolves from its schedule", async () => {
  const bytes = await scenarioBytes("timer-start-event/process.bpmn");
  const result = await gateway().compileDefinition({
    bytes, resources: [], sourceId: "timer", semanticProfile: standardProfile, expectedSha256: undefined });
  assert.equal(result.status, DefinitionCompilationStatus.Accepted);
  if (result.status !== DefinitionCompilationStatus.Accepted) return;
  assert.deepEqual(result.startCapabilities.timerStarts, [{ startEventId: "TimerStart_PT1S", durationMs: 1_000 }]);
});

test("a profile outside the deployment's catalog is a rejected compilation with a stable code", async () => {
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const result = await gateway().compileDefinition({
    bytes, resources: [], sourceId: "approval", semanticProfile: "absent", expectedSha256: undefined });
  assert.equal(result.status, DefinitionCompilationStatus.Rejected);
  assert.equal(result.diagnostics[0]?.code, unknownProfileCode);
  assert.equal(result.source.decodedAs, null);
});

test("a stored version whose profile the catalog does not hold is not registered, and nothing is decided about it", async () => {
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const host = testHost();
  const result = await new BpmnEngineGateway({ ...limits, host, profileRelations }).registerDefinitionVersion({
    bytes, resources: [], sourceId: "approval", semanticProfile: "absent", expectedSha256: await sha256(bytes), expectedProcessId: "Process", version: 1 });
  assert.equal(result.status === DefinitionRegistrationStatus.Undecided && result.failure.code, unknownProfileCode);
  assert.deepEqual(await host.population.deployments(), []);
});

test("bytes that differ from the expected digest are rejected", async () => {
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const result = await gateway().compileDefinition({
    bytes, resources: [], sourceId: "approval", semanticProfile: standardProfile, expectedSha256: "0".repeat(64) });
  assert.equal(result.status, DefinitionCompilationStatus.Rejected);
});

const callsDefinitions = (body: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:calls">${body}</bpmn:definitions>`);

const caller = (calledElement: string): Uint8Array => callsDefinitions(`<bpmn:process id="Caller" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:callActivity id="Call" calledElement="${calledElement}"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><bpmn:sequenceFlow id="f2" sourceRef="Call" targetRef="End"/>
</bpmn:process>`);

test("a file that calls a process of an earlier deployment is accepted and names it; a process nobody deployed is told as unbound", async () => {
  const deployer = gateway();
  const callee = callsDefinitions(`<bpmn:process id="Callee" isExecutable="true">
    <bpmn:startEvent id="Start"/><bpmn:endEvent id="End"/><bpmn:sequenceFlow id="f" sourceRef="Start" targetRef="End"/>
  </bpmn:process>`);
  await register(deployer, { bytes: callee, resources: [], sourceId: "callee", expectedSha256: await sha256(callee), semanticProfile: standardProfile,
    expectedProcessId: "Callee", version: 1 });
  const told = async (called: string) => {
    const result = await deployer.compileDefinition({ bytes: caller(called), resources: [], sourceId: "caller", semanticProfile: standardProfile, expectedSha256: undefined });
    assert.ok(result.status === DefinitionCompilationStatus.Accepted);
    return [result.processes?.called, result.processes?.unbound.map(({ code }) => code)];
  };
  assert.deepEqual(await told("Callee"), [["Callee"], []]);
  assert.deepEqual(await told("Nowhere"), [["Nowhere"], ["work.call.calledProcessMissing"]]);
});
