/** A correlated Message for a process that another file brought is offered on the version that calls it, whose instances wait for it. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import {
  BpmnDefinitionCorrelatedMessageGateway, BpmnEngineGateway, DefinitionCompilationStatus, DefinitionCorrelatedMessageCapabilityStatus,
  DefinitionCorrelatedMessagePublicationStatus, DefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import { engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";

import { correlationProfile, limits, profileRelations, register, scenarioBytes, testContext, testHost } from "./support.ts";

const caller = new TextEncoder().encode(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_Order"
  targetNamespace="https://bpmn-lean.org/scenarios/message-key-correlation"><bpmn:process id="Order" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:callActivity id="Settle" calledElement="Process_SettlementCorrelation"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Settle"/><bpmn:sequenceFlow id="Out" sourceRef="Settle" targetRef="End"/></bpmn:process></bpmn:definitions>`);
const channel = { kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: "Operation_ConfirmSettlement", messageId: "Message_SettlementConfirmed" } as const;
const message = { catchEventId: "MessageCatch_CorrelatedSettlement", channel, correlationKeyId: "CorrelationKey_SettlementReference" };

test("the version that calls the process offers its Message and delivers it, and the called version's own page reaches no called instance", async () => {
  const host = testHost();
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const deploy = async (bytes: Uint8Array, processId: string) => {
    const sha256 = createHash("sha256").update(bytes).digest("hex");
    await register(engine, { bytes, resources: [], sourceId: "s", expectedSha256: sha256, semanticProfile: correlationProfile, expectedProcessId: processId, version: 1 });
    const compiled = await engine.compileDefinition({ bytes, resources: [], sourceId: "s", semanticProfile: correlationProfile, expectedSha256: undefined });
    assert.ok(compiled.status === DefinitionCompilationStatus.Accepted);
    return { bytes, resources: [], definition: {
      processId, version: 1, source: { id: "s", sha256, byteLength: bytes.byteLength }, semanticProfile: correlationProfile, startCapabilities: compiled.startCapabilities,
    } };
  };
  const called = await deploy(await scenarioBytes("message-key-correlation/process.bpmn"), "Process_SettlementCorrelation");
  const order = await deploy(caller, "Order");
  const gateway = new BpmnDefinitionCorrelatedMessageGateway(testContext(host));
  for (const version of [called, order]) {
    assert.deepEqual(await gateway.describe(version), { status: DefinitionCorrelatedMessageCapabilityStatus.Available, messages: [message] });
  }

  const started = await engine.startDefinitionVersion({ bytes: order.bytes, resources: [], sourceId: "s", expectedSha256: order.definition.source.sha256,
    semanticProfile: correlationProfile, expectedProcessId: "Order", version: 1, processInstanceId: "order-a", initialVariables: [] });
  assert.equal(started.status, DefinitionStartStatus.Started);
  const calledInstance = "call:7:order-a:6:Settle:1";
  const workflowId = decodeURIComponent(engineProcessLocatorForCanonicalProcess(host.population.population, "order-a").slice("bpmn-process:".length));
  assert.equal((await host.processes.deliver(workflowId, {
    kind: "deliver", commandId: "initialize", trigger: { kind: "message", channel },
    occurrence: { processInstanceId: calledInstance, elementId: "MessageCatch_InitialSettlement", activation: 1 }, payload: { kind: "string", value: "ref-1" },
  })).outcome, "committed");

  const publish = async (version: typeof order, commandId: string) => {
    const answer = await gateway.publish({ ...version, message, commandId, payload: { kind: "string", value: "ref-1" } });
    assert.ok(answer.status === DefinitionCorrelatedMessagePublicationStatus.Resolved && "outcome" in answer.resolution, JSON.stringify(answer));
    return answer.resolution.outcome;
  };
  assert.deepEqual(await publish(called, "to-the-called-version"), { kind: "rejectedNoMatch" });
  assert.deepEqual(await publish(order, "to-the-calling-version"), { kind: "committed", target: { processInstanceId: calledInstance } });
});
