/** A correlated Message for a process that another file brought is offered on the version that calls it, whose instances wait for it. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import {
  BpmnDefinitionCorrelatedMessageGateway, BpmnEngineGateway, DefinitionCompilationStatus, DefinitionCorrelatedMessageCapabilityStatus,
  DefinitionCorrelatedMessagePublicationStatus, DefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import { engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";
import { decodeDefinitionCorrelatedMessageCapabilities } from "@bpmn-lean/platform-contracts";
import type { PublicCorrelatedMessageCapability } from "@bpmn-lean/platform-contracts";

import { correlationProfile, limits, profileRelations, register, scenarioBytes, testContext, testHost } from "./support.ts";

const settlement = "Process_SettlementCorrelation";

/** A file whose one process calls these, one after the other. */
function calling(processId: string, ...called: readonly [name: string, processId: string][]): Uint8Array {
  const steps = ["Start", ...called.map(([name]) => name), "End"];
  return new TextEncoder().encode(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_${processId}"
  targetNamespace="https://bpmn-lean.org/scenarios/message-key-correlation"><bpmn:process id="${processId}" isExecutable="true">
  <bpmn:startEvent id="Start"/>${called.map(([name, element]) => `<bpmn:callActivity id="${name}" calledElement="${element}"/>`).join("")}<bpmn:endEvent id="End"/>
  ${steps.slice(1).map((step, index) => `<bpmn:sequenceFlow id="Flow_${index}" sourceRef="${steps[index]}" targetRef="${step}"/>`).join("")}</bpmn:process></bpmn:definitions>`);
}
const channel = { kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: "Operation_ConfirmSettlement", messageId: "Message_SettlementConfirmed" } as const;
const message: PublicCorrelatedMessageCapability =
  { catches: [{ elementId: "MessageCatch_CorrelatedSettlement" }], channel, correlationKeyId: "CorrelationKey_SettlementReference" };

/** The same Message, awaited in these called files alone. */
const awaitedIn = (awaited: PublicCorrelatedMessageCapability, ...called: readonly (readonly [bytes: Uint8Array, processId: string, version: number])[]) => {
  const [first, ...rest] = called.map(([bytes, processId, version]) =>
    ({ elementId: "MessageCatch_CorrelatedSettlement", calledProcess: { processId, version, sourceSha256: createHash("sha256").update(bytes).digest("hex") } }));
  assert.ok(first !== undefined);
  return { ...awaited, catches: [first, ...rest] } as const;
};

function deployment() {
  const host = testHost();
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const deploy = async (bytes: Uint8Array, processId: string, version = 1) => {
    const sha256 = createHash("sha256").update(bytes).digest("hex");
    await register(engine, { bytes, resources: [], sourceId: "s", expectedSha256: sha256, semanticProfile: correlationProfile, expectedProcessId: processId, version });
    const compiled = await engine.compileDefinition({ bytes, resources: [], sourceId: "s", semanticProfile: correlationProfile, expectedSha256: undefined });
    assert.ok(compiled.status === DefinitionCompilationStatus.Accepted);
    return { bytes, resources: [], definition: {
      processId, version, source: { id: "s", sha256, byteLength: bytes.byteLength }, semanticProfile: correlationProfile, startCapabilities: compiled.startCapabilities,
    } };
  };
  return { host, engine, deploy, gateway: new BpmnDefinitionCorrelatedMessageGateway(testContext(host)) };
}

test("the version that calls the process offers its Message and delivers it, and the called version's own page reaches no called instance", async () => {
  const { host, engine, deploy, gateway } = deployment();
  const called = await deploy(await scenarioBytes("message-key-correlation/process.bpmn"), settlement);
  const order = await deploy(calling("Order", ["Settle", settlement]), "Order");
  for (const [version, awaited] of [[called, message], [order, awaitedIn(message, [called.bytes, settlement, 1])]] as const) {
    assert.deepEqual(await gateway.describe(version), { status: DefinitionCorrelatedMessageCapabilityStatus.Available, messages: [awaited] });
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

test("a version offers one Message for each channel and key, however many of the files it calls wait with one element ID", async () => {
  const { deploy, gateway } = deployment();
  const settle = new TextDecoder().decode(await scenarioBytes("message-key-correlation/process.bpmn"));
  const edited = (from: string, to: string) => new TextEncoder().encode(settle.replaceAll(from, to));
  const first = await deploy(edited("", ""), settlement);
  await deploy(calling("Middle", ["Settle", settlement]), "Middle");
  // The correction of the called file, and another file from the same template with a Message of its own.
  const corrected = await deploy(edited("Review settlement", "Review the settlement"), settlement, 2);
  const refund = new TextDecoder().decode(edited(settlement, "Process_Refund")).replaceAll("Message_SettlementConfirmed", "Message_RefundConfirmed");
  const refunded = await deploy(new TextEncoder().encode(refund), "Process_Refund");
  const top = await deploy(calling("Top", ["Middle_Call", "Middle"], ["Settle", settlement], ["Refund", "Process_Refund"]), "Top");

  const described = await gateway.describe(top);
  assert.ok(described.status === DefinitionCorrelatedMessageCapabilityStatus.Available);
  const refundMessage = awaitedIn({ ...message, channel: { ...channel, messageId: "Message_RefundConfirmed" } }, [refunded.bytes, "Process_Refund", 1]);
  const settledMessage = awaitedIn(message, [first.bytes, settlement, 1], [corrected.bytes, settlement, 2]);
  const byMessage = (left: PublicCorrelatedMessageCapability, right: PublicCorrelatedMessageCapability) => left.channel.messageId < right.channel.messageId ? -1 : 1;
  assert.deepEqual([...described.messages].sort(byMessage), [refundMessage, settledMessage]);
  const { definition } = top;
  const stored = { ...definition, source: { kind: "bpmnSource", ...definition.source, declaredEncoding: "UTF-8", decodedAs: "UTF-8" }, sourceOverlay: null };
  assert.equal(decodeDefinitionCorrelatedMessageCapabilities({ definition: stored, messages: described.messages }).messages.length, 2);
  for (const each of described.messages) {
    const answer = await gateway.publish({ ...top, message: each, commandId: each.channel.messageId, payload: { kind: "string", value: "ref-1" } });
    assert.ok(answer.status === DefinitionCorrelatedMessagePublicationStatus.Resolved && "outcome" in answer.resolution, JSON.stringify(answer));
    assert.deepEqual(answer.resolution.outcome, { kind: "rejectedNoMatch" });
  }
});
