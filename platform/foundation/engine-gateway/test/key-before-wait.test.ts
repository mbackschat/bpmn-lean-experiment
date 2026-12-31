/**
 * A step after which an instance would wait for a correlated Message without a key to compare is refused, whatever leads to it. The
 * words for each reason are the page's own (`platform/apps/web/test/message-key-texts.test.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  BpmnEngineGateway, BpmnProcessOperationsGateway, BpmnProcessWorkGateway, DefinitionStartStatus, ProcessIncidentObservationStatus,
} from "@bpmn-lean/platform-engine-gateway";

import { correlationProfile, limits, register, scenarioBytes, sha256, testHost } from "./support.ts";

const [wait, property, keyed] = ["MessageCatch_CorrelatedSettlement", "Property_SettlementReference", "Process_SettlementKeyedWait"];
/** Modeled key correlation, beside a Service Task whose handler the host calls. */
const relations = ["CIB-AGR-0001", "CIB-OP-0001", "CIB-LIM-0002", "CIB-EXT-0013", "CIB-OP-0016"];
const text = (value: string) => ({ kind: "string", value }) as const;
const occurrence = { processInstanceId: "I", elementId: "Step", activation: 1 };
const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;

/** The process that waits for the settlement as its first step, or after `step`. */
async function keyedWait(step = "", stepId = ""): Promise<Uint8Array> {
  const source = new TextDecoder().decode(await scenarioBytes("message-key-correlation/keyed-wait.bpmn"));
  if (step === "") return new TextEncoder().encode(source);
  const edited = source.replace(/<bpmn:sequenceFlow\s+id="Flow_Instructed_Correlated"[^>]*\/>/u, `${flow("StartEvent_PaymentInstructed", stepId)}${step}${flow(stepId, wait)}`)
    .replaceAll(/<bpmn:(?:incoming|outgoing)>Flow_Instructed_Correlated<\/bpmn:(?:incoming|outgoing)>/gu, "");
  assert.ok(edited !== source && !edited.includes("Flow_Instructed_Correlated"));
  return new TextEncoder().encode(edited);
}

function engine() {
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations: () => relations });
  const versionOf = async (bytes: Uint8Array, processId: string) =>
    ({ bytes, resources: [], sourceId: "s", expectedSha256: await sha256(bytes), semanticProfile: correlationProfile, expectedProcessId: processId, version: 1 });
  const deploy = async (bytes: Uint8Array, processId: string) => { await register(gateway, await versionOf(bytes, processId)); };
  const start = async (bytes: Uint8Array, processId: string, value?: Readonly<{ kind: "string"; value: string }> | Readonly<{ kind: "integer"; value: number }>) =>
    await gateway.startDefinitionVersion({ ...await versionOf(bytes, processId), processInstanceId: "I", initialVariables: value === undefined ? [] : [{ name: property, value }] });
  const locator = new BpmnProcessWorkGateway(host).canonicalLocator("I");
  return { host, deploy, start, at: { locator, hostingProcessInstanceId: "I" }, workflowId: decodeURIComponent(locator.slice("bpmn-process:".length)) };
}

test("a start is refused for a key that is missing, empty or no text, each told as itself, and a text starts it", async () => {
  const bytes = await keyedWait();
  for (const [value, code, reason] of [[undefined, "correlation-key-unbound", "keyMissing"], [text(""), "correlation-key-empty", "keyEmpty"],
    [{ kind: "integer", value: 4_711 }, "correlation-key-type", "keyNotText"]] as const) {
    const { deploy, start } = engine();
    await deploy(bytes, keyed);
    const refused = await start(bytes, keyed, value);
    assert.ok(refused.status === DefinitionStartStatus.Rejected, JSON.stringify(refused));
    assert.deepEqual(refused.refusal, { outcome: "unsupported", code, reason });
  }
  const { deploy, start } = engine();
  await deploy(bytes, keyed);
  assert.equal((await start(bytes, keyed, text("4711"))).status, DefinitionStartStatus.Started);
});

test("a task whose completion leads into a called process that waits without its key stays open, and the reason is the key", async () => {
  const caller = new TextEncoder().encode(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="https://bpmn-lean.org/scenarios/message-key-correlation/keyed-wait">
    <bpmn:process id="Order" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:userTask id="Task"/><bpmn:callActivity id="Settle" calledElement="${keyed}"/>
    <bpmn:endEvent id="End"/>${flow("Start", "Task")}${flow("Task", "Settle")}${flow("Settle", "End")}</bpmn:process></bpmn:definitions>`);
  const { host, deploy, start, at, workflowId } = engine();
  await deploy(await keyedWait(), keyed);
  await deploy(caller, "Order");
  assert.equal((await start(caller, "Order", text("4711"))).status, DefinitionStartStatus.Started);
  const before = await host.processes.state(workflowId);
  const completed = await new BpmnProcessWorkGateway(host).completeWork({ ...at, stimulus: { kind: "completeUserTaskInstance", commandId: "c",
    taskId: { processInstanceId: "I", elementId: "Task", activation: 1 }, submittedValues: [] } }, Infinity);
  assert.deepEqual(completed, { kind: "semantic", commandId: "c", outcome: "unsupported", reason: "keyMissing" });
  assert.deepEqual(await host.processes.state(workflowId), before, "the caller's own value of that name is not the called process's");
});

/** A step's output `Out` written into the property that the key reads. */
const output = `<bpmn:ioSpecification><bpmn:dataOutput id="Out" itemSubjectRef="ItemDefinition_SettlementReference"/><bpmn:inputSet/><bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
  <bpmn:dataOutputAssociation><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>${property}</bpmn:targetRef></bpmn:dataOutputAssociation>`;

test("a task that itself submits an empty value or a number stays open and is told which, and the text completes it", async () => {
  const bytes = await keyedWait(`<bpmn:userTask id="Step">${output}</bpmn:userTask>`, "Step");
  const { host, deploy, start, at, workflowId } = engine();
  await deploy(bytes, keyed);
  assert.equal((await start(bytes, keyed)).status, DefinitionStartStatus.Started);
  const submit = async (commandId: string, value: Readonly<{ kind: "string"; value: string }> | Readonly<{ kind: "integer"; value: number }>) =>
    await new BpmnProcessWorkGateway(host).completeWork({ ...at, stimulus: { kind: "completeUserTaskInstance", commandId, taskId: occurrence,
      submittedValues: [{ name: "Out", value }] } }, Infinity);
  const before = await host.processes.state(workflowId);
  for (const [value, reason] of [[text(""), "keyEmpty"], [{ kind: "integer", value: 4_711 }, "keyNotText"]] as const) {
    assert.deepEqual(await submit(reason, value), { kind: "semantic", commandId: reason, outcome: "unsupported", reason });
    assert.deepEqual(await host.processes.state(workflowId), before, "nothing of the refused completion stands");
  }
  assert.deepEqual(await submit("text", text("4711")), { kind: "semantic", commandId: "text", outcome: "committed", reason: null });
  assert.deepEqual((await host.processes.hostView(workflowId)).view?.openWaits.map(({ id }) => id.elementId), [wait]);
});

const timer = `<bpmn:intermediateCatchEvent id="Step"><bpmn:timerEventDefinition><bpmn:timeDuration xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>`;
const service = `<bpmn:serviceTask id="Step" implementation="urn:bpmn-lean:effect:probe-v1" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>`;

test("a service whose handler answered with an empty value goes on after one more attempt that answers with a text, and nobody sets a variable", async () => {
  const bytes = await keyedWait(`${service.slice(0, -"/>".length)}>${output}</bpmn:serviceTask>`, "Step");
  const { host, deploy, start, at, workflowId } = engine();
  await deploy(bytes, keyed);
  assert.equal((await start(bytes, keyed)).status, DefinitionStartStatus.Started);
  const operations = new BpmnProcessOperationsGateway(host);
  const answer = async (value: string) => {
    await host.processes.arrive(workflowId, { kind: "effectResult", commandId: "answer", occurrence, outcome: { kind: "success", outputs: [{ name: "Out", value: text(value) }] } });
    const seen = await operations.observeIncidents(at);
    assert.ok(seen.status === ProcessIncidentObservationStatus.Observed);
    return seen.heldSteps;
  };
  const held = await answer("");
  assert.deepEqual(held.map(({ reason, received }) => [reason, received]), [["keyUnusable", "answer"]]);
  assert.equal((await operations.releaseHeldStep({ ...at, commandId: "corrected", heldStepId: held[0]!.id }, Infinity)).kind, "released");
  assert.deepEqual(await answer("4711"), []);
  assert.deepEqual((await host.processes.hostView(workflowId)).view?.openWaits.map(({ id }) => id.elementId), [wait]);
});

for (const [name, step, arrival, received] of [
  ["a Timer", timer, { kind: "timerFire", commandId: "fire", occurrence, logicalTimeMs: 3_601_000 }, "none"],
  ["a service's answer", service, { kind: "effectResult", commandId: "answer", occurrence, outcome: { kind: "success", outputs: [] } }, "answer"],
] as const) {
  test(`${name} that leads to a wait without its key holds the step for that reason, and one more attempt goes on once the value is set`, async () => {
    const bytes = await keyedWait(step, "Step");
    const { host, deploy, start, at, workflowId } = engine();
    await deploy(bytes, keyed);
    assert.equal((await start(bytes, keyed)).status, DefinitionStartStatus.Started);
    const operations = new BpmnProcessOperationsGateway(host);
    // A released Timer fires again at once, while a released service is asked again.
    const attempt = async (released = true) => {
      if (!released || arrival.kind === "effectResult") await host.processes.arrive(workflowId, arrival);
      const seen = await operations.observeIncidents(at);
      assert.ok(seen.status === ProcessIncidentObservationStatus.Observed);
      return seen.heldSteps;
    };
    const first = await attempt(false);
    assert.deepEqual(first.map(({ id, reason, received: brought }) => [id.number, id.occurrence, reason, brought]), [[1, occurrence, "keyUnusable", received]]);
    const release = async (commandId: string, held = first) =>
      assert.equal((await operations.releaseHeldStep({ ...at, commandId, heldStepId: held[0]!.id }, Infinity)).kind, "released");
    await release("too-early");
    const second = await attempt();
    assert.deepEqual(second.map(({ id, reason }) => [id.number, reason]), [[2, "keyUnusable"]], "without the value it is held again");
    assert.equal((await host.processes.command(workflowId, { kind: "command", commandId: "set", processInstanceId: "I",
      action: { kind: "setVariables", values: [{ name: property, value: text("4711") }] } })).outcome, "committed");
    await release("in-time", second);
    assert.deepEqual(await attempt(), []);
    assert.deepEqual((await host.processes.hostView(workflowId)).view?.openWaits.map(({ id }) => id.elementId), [wait]);
  });
}
