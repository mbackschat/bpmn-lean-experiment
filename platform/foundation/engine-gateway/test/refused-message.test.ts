/** What becomes of a correlated Message that the engine does not deliver, each refusal met by a model or by the engine's own answer. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { NotTakenError, PopulationGoneError, PopulationStandsError, enginePopulationStandsCode, engineShardLostCode, engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { BpmnDefinitionCorrelatedMessageGateway, BpmnEngineGateway, DefinitionCompilationStatus, DefinitionStartStatus } from "@bpmn-lean/platform-engine-gateway";

import { correlationProfile, limits, profileRelations, register, scenarioBytes, sha256, testContext, testHost } from "./support.ts";

const channel = { kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: "Operation_ConfirmSettlement", messageId: "Message_SettlementConfirmed" } as const;
const message = { catches: [{ elementId: "MessageCatch_CorrelatedSettlement" }], channel, correlationKeyId: "CorrelationKey_SettlementReference" } as const;
const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;

/** The step after the correlated wait, which `after` takes the place of under its ID. */
const review = "UserTask_ReviewSettlement";
const withStepAfter = (after: string) => async () => {
  const source = new TextDecoder().decode(await scenarioBytes("message-key-correlation/process.bpmn"));
  const edited = source.replace(/<bpmn:userTask id="UserTask_ReviewSettlement"[\s\S]*?<\/bpmn:endEvent>/u, after);
  assert.notEqual(edited, source);
  return new TextEncoder().encode(edited);
};
const unedited = async () => await scenarioBytes("message-key-correlation/process.bpmn");

/** An instance that waits for the Message with the key `ref-1`, and how one publishes to it. */
async function waiting(model: () => Promise<Uint8Array>) {
  const bytes = await model();
  const host = testHost();
  type Command = typeof host.population.command;
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const compiled = await engine.compileDefinition({ bytes, resources: [], sourceId: "s", semanticProfile: correlationProfile, expectedSha256: undefined });
  assert.ok(compiled.status === DefinitionCompilationStatus.Accepted, JSON.stringify(compiled));
  const { processId } = compiled.definition;
  const version = { bytes, resources: [], sourceId: "s", expectedSha256: await sha256(bytes), semanticProfile: correlationProfile, expectedProcessId: processId, version: 1 };
  await register(engine, version);
  assert.equal((await engine.startDefinitionVersion({ ...version, processInstanceId: "I", initialVariables: [] })).status, DefinitionStartStatus.Started);
  const workflowId = decodeURIComponent(engineProcessLocatorForCanonicalProcess(host.population.population, "I").slice("bpmn-process:".length));
  const deliver = async (commandId: string, elementId: string, correlation?: string) => await host.processes.deliver(workflowId, {
    kind: "deliver", commandId, trigger: { kind: "message", channel }, occurrence: { processInstanceId: "I", elementId, activation: 1 },
    ...(correlation === undefined ? { payload: { kind: "string", value: "ref-1" } }
      : { correlation: [{ target: { kind: "processVariable", name: message.correlationKeyId }, expected: { kind: "string", value: correlation } }] }),
  });
  assert.equal((await deliver("initialize", "MessageCatch_InitialSettlement")).outcome, "committed");
  const definition = { processId, version: 1, source: { id: "s", sha256: version.expectedSha256, byteLength: bytes.byteLength },
    semanticProfile: correlationProfile, startCapabilities: compiled.startCapabilities };
  const publish = async (commandId: string, command?: Command) => {
    const asked = command === undefined ? host : { ...host, population: { ...host.population, command } };
    const told = await new BpmnDefinitionCorrelatedMessageGateway(testContext(asked))
      .publish({ bytes, resources: [], definition, message, commandId, payload: { kind: "string", value: "ref-1" } });
    return "resolution" in told ? { ...told.resolution, ...("cause" in told ? { cause: told.cause } : {}) } : told;
  };
  /** The population's answer, as it gives it for a receiver that changed after it was found. */
  const answering = (resolution: object, chain: string | null) =>
    (async () => ({ commandId: "first", ordinal: 4, atMs: 1, resolution, chain })) as unknown as Command;
  return { publish, deliver, answering, workflowId, state: async () => await host.processes.state(workflowId) };
}

const refused = (commandId: string, ingressOrdinal: number, refusal: object, target: object | null = { processInstanceId: "I" }) =>
  ({ kind: "semantic", commandId, ingressOrdinal, outcome: { kind: "refused", target, refusal } });

test("a Message after which the instance would wait for too many Timers is refused with the reason, also when it is repeated, and changes nothing", async () => {
  const timers = Array.from({ length: 65 }, (_, index) => `<bpmn:intermediateCatchEvent id="Wait${String(index)}"><bpmn:timerEventDefinition>
    <bpmn:timeDuration xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
    <bpmn:endEvent id="End${String(index)}"/>${flow(review, `Wait${String(index)}`)}${flow(`Wait${String(index)}`, `End${String(index)}`)}`);
  const { publish, state } = await waiting(withStepAfter(`<bpmn:parallelGateway id="${review}"/>${timers.join("")}`));
  const before = await state();
  const refusal = { outcome: "unsupported", code: "host.capacity.pendingTimers", reason: "tooManyTimers" };
  assert.deepEqual(await publish("first"), refused("first", 1, refusal));
  assert.deepEqual(await publish("first"), refused("first", 2, refusal), "the engine keeps its answer");
  assert.deepEqual(await publish("another"), refused("another", 3, refusal), "the instance still waits");
  assert.deepEqual(await state(), before);
});

test("a Message that leads to more steps at once than the engine publishes is refused with the reason", async () => {
  const names = [review, ...Array.from({ length: 100 }, (_, index) => `Step${String(index)}_`.padEnd(250, "a"))];
  const { publish } = await waiting(withStepAfter(`${names.map((name) => `<bpmn:manualTask id="${name}"/>`).join("")}<bpmn:endEvent id="End"/>
    ${names.map((name, index) => `<bpmn:sequenceFlow id="Next${String(index)}" sourceRef="${name}" targetRef="${names[index + 1] ?? "End"}"/>`).join("")}`));
  assert.deepEqual(await publish("first"), refused("first", 1, { outcome: "unsupported", code: "host.capacity.publicationBatch", reason: "tooManySteps" }));
});

test("a key without a value to compare is told with the instance that waits so, or as the reason once the Message leads its own instance to such a wait", async () => {
  const { publish, answering, workflowId } = await waiting(unedited);
  for (const [code, reason] of [["correlation-key-unbound", "keyMissing"], ["correlation-key-empty", "keyEmpty"], ["correlation-key-type", "keyNotText"]]) {
    for (const [chain, target] of [[workflowId, { processInstanceId: "I" }], [null, null], ["of nobody", null]] as const) {
      assert.deepEqual(await publish("first", answering({ kind: "unsupported", code }, chain)),
        { kind: "semantic", commandId: "first", ingressOrdinal: 4, outcome: { kind: "rejectedKeyUnreadable", target } });
    }
    const target = { processInstanceId: "I", elementId: "MessageCatch_CorrelatedSettlement", activation: 1 };
    assert.deepEqual(await publish("first", answering({ kind: "failed", target, outcome: "unsupported", code }, workflowId)),
      refused("first", 4, { outcome: "unsupported", code, reason }));
  }
});

test("an instance that went on, ended or changed its key before the Message reached it is told as no longer waiting", async () => {
  const { publish, deliver, answering } = await waiting(unedited);
  const codes = [(await deliver("a", "MessageCatch_InitialSettlement")).code, (await deliver("b", "MessageCatch_CorrelatedSettlement", "other")).code, "workflow-closed"];
  assert.equal(new Set(codes).size, 3);
  const target = { processInstanceId: "I", elementId: "MessageCatch_CorrelatedSettlement", activation: 1 };
  for (const code of codes) {
    assert.deepEqual(await publish("first", answering({ kind: "failed", target, outcome: "rejected", code }, "W")),
      { kind: "semantic", commandId: "first", ingressOrdinal: 4, outcome: { kind: "rejectedNoLongerWaiting", target: { processInstanceId: "I" } } }, String(code));
  }
});

test("an instance that took as much as it may while it waits for a service is told as full, and as one that still waits", async () => {
  const { publish, answering } = await waiting(unedited);
  const target = { processInstanceId: "I", elementId: "MessageCatch_CorrelatedSettlement", activation: 1 };
  for (const code of ["host.capacity.updates", "host.capacity.history"]) {
    assert.deepEqual(await publish("first", answering({ kind: "failed", target, outcome: "unsupported", code }, "W")),
      { kind: "semantic", commandId: "first", ingressOrdinal: 4, outcome: { kind: "rejectedInstanceFull", target: { processInstanceId: "I" } } }, code);
  }
});

test("a refusal before any instance names none", async () => {
  const { publish, answering } = await waiting(unedited);
  for (const kind of ["rejected", "unsupported"]) {
    assert.deepEqual(await publish("first", answering({ kind, code: "host.population.historyBudget" }, null)),
      refused("first", 4, { outcome: kind, code: "host.population.historyBudget" }, null));
  }
});

test("a full queue is told as for the moment, a refused sending as not accepted, and only a lost answer as unknown", async () => {
  const { publish } = await waiting(unedited);
  assert.deepEqual(await publish("first", () => Promise.reject(new NotTakenError("host.population.queueFull"))),
    { kind: "notTaken", commandId: "first", code: "host.population.queueFull" });
  for (const code of [enginePopulationStandsCode, engineShardLostCode]) {
    assert.deepEqual(await publish("first", () => Promise.reject(new NotTakenError(code))), { kind: "notAccepted", commandId: "first", code }, "waiting does not end it");
  }
  assert.deepEqual(await publish("first", async () => ({ refused: "malformed-command: secret" })), { kind: "notAccepted", commandId: "first", code: "malformed-command…" });
  const ended = new DiagnosedFailure(FailureDiagnosis.EnginePopulationGone, { cause: new PopulationGoneError("host.population.ended", "p") });
  assert.deepEqual(await publish("first", () => Promise.reject(ended)), { kind: "notAccepted", commandId: "first", code: "host.population.ended", cause: ended },
    "nothing took it, and nothing will until an operator acts");
  const stands = new DiagnosedFailure(FailureDiagnosis.EnginePopulationStands, { cause: new PopulationStandsError(enginePopulationStandsCode, "p") });
  assert.deepEqual(await publish("first", () => Promise.reject(stands)), { kind: "held", commandId: "first", code: enginePopulationStandsCode, cause: stands },
    "the engine took it and may still deliver it");
  const cause = new Error("connection lost");
  assert.deepEqual(await publish("first", () => Promise.reject(cause)), { kind: "indeterminate", commandId: "first", cause });
  assert.deepEqual(await publish("first"), { kind: "semantic", commandId: "first", ingressOrdinal: 1, outcome: { kind: "committed", target: { processInstanceId: "I" } } });
});
