/** What becomes of a Message sent by its name, each answer met by a model or by the engine's own word, and what the platform says of it. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { NotTakenError, PopulationGoneError, PopulationStandsError, engineHostRefusalCodes, engineProcessLocatorForCanonicalProcess, enginePopulationStandsCode } from "@bpmn-lean/engine-api";
import type { SendMessageRequest } from "@bpmn-lean/platform-contracts";
import { BpmnEngineGateway, BpmnMessageGateway, DefinitionStartStatus, messageCommandId } from "@bpmn-lean/platform-engine-gateway";

import { limits, register, scenarioBytes, sha256, testHost } from "./support.ts";

const profile = JSON.parse(await readFile(new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
const text = (value: string) => ({ kind: "string", value }) as const;
const name = "order-confirmed";
const own = (processInstanceId: string) => ({ processInstanceId, hostingProcessInstanceId: processInstanceId });

const caller = new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
  <process id="Caller" isExecutable="true"><startEvent id="Start"/><callActivity id="Call" calledElement="Process_OrderConfirmation"/><endEvent id="End"/>
  <sequenceFlow id="a" sourceRef="Start" targetRef="Call"/><sequenceFlow id="b" sourceRef="Call" targetRef="End"/></process></definitions>`);

const models = {
  waits: [await scenarioBytes("open-rows/message-correlation-criteria/order-confirmation.bpmn"), "Process_OrderConfirmation"],
  starts: [await scenarioBytes("open-rows/message-start-population/confirmation-intake.bpmn"), "Process_ConfirmationIntake"],
  fails: [await scenarioBytes("open-rows/message-start-population/failing-confirmation-catch.bpmn"), "Process_ConfirmationAudit"],
  calls: [caller, "Caller"],
} as const;

/** An engine with `deployed`, and how one starts an instance and sends a Message there. */
async function engineWith(...deployed: readonly (keyof typeof models)[]) {
  const host = testHost();
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations: () => profile.bpmn.relationships });
  const version = async (model: keyof typeof models) => {
    const [bytes, expectedProcessId] = models[model];
    return { bytes, resources: [], sourceId: model, expectedSha256: await sha256(bytes), semanticProfile: profile.id, expectedProcessId, version: 1 };
  };
  for (const model of deployed) await register(engine, await version(model));
  const start = async (model: keyof typeof models, processInstanceId: string, businessKey: string | null = null, orderId = "") => {
    const started = await engine.startDefinitionVersion({ ...await version(model), processInstanceId, ...businessKey === null ? {} : { businessKey },
      initialVariables: orderId === "" ? [] : [{ name: "orderId", value: text(orderId) }] });
    assert.equal(started.status, DefinitionStartStatus.Started, JSON.stringify(started));
  };
  const failures: unknown[] = [];
  const sending = (asked: typeof host, lookEveryMs?: number) => async (commandId: string, request: Partial<SendMessageRequest> = {}) => {
    const sent = await new BpmnMessageGateway(asked, lookEveryMs).send(commandId, { name, receivers: "waiting", ...request }, (error) => { failures.push(error); });
    return sent.kind === "answered" ? sent.result : sent.kind;
  };
  const settling = (asked: typeof host) => async (commandId: string, request: Partial<SendMessageRequest> = {}) => {
    const gateway = new BpmnMessageGateway(asked);
    const told = await gateway.settled(commandId, gateway.contentSha256(commandId, { name, receivers: "waiting", ...request }));
    return told?.kind === "answered" ? told.result : told?.kind ?? null;
  };
  return { host, start, send: sending(host), sending, settled: settling(host), settling, failures };
}

type Host = ReturnType<typeof testHost>;
const answering = (host: Host, population: Partial<Host["population"]>): Host => ({ ...host, population: { ...host.population, ...population } });

test("a Message reaches the one instance that everything given agrees with, and its repeat reaches nobody again", async () => {
  const { send, start, settled } = await engineWith("waits");
  await start("waits", "a", "ORDER-1", "A");
  await start("waits", "b", "ORDER-2", "B");
  assert.deepEqual(await send("several"), { kind: "severalReceivers" });
  assert.deepEqual(await send("nobody", { businessKey: "ORDER-3" }), { kind: "noReceiver" });
  assert.deepEqual(await send("other", { match: [{ name: "orderId", value: text("C") }] }), { kind: "noReceiver" });
  assert.equal(await settled("m"), null);
  const delivered = { kind: "delivered", instance: own("b") };
  assert.deepEqual(await send("m", { businessKey: "ORDER-2", variables: [{ name: "paid", value: { kind: "boolean", value: true } }] }), delivered);
  assert.deepEqual(await send("m", { businessKey: "ORDER-2", variables: [{ name: "paid", value: { kind: "boolean", value: true } }] }), delivered);
  assert.equal(await send("m", { businessKey: "ORDER-1" }), "conflict");
  assert.equal(await settled("m"), "conflict", "the answer is another Message's");
  assert.deepEqual(await settled("m", { businessKey: "ORDER-2", variables: [{ name: "paid", value: { kind: "boolean", value: true } }] }), delivered);
  assert.deepEqual(await send("by-name", { processInstanceId: "b" }), { kind: "noReceiver" }, "b went on");
  assert.deepEqual(await send("by-variable", { match: [{ name: "orderId", value: text("A") }] }), { kind: "delivered", instance: own("a") });
});

test("a Message starts a process where its sender allows that and nobody waits, or asks for nothing else", async () => {
  const { send, start } = await engineWith("waits", "starts");
  await start("waits", "a", "ORDER-1");
  assert.deepEqual(await send("waiting", { businessKey: "ORDER-9" }), { kind: "noReceiver" });
  assert.deepEqual(await send("first", { receivers: "waitingOrStart", businessKey: "ORDER-1" }), { kind: "delivered", instance: own("a") });
  for (const receivers of ["waitingOrStart", "start"] as const) {
    const result = await send(receivers, { receivers, businessKey: "ORDER-1" });
    assert.ok(typeof result === "object" && result.kind === "started" && result.instance.processInstanceId === result.instance.hostingProcessInstanceId);
  }
});

test("an instance that another one called is told with the one that has a page of its own", async () => {
  const { host, send, start, sending } = await engineWith("waits", "calls");
  await start("calls", "caller", "ORDER-1");
  const result = await send("m");
  assert.ok(typeof result === "object" && result.kind === "delivered" && result.instance.hostingProcessInstanceId === "caller" && result.instance.processInstanceId !== "caller");
  const silent = { ...host, processes: { ...host.processes, describe: async () => { throw new Error("nobody tells"); } } };
  assert.deepEqual(await sending(silent)("m"), { kind: "delivered", instance: { ...result.instance, hostingProcessInstanceId: null } });
});

test("a step that the Message would lead to and that fails refuses it, and the instance waits on", async () => {
  const { send, start } = await engineWith("fails");
  await start("fails", "a");
  const result = await send("m");
  assert.ok(typeof result === "object" && result.kind === "refused" && result.instance?.processInstanceId === "a", JSON.stringify(result));
  assert.deepEqual(await send("again", { variables: [{ name: "auditLevel", value: { kind: "integer", value: 2 } }] }), { kind: "delivered", instance: own("a") });
});

test("an answer that settles nothing says whether time, whoever runs the engine or nobody helps", async () => {
  const { host, sending, failures } = await engineWith("waits");
  const throwing = (error: Error) => sending(answering(host, { command: async () => { throw error; } }))("m");
  const answeringWith = (resolution: object, chain: string | null = null) =>
    sending(answering(host, { command: async () => ({ commandId: "m", ordinal: 1, atMs: 1, resolution, chain }) as never }))("m");
  assert.deepEqual(await throwing(new NotTakenError("host.capacity.queue")), { kind: "notTaken", code: "host.capacity.queue" });
  assert.deepEqual(await throwing(new NotTakenError(enginePopulationStandsCode)), { kind: "operatorNeeded", code: enginePopulationStandsCode });
  assert.equal(failures.length, 0);
  assert.deepEqual(await throwing(new PopulationGoneError("host.population.absent", "P")), { kind: "operatorNeeded", code: "host.population.absent" });
  assert.deepEqual(await throwing(new PopulationStandsError("host.population.receiverUnanswered", "P")), { kind: "operatorNeeded", code: "host.population.receiverUnanswered" });
  assert.deepEqual(await throwing(new Error("the connection broke")), { kind: "undecided" });
  assert.equal(failures.length, 3, "each is told to whoever runs the platform");
  assert.deepEqual(await sending({ ...host, served: { ...host.served, messages: false } })("m"), { kind: "operatorNeeded", code: engineHostRefusalCodes.messages });

  const target = { processInstanceId: "a", elementId: "AwaitConfirmation", activation: 1 };
  const chain = decodeURIComponent(engineProcessLocatorForCanonicalProcess(host.population.population, "a").slice("bpmn-process:".length));
  const failed = (code: string) => answeringWith({ kind: "failed", target, outcome: "rejected", code }, chain);
  assert.deepEqual(await failed("unknown-message-subscription"), { kind: "noLongerWaiting", instance: own("a") });
  assert.deepEqual(await failed("host.capacity.updates"), { kind: "instanceFull", instance: own("a") });
  assert.deepEqual(await answeringWith({ kind: "rejected", code: "host.population.receiverUnanswered" }), { kind: "instanceSilent", instance: null });
  const start = { kind: "start", deploymentId: 1, startEventId: "Start" };
  for (const code of ["host.population.historyBudget", "host.population.deploymentLost"]) {
    assert.deepEqual(await answeringWith({ kind: "rejected", code }), { kind: "engineUnable", code }, "no other content helps");
    const entry = { kind: "failed", target: { ...start, startEvent: "Start" }, outcome: "unsupported", code };
    assert.deepEqual(await answeringWith({ kind: "fanOut", entries: [entry] }), { kind: "engineUnable", code });
  }
  assert.deepEqual(await answeringWith({ kind: "unsupported", code: "message-variables-local" }),
    { kind: "refused", instance: null, refusal: { outcome: "unsupported", code: "message-variables-local" } });
});

test("a content that the engine never takes is refused for good, unless it took it before", async () => {
  const { host, sending } = await engineWith("waits");
  const refusing = (told: object) => sending(answering(host, { command: async () => ({ refused: "host.capacity.stimulus" }), result: async () => told as never }))("m");
  const result = await refusing({ kind: "unknown" });
  assert.ok(typeof result === "object" && result.kind === "refused" && result.instance === null && result.refusal.code === "host.capacity.stimulus", JSON.stringify(result));
  assert.deepEqual(await refusing({ kind: "pending" }), { kind: "undecided" });
  assert.equal(await refusing({ kind: "otherContent" }), "conflict");
  assert.deepEqual(await refusing({ kind: "settled", answer: { commandId: "m", ordinal: 1, atMs: 1, chain: null, resolution: { kind: "noMatch" } } }), { kind: "noReceiver" });
});

test("a Message that did its own part is answered though a Signal it caused is still under way, and one that did not is waited for", { timeout: 20_000 }, async () => {
  const { host, sending, settled, settling } = await engineWith("waits");
  const target = { processInstanceId: "a", elementId: "AwaitConfirmation", activation: 1 };
  const chain = decodeURIComponent(engineProcessLocatorForCanonicalProcess(host.population.population, "a").slice("bpmn-process:".length));
  const delivered = { resolution: { kind: "committed", target }, chain };
  let looks = 0;
  const pendingUntil = (own: number): Partial<Host["population"]> => ({
    command: async () => await new Promise<never>(() => undefined),
    result: async (commandId, digest) => {
      assert.equal(commandId, messageCommandId("m"));
      assert.match(digest ?? "", /^[0-9a-f]{64}$/u, "the part of another Message is not taken for its own");
      looks += 1;
      return { kind: "pending", ...looks >= own ? { reached: delivered } : {} } as never;
    },
  });
  const expected = { kind: "delivered", instance: own("a"), signalsUnderWay: true };
  const other = await engineWith("starts");
  const started = await other.send("m", { receivers: "start" });
  const began = await other.host.population.result(messageCommandId("m"));
  assert.ok(typeof started === "object" && started.kind === "started" && began.kind === "settled");
  const starting = await settling(answering(host, { result: async () => ({ kind: "pending", reached: began.answer }) as never }))("m");
  assert.deepEqual(starting, { ...started, signalsUnderWay: true });
  assert.deepEqual(await sending(answering(host, pendingUntil(3)), 1)("m"), expected);
  assert.equal(looks, 4, "the second look that finds it answers");
  assert.deepEqual(await settling(answering(host, pendingUntil(0)))("m"), expected);
  looks = -1_000;
  const open = sending(answering(host, pendingUntil(0)), 1)("m");
  assert.equal(await Promise.race([open, new Promise((resolve) => { setTimeout(() => { resolve("open"); }, 100); })]), "open");
  assert.equal(looks, -994, "it is looked for as long as a request waits");
  assert.equal(await settled("m"), null);
});
