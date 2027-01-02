/** What becomes of a Signal sent by its name, each answer met by models or by the engine's own word, and what the platform says of it. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { NotTakenError, PopulationStandsError, engineFanOutCutCodes } from "@bpmn-lean/engine-api";
import { failedReceiversByteLimit, fanOutCutCodes } from "@bpmn-lean/platform-contracts";
import type { SendSignalRequest, SignalResult } from "@bpmn-lean/platform-contracts";
import { BpmnEngineGateway, BpmnProcessOperationsGateway, BpmnProcessWorkGateway, BpmnSignalGateway, DefinitionStartStatus } from "@bpmn-lean/platform-engine-gateway";

import { limits, register, scenarioBytes, sha256, testHost } from "./support.ts";

type Profile = Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
const profileOf = async (id: string) => JSON.parse(await readFile(new URL(`../../../../profiles/${id}/profile.json`, import.meta.url), "utf8")) as Profile;
const [cib, standard] = [await profileOf("cibseven-2.2.0"), await profileOf("bpmn-2.0.2")];
const amount = { name: "amount", value: { kind: "integer", value: 7 } } as const;
const own = (processInstanceId: string) => ({ processInstanceId, hostingProcessInstanceId: processInstanceId });

const caller = new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
  <process id="Caller" isExecutable="true"><startEvent id="Start"/><callActivity id="Call" calledElement="Process_ShiftCatchAudit"/><endEvent id="End"/>
  <sequenceFlow id="a" sourceRef="Start" targetRef="Call"/><sequenceFlow id="b" sourceRef="Call" targetRef="End"/></process></definitions>`);

const models = {
  waits: [await scenarioBytes("open-rows/signal-broadcast-population/shift-awaiting.bpmn"), "Process_ShiftTill", cib],
  fails: [await scenarioBytes("open-rows/signal-broadcast-population/failing-shift-catch.bpmn"), "Process_ShiftCatchAudit", cib],
  starts: [await scenarioBytes("open-rows/signal-start-compositions/shift-signals.bpmn"), "Process_ShiftSignals", cib],
  standardStarts: [await scenarioBytes("open-rows/signal-start-compositions/duplicate-signal-starts.bpmn"), "Process_DuplicateShift", standard],
  calls: [caller, "Caller", cib],
} as const;

async function engineWith(...deployed: readonly (keyof typeof models)[]) {
  const host = testHost();
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations: (id) => [cib, standard].find((profile) => profile.id === id)?.bpmn.relationships ?? null });
  const version = async (model: keyof typeof models) => {
    const [bytes, expectedProcessId, profile] = models[model];
    return { bytes, resources: [], sourceId: model, expectedSha256: await sha256(bytes), semanticProfile: profile.id, expectedProcessId, version: 1 };
  };
  for (const model of deployed) await register(engine, await version(model));
  const start = async (model: keyof typeof models, processInstanceId: string) => {
    const started = await engine.startDefinitionVersion({ ...await version(model), processInstanceId, initialVariables: [] });
    assert.equal(started.status, DefinitionStartStatus.Started, JSON.stringify(started));
  };
  const end = async (hostingProcessInstanceId: string) => {
    const locator = new BpmnProcessWorkGateway(host).canonicalLocator(hostingProcessInstanceId);
    const ended = await new BpmnProcessOperationsGateway(host).cancelInstance({ locator, hostingProcessInstanceId, commandId: "end" }, Date.now() + 60_000);
    assert.ok(ended.kind === "semantic" && ended.outcome === "committed", JSON.stringify(ended).slice(0, 300));
  };
  const failures: unknown[] = [];
  const sending = (asked: typeof host) => async (commandId: string, request: Partial<SendSignalRequest> = {}) => {
    const sent = await new BpmnSignalGateway(asked).send(commandId, { name: "shift-closed", ...request }, (error) => { failures.push(error); });
    return sent.kind === "answered" ? sent.result : sent.kind;
  };
  const settling = (asked: typeof host) => async (commandId: string, request: Partial<SendSignalRequest> = {}) => {
    const gateway = new BpmnSignalGateway(asked);
    const told = await gateway.settled(commandId, gateway.contentSha256(commandId, { name: "shift-closed", ...request }));
    return told?.kind === "answered" ? told.result : told?.kind ?? null;
  };
  return { host, start, end, send: sending(host), sending, settled: settling(host), settling, failures };
}

const broadcast = (over: Partial<Extract<SignalResult, { kind: "broadcast" }>> = {}) =>
  ({ kind: "broadcast", delivered: 0, started: 0, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0, ...over });

const broadcastOf = (result: SignalResult | string) =>
  typeof result === "object" && result.kind === "broadcast" ? result : assert.fail(JSON.stringify(result).slice(0, 300));

test("a Signal reaches all who wait and every process that begins with it, and its repeat reaches nobody again", async () => {
  const { send, start, settled } = await engineWith("waits", "starts");
  for (const id of ["a", "b"]) await start("waits", id);
  assert.equal(await settled("s"), null);
  const reached = broadcast({ delivered: 2, started: 1 });
  assert.deepEqual(await send("s", { variables: [amount] }), reached);
  await start("waits", "later");
  assert.deepEqual(await send("s", { variables: [amount] }), reached, "whoever waits since is not reached by the repeat");
  assert.deepEqual([await send("s"), await settled("s")], ["conflict", "conflict"]);
  assert.deepEqual(await settled("s", { variables: [amount] }), reached);
  assert.deepEqual(await send("another"), broadcast({ delivered: 1, started: 1 }));
  assert.deepEqual(await send("nobody", { name: "price list changed" }), broadcast());
});

test("a name reaches the model made for CIB Seven and never the one under the BPMN profile beside it, and the answer names neither", async () => {
  const { send } = await engineWith("starts", "standardStarts");
  assert.deepEqual(await send("s", { name: "shift-opened", variables: [amount] }), broadcast({ started: 1 }), "its two starts of that name stay asleep, and its refusal of values with them");
  const { send: toStandardAlone } = await engineWith("standardStarts");
  assert.deepEqual(await toStandardAlone("s", { name: "shift-opened" }), broadcast());
});

test("one that fails is named and holds up no other, a called one with the instance that has a page", async () => {
  const { send, start } = await engineWith("fails", "waits", "calls");
  await start("fails", "a");
  await start("calls", "caller");
  await start("waits", "b");
  const result = await send("s");
  assert.ok(typeof result === "object" && result.kind === "broadcast", JSON.stringify(result));
  assert.deepEqual([result.delivered, result.failed, result.cutShort], [1, 2, false]);
  assert.deepEqual(result.failedReceivers.map(({ instance }) => instance?.hostingProcessInstanceId).sort(), ["a", "caller"]);
  const called = result.failedReceivers.find(({ instance }) => instance?.hostingProcessInstanceId === "caller");
  assert.notEqual(called?.instance?.processInstanceId, "caller");
  assert.ok(result.failedReceivers.every(({ refusal }) => refusal.code !== null));
  assert.deepEqual(await send("again"), broadcast({ failed: 2, failedReceivers: result.failedReceivers }), "they wait on");
});

test("an answer that settles nothing or reached nobody says what would help", async () => {
  const { host, sending, failures } = await engineWith("waits");
  const answering = (population: object) => sending({ ...host, population: { ...host.population, ...population } });
  const resolved = (resolution: object, more: object = {}) => answering({ command: async () => ({ commandId: "s", ordinal: 1, atMs: 1, chain: null, resolution, ...more }) })("s");
  const rejected = (code: string) => resolved({ kind: "rejected", code });
  assert.deepEqual(await rejected("host.population.fanOutCapacity"), { kind: "tooManyReceivers" });
  assert.deepEqual(await rejected("host.population.receiverUnanswered"), { kind: "instanceSilent" });
  for (const code of ["host.population.historyBudget", "host.population.deploymentLost"]) assert.deepEqual(await rejected(code), { kind: "engineUnable", code });
  assert.deepEqual(await rejected("broadcast-variables-not-admitted"), { kind: "refused", refusal: { outcome: "rejected", code: "broadcast-variables-not-admitted" } });

  const start = (number: number, code: string) => ({ kind: "failed", target: { kind: "start", deploymentId: 1, startEvent: `Start_${String(number).padStart(4, "0")}` }, outcome: "unsupported", code });
  assert.deepEqual([...fanOutCutCodes].sort(), [...engineFanOutCutCodes].sort(), "the page knows each of the engine's");
  for (const code of fanOutCutCodes) {
    const entries = [{ kind: "skipped", target: { processInstanceId: "gone", elementId: "Catch", activation: 1 } }, start(0, code)];
    const result = await resolved({ kind: "fanOut", entries }, { lostDeployments: { count: 2, first: 1 } });
    assert.deepEqual(result, broadcast({ noLongerWaiting: 1, failed: 1, cutShort: true, startsNotAsked: 2, failedReceivers: [{ instance: null, startEventId: "Start_0000", refusal: { outcome: "unsupported", code } }] }));
  }
  const many = await resolved({ kind: "fanOut", entries: Array.from({ length: 1_000 }, (_, number) => start(number, "x")) });
  assert.ok(typeof many === "object" && many.kind === "broadcast");
  assert.deepEqual([many.failed, many.failedReceivers.length, many.cutShort], [1_000, 1_000, false]);

  const throwing = (error: Error) => answering({ command: async () => { throw error; } })("s");
  assert.deepEqual(await throwing(new NotTakenError("host.capacity.queue")), { kind: "notTaken", code: "host.capacity.queue" });
  assert.equal(failures.length, 0);
  assert.deepEqual(await throwing(new PopulationStandsError("host.population.receiverUnanswered", "P")), { kind: "operatorNeeded", code: "host.population.receiverUnanswered" });
  assert.deepEqual(await throwing(new Error("the connection broke")), { kind: "undecided" });
  assert.equal(failures.length, 2);
  const tooLarge = (told: object) => answering({ command: async () => ({ refused: "host.capacity.stimulus" }), result: async () => told })("s");
  const refused = await tooLarge({ kind: "unknown" });
  assert.ok(typeof refused === "object" && refused.kind === "refused" && refused.refusal.code === "host.capacity.stimulus", JSON.stringify(refused));
  assert.deepEqual(await tooLarge({ kind: "pending" }), { kind: "undecided" });
});

test("everybody is named whom the engine's own answer can name, however long the identities are", async () => {
  const { host, start, send } = await engineWith("fails");
  // The engine ends a Signal once its whole answer would take more than this (`chainCapacity.queryBytes`), so no other limit may come before it.
  const engineAnswerBytes = 192 * 1_024;
  const numbered = (number: number, length: number) => String(number).padStart(4, "0").padStart(length, "x");
  const called = (number: number, length: number) => { const caller = numbered(number, length - 16); return `call:${String(caller.length)}:${caller}:1:C:1`; };
  const receivers = {
    uuid: (number: number) => ({ kind: "occurrence", occurrence: { activation: 1, elementId: "C", processInstanceId: numbered(number, 36) } }),
    long: (number: number) => ({ kind: "occurrence", occurrence: { activation: 1, elementId: "C", processInstanceId: numbered(number, 200) } }),
    longest: (number: number) => ({ kind: "occurrence", occurrence: { activation: 1, elementId: "C", processInstanceId: numbered(number, 1_024) } }),
    escaped: (number: number) => ({ kind: "occurrence", occurrence: { activation: 1, elementId: "C", processInstanceId: `${"\u0001".repeat(1_020)}${numbered(number, 4)}` } }),
    called: (number: number) => ({ kind: "occurrence", occurrence: { activation: 1, elementId: "C", processInstanceId: called(number, 1_024) } }),
    starts: (number: number) => ({ kind: "start", deploymentId: 1, startEvent: numbered(number, 200) }),
  };
  for (const [what, receiver] of Object.entries(receivers)) {
    const entries: object[] = [];
    for (let bytes = 0; ; ) {
      const entry = { code: "x", kind: "failed", outcome: "unsupported", target: receiver(entries.length) };
      bytes += Buffer.byteLength(JSON.stringify(entry)) + 1;
      if (bytes > engineAnswerBytes) break;
      entries.push(entry);
    }
    const sent = await new BpmnSignalGateway({
      ...host,
      population: { ...host.population, command: async () => ({ commandId: "s", ordinal: 1, atMs: 1, chain: null, resolution: { kind: "fanOut", entries } }) as never },
      processes: { ...host.processes, describe: async () => null },
    }).send("s", { name: "shift-closed" }, (error) => { throw error; });
    assert.ok(sent.kind === "answered" && sent.result.kind === "broadcast", what);
    assert.deepEqual([sent.result.failed, sent.result.failedReceivers.length], [entries.length, entries.length], what);
    assert.ok(Buffer.byteLength(JSON.stringify(sent.result.failedReceivers)) <= failedReceiversByteLimit, what);
  }

  for (let number = 0; number < 160; number += 1) await start("fails", numbered(number, 1_024));
  const result = broadcastOf(await send("s"));
  assert.equal(result.cutShort, true, "its own answer is full, and it says so");
  assert.ok(result.failed > 150 && result.failedReceivers.length === result.failed, `${String(result.failedReceivers.length)} of ${String(result.failed)}`);
});

test("a Signal that failures ended gets no further when it is sent again, and reaches all once enough of them are ended", async () => {
  const { start, send, end } = await engineWith("fails", "waits");
  const failing = Array.from({ length: 160 }, (_, number) => String(number).padStart(1_024, "0"));
  for (const id of failing) await start("fails", id);
  for (const id of ["healthy 1", "healthy 2"]) await start("waits", id);
  const first = broadcastOf(await send("first"));
  assert.deepEqual([first.delivered, first.cutShort], [0, true], "the engine goes by the identifiers, and the healthy ones come last");
  for (const id of ["second", "third"]) assert.deepEqual(await send(id), first);
  for (const id of failing.slice(0, 20)) await end(id);
  const reached = broadcastOf(await send("fourth"));
  assert.deepEqual([reached.delivered, reached.failed, reached.cutShort], [2, 140, false]);
});

test("all who did not take a Signal are named, as far as an answer has room, and the callers of called ones are asked for with a limit", async (t) => {
  const { host } = await engineWith("waits");
  const waiting = (processInstanceId: string) => ({ kind: "failed", target: { kind: "occurrence", occurrence: { processInstanceId, elementId: "Catch", activation: 1 } }, outcome: "rolledBack", code: "x" });
  const describe = { atOnce: 0, most: 0, asked: [] as string[], answers: async (_id: string): Promise<unknown> => null };
  const sending = async (ids: readonly string[]) => {
    const sent = await new BpmnSignalGateway({
      ...host,
      population: { ...host.population, command: async () => ({ commandId: "s", ordinal: 1, atMs: 1, chain: null, resolution: { kind: "fanOut", entries: ids.map(waiting) } }) as never },
      processes: { ...host.processes, describe: async (id: string) => {
        describe.asked.push(id);
        describe.most = Math.max(describe.most, describe.atOnce += 1);
        try { return await describe.answers(id) as never; } finally { describe.atOnce -= 1; }
      } },
    }).send("s", { name: "shift-closed" }, (error) => { throw error; });
    return sent.kind === "answered" && sent.result.kind === "broadcast" ? sent.result : assert.fail(JSON.stringify(sent));
  };
  const numbered = (length: number) => Array.from({ length }, (_, number) => String(number).padStart(4, "0"));
  const all = await sending(numbered(1_000));
  assert.deepEqual(all.failedReceivers.map(({ instance }) => instance), numbered(1_000).map(own));
  assert.deepEqual(describe.asked, [], "one that somebody started has its own page");

  // More than the engine ever answers.
  const long = await sending(numbered(1_000).map((number) => number.padStart(200, "x")));
  const size = Buffer.byteLength(JSON.stringify(long.failedReceivers));
  assert.equal(long.failed, 1_000);
  assert.ok(size <= failedReceiversByteLimit && size > failedReceiversByteLimit - 1_024 && long.failedReceivers.length < 1_000, `${String(long.failedReceivers.length)} in ${String(size)} bytes`);
  assert.equal((await sending(numbered(30).map((number) => number.padStart(20_000, "x")))).failedReceivers.length, 20, "the list needs so many");

  const calledBy = (caller: string, activation: number) => `call:${String(caller.length)}:${caller}:4:Call:${String(activation)}`;
  const called = numbered(1_000).map((number, index) => calledBy(`order-${String(Math.floor(index / 2))}`, index + 1));
  const silent = await sending(called);
  assert.ok(silent.failedReceivers.every(({ instance }) => instance?.hostingProcessInstanceId === null), "nobody says who called them");
  assert.deepEqual([describe.asked.length, describe.most], [1_500, 10], "each of them, and each of their 500 callers once");

  describe.asked.length = 0;
  describe.answers = async () => await new Promise(() => undefined);
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.now() });
  const hanging = sending(called);
  let passedMs = 0;
  let isOver = false;
  void hanging.finally(() => { isOver = true; });
  for (; !isOver && passedMs < 60_000; passedMs += 500) {
    await new Promise(setImmediate);
    t.mock.timers.tick(500);
    await new Promise(setImmediate);
  }
  assert.equal((await hanging).failedReceivers.length, 1_000, "they are named all the same");
  assert.ok(passedMs <= 8_000 && describe.asked.length <= 40, `${String(describe.asked.length)} questions in ${String(passedMs)} ms`);
});

test("a Signal under way is not settled, however long it takes", async () => {
  const { host, settling } = await engineWith("waits");
  assert.equal(await settling({ ...host, population: { ...host.population, result: async () => ({ kind: "pending" }) as never } })("s"), null);
});
