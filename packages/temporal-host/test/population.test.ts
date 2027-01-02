/**
 * The population ingress's host rules: its capacities and their codes, deployment registration by request, the Timer
 * start occurrence ledger, the translation of a fan-out stop at the host's budget, and the flat wire form of a fan-out
 * machine. Which receivers a command reaches, in which order and with which verdicts, is the kernel's; the differential
 * refinement test (`population-host-refinement.test.ts`) checks it against the kernel's population runner.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import {
  FailureTag, FanOutEntryTag, ReceiverTag, SignalAddressTag, cascadeBound, compareStrings, fanOutBegin, keptDouble, PendingTag, timerInstanceId, type FanOutEntry,
  type FanOutMachine, type Program, type State, type Value,
} from "@bpmn-lean/kernel";

import type { Action, Answer } from "../src/population.ts";
import type { PopulationChain } from "../src/population-memory.ts";
import type { CommandView, JsonValue, PopulationPort, Wire } from "../src/port.ts";
import { cibProgram } from "./fixtures/capacity-journey.ts";
import { advancedPastRecords, answeredAndRecorded } from "./fixtures/records.ts";
import { firstDisagreement } from "./large-values.ts";

const population = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const registrations = await import(new URL("../dist/population-registration.js", import.meta.url).href) as
  typeof import("../src/population-registration.ts");
const carry = await import(new URL("../dist/population-carry.js", import.meta.url).href) as typeof import("../src/population-carry.ts");
const { emptyKeyShard: keys0, keyShardRead, keyShardWrite, noRecords } =
  await import(new URL("../dist/population-keys.js", import.meta.url).href) as typeof import("../src/population-keys.ts");
const binding = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");
const { MemoryPopulation } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");
const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as typeof import("../src/kernel-port.ts");
const { emptyIngress, enqueueEmit, populationCapacity } = population;
const { packReceivers } = await import(new URL("../dist/population-scan.js", import.meta.url).href) as typeof import("../src/population-scan.ts");
const { populationResult, takeAnswer } = await import(new URL("../dist/population-record.js", import.meta.url).href) as
  typeof import("../src/population-record.ts");
const capacity = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const { chainCapacity } = capacity;
const { heldChains } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");

/** The ingress argument beside its state, as a population named `P` with external scheduling carries it. */
const frame = { population: "P", config: { scheduling: "external", historyEventBudget: null }, rolloverEvents: null,
  continuationBytes: chainCapacity.continuationBytes, queryBytes: chainCapacity.queryBytes } as
  import("../src/population-carry.ts").IngressFrame;
type IngressState = import("../src/population.ts").IngressState<Wire>;
const advance = (kernel: PopulationPort<never, never, Wire>, state: IngressState, atMs: number) => advancedPastRecords(population, kernel, frame, state, atMs);
const answerWith = (kernel: PopulationPort<never, never, Wire>, state: IngressState, given: import("../src/population.ts").Answer) =>
  answeredAndRecorded(population, kernel, frame, state, given, populationCapacity.receivers);
const registerDeployment = (kernel: PopulationPort<never, never, Wire>, state: IngressState, ...rest: [string, string,
  import("../src/population-registration.ts").DeploymentCandidate, number]) => registrations.registerDeployment(kernel, frame, state, noRecords, ...rest);
/** A command accepted for the queue, as `[state, ticket]`, or `[state, null]` when the ingress refused it. */
function enqueueCommand(state: IngressState, commandId: string, kind: string, command: JsonValue, digest: string): readonly [IngressState, number | null] {
  const enqueued = population.enqueueCommand(frame, state, commandId, kind, command, digest, []);
  return "refused" in enqueued ? [state, null] : [enqueued.state, enqueued.ticket];
}

/** A memory population's answer to a command it accepted. */
function answerOf(answered: { readonly answer: JsonValue } | { readonly refused: string }): JsonValue {
  if ("refused" in answered) throw new Error(`the ingress refused the command: ${answered.refused}`);
  return answered.answer;
}

/**
 * A port that answers only the questions `answers` names, so a rule that asks anything else fails loudly; the empty
 * compact registry is a constant, not a question.
 */
function port(answers: Partial<PopulationPort<never, never, Wire>>): PopulationPort<never, never, Wire> {
  return new Proxy({ emptyRegistry: null, ...answers }, {
    get: (target, name: string) => {
      const answer = (target as Record<string, unknown>)[name];
      if (answer === undefined) throw new TypeError(`unexpected kernel question ${name}`);
      return answer;
    },
  }) as PopulationPort<never, never, Wire>;
}

const rendered = { renderResolution: (parts: unknown) => parts as JsonValue };
const occurrence = (index: number) => ({ processInstanceId: `I${String(index)}`, elementId: "Catch", activation: 1 });

function depth(json: unknown): number {
  if (json === null || typeof json !== "object") return 0;
  return 1 + Math.max(0, ...Object.values(json).map(depth));
}

test("a fan-out stopped at the host's budget answers the host's capacity, and at the kernel's bound the kernel's code", () => {
  const stop: FanOutEntry = {
    tag: FanOutEntryTag.Failed,
    target: { tag: ReceiverTag.Start, deploymentId: 1, startEvent: "S" },
    failure: { tag: FailureTag.Unsupported, code: "population-cascade-bound" },
  };
  const delivered: FanOutEntry = { tag: FanOutEntryTag.Delivered, target: { processInstanceId: "I", element: "C", activation: 1 } };
  const code = (entries: readonly FanOutEntry[]) => {
    const last = entries.at(-1);
    return last?.tag === FanOutEntryTag.Failed ? last.failure.code : null;
  };
  const host = population.fanOutCapacityCode;
  assert.equal(code(binding.hostCapacityEntries([delivered, stop], true, populationCapacity.receivers, host)), host);
  assert.equal(code(binding.hostCapacityEntries([delivered, stop], true, cascadeBound, host)), "population-cascade-bound");
  assert.deepEqual(binding.hostCapacityEntries([delivered], false, populationCapacity.receivers, host), [delivered]);
});

test("a fan-out machine of 10,000 pending items crosses the wire flat and comes back equal", () => {
  const intents = Array.from({ length: 10_000 }, (_, index) => ({
    tag: PendingTag.Intent,
    emitter: "I",
    intent: { address: { tag: SignalAddressTag.Named, name: "S" }, variables: [], businessKey: null,
      origin: { processInstanceId: "I", element: "Throw", activation: index + 1 }, issuer: null },
  } as const));
  const machine = fanOutBegin("c", intents, populationCapacity.receivers);
  const wire = binding.machineToWire(machine);
  assert.ok(depth(wire) <= 8, `wire depth ${String(depth(wire))}`);
  // The decoded machine is a 10,000-deep stack, which a structural comparison would recurse through; its wire form is flat.
  const decoded = binding.machineFromWire(JSON.parse(JSON.stringify(wire)) as Wire);
  assert.equal(firstDisagreement(binding.machineToWire(decoded), wire), null);
  assert.equal(decoded.budget, machine.budget);
});

const negativeZero = 0x8000000000000000n;
const outside = { kind: "double", bits: String(negativeZero) };

test("a command is refused for a number no value can hold wherever it carries one", () => {
  const values = [{ name: "x", value: { kind: "list", value: [outside] } }];
  const publish = { commandId: "c", address: { name: "M" }, criteria: [], variables: [], mode: "any" };
  const cases: readonly (readonly [string, JsonValue])[] = [
    ["publish", { ...publish, variables: values }], ["publish", { ...publish, payload: outside }],
    ["publish", { ...publish, localVariables: values }], ["publish", { ...publish, triggeredScopeVariables: values }],
    ["publish", { ...publish, criteria: [{ target: { kind: "processVariable", name: "x" }, expected: outside }] }],
    ["broadcast", { commandId: "c", address: { name: "S" }, variables: values }], ["evaluateConditions", { commandId: "c", variables: values }],
  ];
  for (const [kind, command] of cases) {
    assert.throws(() => binding.populationPort.decodeCommand(kind, command), /codec\.valueOutsideDomain/u, JSON.stringify(command));
  }
});

test("the readings an ingress carries refuse a name's criterion only where names address, and a channel's under any", () => {
  const code = "profile-message-correlation-api-criteria";
  const refusals = (readings: readonly string[], address: JsonValue) => ["processInstance", "businessKey", "localVariable"].map((kind) => {
    const target = kind === "localVariable" ? { kind, name: "x" } : { kind };
    const sent = { commandId: "c", address, criteria: [{ target, expected: { kind: "string", value: "I" } }], variables: [], mode: "any" };
    const registry = { counts: [], current: [], readings } as unknown as Wire;
    const refusal = binding.populationPort.publicationRefusal(registry, binding.populationPort.decodeCommand("publish", sent).command);
    return refusal === null ? null : (refusal as { readonly code: string }).code;
  });
  const channel = { channel: { kind: "directMessage", messageId: "M" } };
  const none = [null, null, null], all = [code, code, code];
  assert.deepEqual(refusals(["apiCriteria", "modeledKey"], { name: "M" }), none);
  assert.deepEqual(refusals(["modeledKey"], { name: "M" }), none);
  assert.deepEqual(refusals(["apiCriteria", "modeledKey"], channel), all);
  assert.deepEqual(refusals(["apiCriteria"], channel), none);
});

// The ingress registers deployments while a command is in flight. The kernel's `publish` asks the criteria of every
// deployment the sought receiver comes from, so one arriving between the first answer and the receiver is asked too.
test("a deployment arriving during a publication has its reading asked before an instance starts or a wait is reached", async () => {
  type Chains = Map<string, PopulationChain<Program, State>>;
  type Memory = InstanceType<typeof MemoryPopulation<Program, State, FanOutMachine>>;
  const bpmn = (key: string, start: string, rest: string) => cibProgram(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><message id="M" name="order"/>
  <process id="${key}" isExecutable="true"><startEvent id="S">${start}</startEvent><sequenceFlow id="f1" sourceRef="S" targetRef="N"/>${rest}</process>
</definitions>`)) as Promise<{ readonly options: object }>;
  const byMessage = '<messageEventDefinition messageRef="M"/>';
  const started = await bpmn("Orders", byMessage, '<endEvent id="N"/>');
  const waiting = await bpmn("Waits", "", `<intermediateCatchEvent id="N">${byMessage}</intermediateCatchEvent><sequenceFlow id="f2" sourceRef="N" targetRef="E"/><endEvent id="E"/>`);
  const read = (program: object) => kernelPort.decodeProgram(program as JsonValue);
  const addressed = read(started);
  const keyed = read({ ...await bpmn("Keyed", "", '<endEvent id="N"/>'),
    options: { ...started.options, messageNames: "description", messageCorrelation: "modeledKey" } });
  const sent = (first: Program, during: Action["kind"], arrive: (memory: Memory, chains: Chains) => void, overrides: object) => {
    const chains: Chains = new Map();
    const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers, heldChains(chains), frame);
    memory.deploy("first", "first", first, 0);
    const driven = memory as unknown as { perform: (action: Action, atMs: number) => Answer };
    const perform = driven.perform.bind(memory);
    let arrived = false;
    driven.perform = (action, atMs) => {
      if (action.kind === during && !arrived) {
        arrived = true;
        arrive(memory, chains);
      }
      return perform(action, atMs);
    };
    const command = { kind: "publish", commandId: "c", address: { name: "order" }, criteria: [], variables: [], mode: "any", ...overrides };
    const { resolution } = answerOf(memory.command("c", "publish", command, "c", 1)) as { resolution: JsonValue };
    assert.ok(arrived, `no ${during} in this publication`);
    return resolution;
  };
  const criterion = (target: object, expected: object) => ({ criteria: [{ target, expected }] });
  const local = { kind: "localVariable", name: "x" };
  const deploys = (program: Program) => (memory: Memory) => void memory.deploy("arriving", "arriving", program, 1);

  const waits = read(waiting);
  assert.deepEqual([
    sent(keyed, "scanMessage", deploys(addressed), criterion(local, { kind: "stringList", value: ["a"] })),
    sent(keyed, "readRegistry", deploys(addressed), { ...criterion(local, { kind: "string", value: "a" }), mode: "startOnly",
      address: { name: "order", definition: { processKey: "Orders" } } }),
    // An instance that began to wait only after the keyed deployment: no order of the three lets the Message reach it.
    sent(waits, "scanMessage", (memory, chains) => {
      memory.deploy("arriving", "arriving", keyed, 1);
      const begun = kernelPort.step(waits, null, kernelPort.decodeStimulus({ kind: "start", commandId: "I", instanceId: "I", variables: [] }).input);
      if (!begun.committed) throw new Error(`the instance did not start: ${begun.code}`);
      chains.set("I", { deploymentId: 1, program: waits, state: begun.state });
      memory.committed("I", 1, waits, begun.state, "I");
    }, { address: { channel: { kind: "directMessage", messageId: "M" } }, ...criterion({ kind: "processInstance" }, { kind: "string", value: "I" }) }),
  ], [
    { kind: "unsupported", code: "correlation-criterion-not-primitive" },
    { kind: "rejected", code: "criteria-start-only" },
    { kind: "unsupported", code: "profile-message-correlation-api-criteria" },
  ]);
});

// A queue holds a command as it came and decodes it on use, and a Run that continues rebuilds the broadcast it was in.
test("a queued command with a number no value can hold stops the ingress instead of being skipped", () => {
  const command = { commandId: "c", address: { name: "S" }, variables: [{ name: "x", value: outside }] };
  const [queued, ticket] = enqueueCommand(emptyIngress, "c", "broadcast", command, "d");
  assert.notEqual(ticket, null);
  assert.throws(() => advance(binding.populationPort as never, queued, 0), /codec\.valueOutsideDomain/u);
});

test("a broadcast under way whose stored state holds a number no value can hold is not resumed", () => {
  const kept = keptDouble(0x3ff8000000000000n);
  assert.ok(kept !== null);
  const machine = fanOutBegin("c", [{ tag: PendingTag.Intent, emitter: "I", intent: {
    address: { tag: SignalAddressTag.Named, name: "S" }, variables: [["x", { tag: "double", bits: kept } as unknown as Value]], businessKey: null,
    origin: { processInstanceId: "I", element: "Throw", activation: 1 }, issuer: null,
  } }], populationCapacity.receivers);
  const stored = JSON.stringify(binding.machineToWire(machine));
  assert.equal(JSON.stringify(binding.machineToWire(binding.machineFromWire(JSON.parse(stored) as Wire))), stored);
  const damaged = stored.replace(String(kept), String(negativeZero));
  assert.notEqual(damaged, stored);
  assert.throws(() => binding.machineFromWire(JSON.parse(damaged) as Wire), /state-decode-value/u);
});

test("a full queue refuses a command before acceptance, and an emit is not counted against the queue's command capacity", () => {
  let state: IngressState = emptyIngress;
  for (let index = 0; index < populationCapacity.queue; index += 1) {
    const [next, ticket] = enqueueCommand(state, `c${String(index)}`, "broadcast", {}, "d");
    assert.notEqual(ticket, null);
    state = next;
  }
  assert.equal(enqueueCommand(state, "over", "broadcast", {}, "d")[1], null);
  const offered = enqueueEmit(frame, state, { workflowId: "W", revision: 1, commandId: "i1", count: 1, digest: "" }, []);
  assert.ok("state" in offered);
  assert.equal(offered.state.queue.length, populationCapacity.queue + 1);
  assert.deepEqual(enqueueEmit(frame, offered.state, { workflowId: "W", revision: 1, commandId: "i1", count: 1, digest: "" }, []), offered,
    "a repeated emit is one hand-off");
});

test("a deployment request answers once, conflicts with other content, and supersedes its key's consumed Timer starts", () => {
  // A compact registry of [key, deploymentId] pairs, the last of a key its current deployment, kept as key records.
  const held = (registry: Wire) => (registry ?? []) as [string, number][];
  const kernel = port({
    registerSummary: (registry, deploymentId, candidate) => ({ summary: candidate, key: String(candidate),
      versions: [[String(candidate), deploymentId]], registry: [...held(registry), [String(candidate), deploymentId]] }),
    currentOf: (registry, key) => held(registry).findLast(([heldKey]) => heldKey === key)?.[1] ?? null,
    registryReads: (candidate) => ({ keys: [String(candidate)], names: [] }),
    projectedRegistry: (_readings, records) => records.flatMap((record) => record.current === null ? [] : [[record.key, record.current.deploymentId]]),
    registryRecords: (registry) => [...new Map(held(registry)).entries()]
      .map(([key, deploymentId]) => ({ key, count: 1, current: { deploymentId, messageStartNames: [] } })),
    readingsOf: () => null,
  });
  let keys = keys0;
  const orders = { summary: "Orders", identifierBytes: 8, identityBytes: 8 };
  let state: import("../src/population.ts").IngressState<Wire> = { ...emptyIngress, timers: [[1, 0, 60_000, 0, []]] };
  // As the ingress registers a request: its shard's record, if any, answers it; otherwise the ingress decides.
  let records: import("../src/population-keys.ts").DeploymentRequestRecord[] = [];
  const deploy = (deploymentRequestId: string, digest: string, candidate: import("../src/population-registration.ts").DeploymentCandidate, atMs: number) => {
    const known = records.find((record) => record.deploymentRequestId === deploymentRequestId) ?? null;
    const read = "summary" in candidate ? keyShardRead(keys, { keys: [String(candidate.summary)], names: [] }) : noRecords;
    const registered = registrations.requestAnswered(state, digest,
      registrations.registerDeployment(kernel, frame, state, read, deploymentRequestId, digest, candidate, atMs), known, null);
    state = registered.state;
    if (registered.writes !== null) [keys] = keyShardWrite(keys, registered.writes);
    if (registered.writes !== null) records = [...records, ...registered.writes.requests];
    return registered.answer;
  };
  const deployed = deploy("r1", "d1", orders, 0);
  assert.deepEqual(deployed, { deploymentId: 1, versions: [["Orders", 1]], deployedAtMs: 0 });
  const first = state;
  assert.deepEqual(deploy("r1", "d1", orders, 5), deployed);
  assert.deepEqual(deploy("r1", "other", orders, 5), { refused: registrations.deploymentRequestConflictCode });
  assert.equal(state, first, "a repeated request changes nothing");
  const refusal = deploy("r2", "d2", { refused: "deployment.messageStartName" }, 5);
  assert.deepEqual(refusal, { refused: "deployment.messageStartName" });
  assert.equal(state.deployments, 2, "a refused deployment takes its ordinal");
  assert.deepEqual(registrations.registeredDeploymentIds(state), [1]);
  assert.equal(state.timers.length, 1);
  assert.deepEqual(deploy("r3", "d3", orders, 10), { deploymentId: 3, versions: [["Orders", 3]], deployedAtMs: 10 });
  assert.deepEqual(deploy("r2", "d2", { refused: "deployment.messageStartName" }, 15), refusal, "a refused request answers alike");
  assert.deepEqual(records.map((record) => record.deploymentRequestId), ["r1", "r2", "r3"]);
  assert.deepEqual(state.timers, [], "a superseded deployment's occurrences can never decide a verdict again");
});

test("a Timer start firing that would add an entry past the ledger's capacity is refused", () => {
  const view: CommandView = { kind: "timerStart", commandId: "fire", deploymentId: 1, startEvent: "T", dueMs: 60_000 };
  const kernel = port({ ...rendered, decodeCommand: () => ({ view, command: "command" }), timerStartCheck: () => null, projectedRegistry: () => null,
    summaryKey: () => "K", timerStartIndex: () => 0, nextTimerOccurrence: () => null });
  // The starts of other deployments fill the ledger; the firing would add an entry for its own.
  const timers: import("../src/population-timers.ts").TimerLedger =
    Array.from({ length: populationCapacity.timerOccurrences }, (_, index) => [index + 2, 0, 60_000, 0, []]);
  const [state, ticket] = enqueueCommand({ ...emptyIngress, deployments: 1, currentIds: [1], timers }, "fire", "timerStart", {}, "d");
  assert.ok(ticket !== null);
  const [reading, read] = advance(kernel, state, 60_000);
  assert.equal(read?.kind, "readDeployment");
  const [keyed, keyRead] = advance(kernel, answerWith(kernel, reading, { kind: "deployment", summary: "S" }), 60_000);
  assert.equal(keyRead?.kind, "readRegistry");
  const [settled, action] = advance(kernel, answerWith(kernel, keyed, { kind: "registry", records: noRecords }), 60_000);
  assert.equal(action, null);
  assert.deepEqual(takeAnswer(settled, ticket)?.[1],
    { commandId: "fire", ordinal: 1, atMs: 60_000, resolution: { kind: "rejected", code: population.timerLedgerCapacityCode }, chain: null });
});

test("a broadcast whose first snapshot exceeds the receivers one command may reach is rejected before any receiver", () => {
  const view: CommandView = { kind: "broadcast", commandId: "b", address: { name: "S" }, hasVariables: false };
  const snapshot = Array.from({ length: populationCapacity.receivers + 1 }, (_, index) => index);
  const kernel = port({
    ...rendered, decodeCommand: () => ({ view, command: "broadcast" }), broadcastRefusal: () => null, broadcastEmission: () => null,
    emissionAddress: () => null, emissionVariables: () => null, linearize: () => snapshot, broadcastBegin: () => "machine",
  });
  const [state, ticket] = enqueueCommand(emptyIngress, "b", "broadcast", {}, "d");
  assert.ok(ticket !== null);
  const [scanning, scan] = advance(kernel, state, 0);
  assert.equal(scan?.kind, "scanSignal");
  const answered = answerWith(kernel, scanning, { kind: "signalScan", chains: [], starts: [] });
  assert.deepEqual(takeAnswer(answered, ticket)?.[1], { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "rejected", code: population.fanOutCapacityCode }, chain: null });
});

// Finding 8 of the cold audit: a scan's pages all enter the ingress's Event History, so a scan stops once its receivers
// pass the cap (`scanPages`), and an answer beyond the cap is refused for the cap before any whole-answer check reads
// the receivers it no longer holds (owner decision 2026-12-10). Every such outcome is a refusal without commit.
test("a broadcast scan beyond the receivers one command may reach is refused for the cap before its variables are checked", () => {
  const view: CommandView = { kind: "broadcast", commandId: "b", address: { name: "S" }, hasVariables: true };
  const kernel = port({
    ...rendered, decodeCommand: () => ({ view, command: "broadcast" }), broadcastRefusal: () => null, broadcastEmission: () => null,
    emissionAddress: () => null, emissionVariables: () => null, linearize: () => [], broadcastBegin: () => "machine",
  });
  const [state, ticket] = enqueueCommand(emptyIngress, "b", "broadcast", {}, "d");
  assert.ok(ticket !== null);
  const [scanning, scan] = advance(kernel, state, 0);
  assert.equal(scan?.kind, "scanSignal", "a broadcast's scan, which may stop past the cap");
  const receivers = Array.from({ length: populationCapacity.receivers + 1 }, (_, index) => index);
  const answered = answerWith(kernel, scanning, { kind: "signalScan", starts: [],
    chains: [{ workflowId: "w", instanceId: "i", receivers, refusesVariables: true }] } as never);
  assert.deepEqual(takeAnswer(answered, ticket)?.[1], { commandId: "b", ordinal: 1, atMs: 0, resolution: { kind: "rejected", code: population.fanOutCapacityCode }, chain: null });
});

// CIB-LIM-0158: a scan whose next page the ingress's Run could not record within its Event History budget, where
// rolling over gives it no more room, answers `historyBudget` (`budgetedScan` in `population-ingress.ts`).
test("a publication whose scan passed the Run's history budget is refused with the budget's code, before any receiver", () => {
  const view: CommandView = { kind: "publish", commandId: "m", definition: null, executions: true, starts: true, channel: null, name: "M" };
  const kernel = port({ ...rendered, decodeCommand: () => ({ view, command: "publish" }), publicationRefusal: () => null, publication: () => null });
  const [state, ticket] = enqueueCommand(emptyIngress, "m", "publish", {}, "d");
  assert.ok(ticket !== null);
  const [scanning, scan] = advance(kernel, state, 0);
  assert.equal(scan?.kind, "scanMessage");
  const answered = answerWith(kernel, scanning, { kind: "historyBudget" });
  assert.deepEqual(takeAnswer(answered, ticket)?.[1], { commandId: "m", ordinal: 1, atMs: 0, resolution: { kind: "rejected", code: population.historyBudgetCode }, chain: null });
  assert.deepEqual(advance(kernel, answered, 0)[1], null, "nothing is delivered or started after the refusal");
});

test("a publication two chains refuse answers the least refusal code, not the first registered chain's", () => {
  const view: CommandView = { kind: "publish", commandId: "p", definition: null, executions: true, starts: false, channel: null, name: "M" };
  const kernel = port({ ...rendered, decodeCommand: () => ({ view, command: "publish" }), publicationRefusal: () => null,
    publication: () => "publication" });
  const [state, ticket] = enqueueCommand(emptyIngress, "p", "publish", {}, "d");
  assert.ok(ticket !== null);
  const [scanning, scan] = advance(kernel, state, 0);
  assert.equal(scan?.kind, "scanMessage");
  const answered = answerWith(kernel, scanning, { kind: "messageScan", chains: [
    { workflowId: "W1", scan: { kind: "refused", refusal: { kind: "unsupported", code: "correlation-key-type" } } },
    { workflowId: "W2", scan: { kind: "refused", refusal: { kind: "unsupported", code: "correlation-key-empty" } } },
  ] });
  assert.deepEqual(takeAnswer(answered, ticket)?.[1],
    { commandId: "p", ordinal: 1, atMs: 0, resolution: { kind: "unsupported", code: "correlation-key-empty" }, chain: "W2" }, "with the chain that has it");
});

test("a caller whose chain configuration differs from the ingress's is refused, never run under the other", () => {
  const held = { scheduling: "durable", historyEventBudget: null } as const;
  assert.equal(population.configurationConflict(held as never, { ...held } as never), null);
  assert.equal(population.configurationConflict(held as never, { ...held, historyEventBudget: 5 } as never),
    population.configurationConflictCode);
});

test("a Run continuing as new carries no answer beside its ledger, and stays for a young one the ledger has no room for", () => {
  const view: CommandView = { kind: "broadcast", commandId: "b", address: { name: "S" }, hasVariables: false };
  const kernel = port({ ...rendered, decodeCommand: () => ({ view, command: "broadcast" }), broadcastRefusal: () => null, broadcastEmission: () => null,
    emissionAddress: () => null, emissionVariables: () => null, linearize: () => [],
    broadcastBegin: () => null });
  let [state] = enqueueCommand(emptyIngress, "b", "broadcast", {}, "d");
  [state] = enqueueCommand(state, "c", "broadcast", {}, "d");
  [state] = advance(kernel, state, 0);
  const answered = answerWith(kernel, state, { kind: "signalScan", chains: [], starts: [] });
  assert.deepEqual(answered.answers, [[1, answered.ledger[0]]]);
  assert.deepEqual(carry.withoutAnswers(answered).answers, []);
  const settledAt = new Map([[1, 5_000]]);
  assert.equal(carry.unreadUntil(answered, settledAt, 30_000), 0, "the ledger carries it");
  assert.equal(carry.unreadUntil({ ...answered, ledger: [] }, settledAt, 30_000), 35_000);
  const yielded = { ...answered, ledger: [] };
  assert.deepEqual(carry.withUnread(yielded, settledAt, 4_999).ledger, answered.ledger);
  assert.deepEqual(carry.withUnread(yielded, settledAt, 5_000).ledger, [], "its client had its time");
  assert.equal(carry.withUnread(answered, settledAt, 0), answered, "a held entry is not carried twice");
  assert.equal(carry.unreadUntil({ ...answered, answers: [], ledger: [] }, settledAt, 30_000), 0, "its Update returned it");
  // The next Run's ledger may yield what it carried, so that Run holds it as its own.
  const resumed = carry.resumedState({ ...kernel, machineOf: (machine: Wire) => machine } as never, carry.withoutAnswers(answered));
  assert.deepEqual(resumed.answers, [[0, answered.ledger[0]]]);
  assert.deepEqual(populationResult({ ...resumed, ledger: [] }, "b"), { kind: "settled", answer: answered.ledger[0]?.kind === "command" ? answered.ledger[0].answer : null });
});

test("a population start whose instance identity a directly started chain holds is refused, never attached or waited on", async () => {
  const read = await readKernelProgram({
    bytes: await readFile(new URL("../../../scenarios/timer-start-event/process.bpmn", import.meta.url)),
    overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const program = kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)) as JsonValue);
  const startEvent = "TimerStart_PT1S";
  const instanceId = timerInstanceId(1, startEvent, 1_000);
  const firing = { commandId: "fire", deploymentId: 1, startEvent, dueMs: 1_000 };
  const fresh = () => {
    const chains = new Map<string, PopulationChain<Program, State>>();
    const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers, heldChains(chains), frame);
    memory.deploy("d", "digest", program, 0);
    return { memory, chains };
  };
  const started = answerOf(fresh().memory.command("fire", "timerStart", firing, "f", 1_000)) as { resolution: { entries: { kind: string }[] } };
  assert.equal(started.resolution.entries[0]?.kind, "started", "without the direct chain the occurrence starts its instance");

  const { memory, chains } = fresh();
  const direct = kernelPort.step(program, null, kernelPort.decodeStimulus({
    kind: "start", commandId: "direct", instanceId, startEvent, trigger: { kind: "timer", logicalTimeMs: 1_000 }, variables: [],
  }).input);
  if (!direct.committed) throw new Error(`the direct start did not commit: ${direct.code}`);
  chains.set(instanceId, { deploymentId: 1, program, state: direct.state });
  memory.committed(instanceId, 1, program, direct.state, "direct");
  const answer = answerOf(memory.command("fire", "timerStart", firing, "f", 1_000)) as { resolution: JsonValue };
  assert.deepEqual(answer.resolution, {
    kind: "fanOut",
    entries: [{ kind: "failed", target: { kind: "start", deploymentId: 1, startEvent }, outcome: "rejected",
      code: population.instanceIdentityInUseCode }],
  });
  assert.equal(chains.get(instanceId)?.state, direct.state, "the direct chain is untouched");
});

test("a chain a population delivery steps keeps the registration that delivery made", async () => {
  const read = await readKernelProgram({
    bytes: await readFile(new URL("../../../scenarios/message-key-correlation/unbound-key.bpmn", import.meta.url)),
    overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const program = kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)) as JsonValue);
  const chains = new Map<string, PopulationChain<Program, State>>();
  const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers, heldChains(chains), frame);
  memory.deploy("d", "digest", program, 0);
  const channel = { kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: "Operation_ConfirmSettlement",
    messageId: "Message_SettlementConfirmed" };
  let state: State | null = null;
  for (const stimulus of [
    { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "Property_SettlementReference", value: { kind: "string", value: "s-7" } }] },
    { kind: "deliver", commandId: "bind", occurrence: { processInstanceId: "I", elementId: "MessageCatch_InitialSettlement", activation: 1 },
      trigger: { kind: "message", channel }, payload: { kind: "string", value: "s-42" } },
  ]) {
    const stepped = kernelPort.step(program, state, kernelPort.decodeStimulus(stimulus).input);
    if (!stepped.committed) throw new Error(`${stimulus.commandId} did not commit: ${stepped.code}`);
    state = stepped.state;
    chains.set("I", { deploymentId: 1, program, state });
    memory.committed("I", 1, program, state, stimulus.commandId);
  }
  const addresses = () => memory.shards.flatMap((shard) => shard.registrations)
    .find((registration) => registration.workflowId === "I")?.addresses.length;
  assert.equal(addresses(), 1, "the correlated catch waits alone");
  const answer = answerOf(memory.command("p", "publish", {
    kind: "publish", commandId: "p", address: { channel }, variables: [], mode: "executionsOnly",
    criteria: [{ target: { kind: "processVariable", name: "CorrelationKey_SettlementReference" }, expected: { kind: "string", value: "s-42" } }],
  }, "p", 0)) as { resolution: { kind: string } };
  assert.equal(answer.resolution.kind, "committed");
  assert.equal(addresses() ?? 0, 0, "the ended chain's re-registration, which the delivery made, survives the driver's answer");
});

// A fan-out's start carries no ranking (CIB-LIM-0053), so a Conditional contest it raises stays refused.
test("a Timer start fan-out whose start raises a Conditional contest answers it unsupported", async () => {
  const condition = `<bpmn:conditionalEventDefinition><bpmn:condition xsi:type="bpmn:tFormalExpression">true</bpmn:condition></bpmn:conditionalEventDefinition>`;
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D"
  targetNamespace="urn:t" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1">
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="TimerStart"><bpmn:timerEventDefinition><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:startEvent>
    <bpmn:sequenceFlow id="f1" sourceRef="TimerStart" targetRef="T"/><bpmn:userTask id="T"/>
    <bpmn:sequenceFlow id="f2" sourceRef="T" targetRef="E"/><bpmn:endEvent id="E"/>
    <bpmn:boundaryEvent id="B1" attachedToRef="T">${condition}</bpmn:boundaryEvent>
    <bpmn:sequenceFlow id="f3" sourceRef="B1" targetRef="E1"/><bpmn:endEvent id="E1"/>
    <bpmn:boundaryEvent id="B2" attachedToRef="T">${condition}</bpmn:boundaryEvent>
    <bpmn:sequenceFlow id="f4" sourceRef="B2" targetRef="E2"/><bpmn:endEvent id="E2"/>
  </bpmn:process>
</bpmn:definitions>`;
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const program = kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)) as JsonValue);
  const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers,
    heldChains(new Map<string, PopulationChain<Program, State>>()), frame);
  memory.deploy("d", "digest", program, 0);
  const firing = { commandId: "fire", deploymentId: 1, startEvent: "TimerStart", dueMs: 1_000 };
  const answer = answerOf(memory.command("fire", "timerStart", firing, "f", 1_000)) as { resolution: JsonValue };
  assert.deepEqual(answer.resolution, {
    kind: "fanOut",
    entries: [{ kind: "failed", target: { kind: "start", deploymentId: 1, startEvent: "TimerStart" }, outcome: "unsupported",
      code: "conditions-simultaneous" }],
  });
});

/** Two `echo-relay` instances that answer every echo with an echo, held in `chains`, whose `set` the caller may wrap. */
async function echoPopulation(kernel: PopulationPort<Program, State, FanOutMachine>, receivers: number,
  store: (chains: Map<string, PopulationChain<Program, State>>) => import("../src/population-memory.ts").PopulationChains<Program, State>) {
  const read = await readKernelProgram({
    bytes: await readFile(new URL("../../../scenarios/open-rows/signal-broadcast-population/echo-relay.bpmn", import.meta.url)),
    overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const program = kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)) as JsonValue);
  const chains = new Map<string, PopulationChain<Program, State>>();
  const memory = new MemoryPopulation(kernel, kernelPort.hostView, receivers, store(chains), frame);
  memory.deploy("d", "digest", program, 0);
  for (const instanceId of ["Echo_A", "Echo_B"]) {
    const started = kernelPort.step(program, null, kernelPort.decodeStimulus({ kind: "start", commandId: instanceId, instanceId, variables: [] }).input);
    if (!started.committed) throw new Error(`${instanceId} did not start: ${started.code}`);
    chains.set(instanceId, { deploymentId: 1, program, state: started.state });
    memory.committed(instanceId, 1, program, started.state, instanceId);
  }
  const broadcast = () => answerOf(memory.command("echo", "broadcast", {
    kind: "broadcast", commandId: "echo", variables: [],
    address: { signalRef: { id: "Signal_Echo", namespace: "urn:bpmn-lean:scenarios:signal-broadcast-population:echo-relay" } },
  }, "echo", 10)) as { resolution: { kind: string; entries: { kind: string; code?: string; outcome?: string; target?: unknown }[] } };
  return { memory, broadcast };
}

/** `populationPort` counting its machine encodings, and failing, never hanging, past `steps` fan-out steps. */
function countingPort(steps: number) {
  const counts = { machineWire: 0, fanOutNext: 0 };
  const kernel: PopulationPort<Program, State, FanOutMachine> = {
    ...binding.populationPort,
    machineWire: (machine) => {
      counts.machineWire += 1;
      return binding.populationPort.machineWire(machine);
    },
    fanOutNext: (machine) => {
      counts.fanOutNext += 1;
      if (counts.fanOutNext > steps) throw new Error(`the fan-out took more than ${String(steps)} steps`);
      return binding.populationPort.fanOutNext(machine);
    },
  };
  return { kernel, counts };
}

// The driver holds the fan-out machine as the binding's value between actions (`IngressState`): encoding it at every
// action, as a capacity measure of the whole ingress would, makes one cascade quadratic in its receivers.
test("an echo cascade up to the receivers one command may reach settles without encoding its fan-out machine", async () => {
  const receivers = 300;
  // About four fan-out steps a receiver (measured 2026-11-13: 4R + 1); twice that fails a driver that loops.
  const { kernel, counts } = countingPort(8 * receivers);
  const { broadcast } = await echoPopulation(kernel, receivers, heldChains);
  const answer = broadcast();
  assert.equal(answer.resolution.entries.length, receivers + 1, "every receiver, then the stop at the budget");
  assert.equal(answer.resolution.entries.at(-1)?.code, "host.population.fanOutCapacity");
  assert.equal(counts.machineWire, 0, "the memory population never continues as new, so it never encodes the machine");
});

// Only an input that is no population input emits (population ingress, Process Workflow row): a delivery's or a
// population start's intents return in its answer and the fan-out cascades them. The echoes would otherwise go on as
// emits without end, so the step budget fails such a driver rather than hanging it. The positive control offers the
// same state as the chain's own input, which the observation must see as an emit.
test("a population delivery's thrown Signals return in its answer and cascade, never offered as an emit", async () => {
  let held: Map<string, PopulationChain<Program, State>> | null = null;
  const { kernel } = countingPort(200);
  const { memory, broadcast } = await echoPopulation(kernel, 6, (chains) => {
    held = chains;
    return heldChains(chains);
  });
  const answer = broadcast();
  assert.ok(answer.resolution.entries.filter((entry) => entry.kind === "delivered").length > 2,
    "the echoes the deliveries threw reached receivers beyond the two the broadcast found");
  for (const workflowId of ["Echo_A", "Echo_B"]) assert.deepEqual(memory.held(workflowId), [], `${workflowId} offered no emit`);
  assert.ok(memory.ingress.ledger.every((entry) => entry.kind === "command"), "the ingress settled no emit");
  const echoA = held!.get("Echo_A")!;
  memory.committed("Echo_A", echoA.deploymentId, echoA.program, echoA.state, "own-input");
  assert.equal(memory.held("Echo_A").length, 1, "the same state as the chain's own input is offered as an emit");
});

/** A chain store that refuses every candidate after the first `commits`, as a capacity bound of the host would. */
function refusingAfter(commits: number) {
  return (chains: Map<string, PopulationChain<Program, State>>) => {
    let stored = 0;
    return {
      taken: (workflowId: string) => chains.has(workflowId),
      get: (workflowId: string) => chains.get(workflowId),
      set: (workflowId: string, chain: PopulationChain<Program, State>) => {
        if (stored >= commits) return { kind: "failed" as const, failure: binding.populationPort.capacityFailure("host.capacity.state") };
        stored += 1;
        chains.set(workflowId, chain);
        return null;
      },
      refused: () => null,
      unstarted: () => undefined,
      answered: () => undefined,
      instant: (_: State, atMs: number) => atMs,
    };
  };
}

// A capacity refusal leaves the chain as it was and records a failed receiver, which throws nothing: it ends that
// branch of the fan-out instead of re-firing it, so the command settles within its receivers.
test("a broadcast whose every delivery the host refuses settles with each receiver failed by the bound", async () => {
  const { kernel } = countingPort(8 * 300);
  const { broadcast } = await echoPopulation(kernel, 300, refusingAfter(0));
  assert.deepEqual(broadcast().resolution.entries.map((entry) => [entry.kind, entry.outcome, entry.code]), [
    ["failed", "unsupported", "host.capacity.state"], ["failed", "unsupported", "host.capacity.state"]]);
});

test("a cascade whose delivery the host refuses midway ends there and settles within its receivers", async () => {
  const { kernel } = countingPort(8 * 300);
  const { broadcast } = await echoPopulation(kernel, 300, refusingAfter(10));
  const entries = broadcast().resolution.entries;
  assert.equal(entries.filter((entry) => entry.kind === "delivered").length, 10);
  assert.ok(entries.length <= 12, `the refused chains throw no further echo (${String(entries.length)} entries)`);
  assert.deepEqual(entries[10], { kind: "failed", target: entries[10]?.target, outcome: "unsupported", code: "host.capacity.state" });
  assert.ok(entries.slice(11).every((entry) => entry.kind !== "delivered"), "nothing is delivered after the refusal");
});

// CIB-LIM-0158: a cascade snapshot its Run could not record within the history budget, once rolling over gives it no
// more room, stops the cascade as a spent fan-out does, at the receiver the whole snapshot would reach first. The
// ingress reads only the snapshot's first chain for it (`budgetedScan`), which must linearize to that same receiver.
test("a cascade whose snapshot passed the Run's history budget stops at the receiver it would reach first, its earlier receivers committed", async () => {
  class AtSnapshot extends Error {}
  const kernel: PopulationPort<Program, State, FanOutMachine> = {
    ...binding.populationPort,
    fanOutNext: (machine) => {
      const next = binding.populationPort.fanOutNext(machine);
      if (next.kind === "snapshot") throw new AtSnapshot();
      return next;
    },
  };
  let held = new Map<string, PopulationChain<Program, State>>();
  const { memory, broadcast } = await echoPopulation(kernel, populationCapacity.receivers, (chains) => {
    held = chains;
    return heldChains(chains);
  });
  // The broadcast reaches Echo_A first, whose echo is the cascade's first snapshot; the driver stops before it.
  assert.throws(broadcast, AtSnapshot);
  const real = binding.populationPort;
  const [scanning, action] = population.advance(real, frame, memory.ingress, 10);
  assert.ok(action?.kind === "scanSnapshot", "a cascade's snapshot is next");
  assert.equal(action.reach, populationCapacity.receivers - 1, "it reads only as far as the cascade's remaining reach");
  const answers = [...held].map(([workflowId, chain]) => ({ workflowId, instanceId: real.instanceIdOf(chain.state), refusesVariables: false,
    receivers: real.signalReceivers(chain.program, chain.state, action.address, action.emitter) })).reverse();
  // Echo_A's own echo does not reach it: the snapshot holds Echo_B only.
  assert.deepEqual(answers.map((chain) => [chain.instanceId, chain.receivers.length]), [["Echo_B", 1], ["Echo_A", 0]]);
  const first = real.receiverView(real.linearize(answers.map((chain) => [chain.instanceId, chain.receivers] as const), [])[0]!);
  assert.ok(first.kind === "occurrence" && first.occurrence.processInstanceId === "Echo_B", "the whole snapshot reaches Echo_B first");
  const reaching = answers.filter((chain) => chain.receivers.length > 0);
  const least = reaching.filter((chain) => reaching.every((other) => compareStrings(chain.instanceId, other.instanceId) <= 0));
  assert.throws(() => population.answer(real, frame, scanning, { kind: "closed", passed: 0, first: null, lost: null }, populationCapacity.receivers), TypeError);
  const stopped = population.answer(real, frame, scanning, { kind: "closed", passed: 0, lost: null,
    first: { kind: "signalScan", chains: least.map((chain) => ({ ...chain, receivers: packReceivers(chain.receivers as readonly JsonValue[]) })), starts: [] } }, populationCapacity.receivers);
  const [settled, next] = advancedPastRecords(population, real, frame, stopped, 10);
  assert.equal(next, null, "the cascade reaches no receiver after its stop");
  const answer = settled.ledger.find((entry) => entry.kind === "command" && entry.commandId === "echo");
  type Reference = { readonly processInstanceId?: string };
  const entries = (answer?.kind === "command" ? answer.answer.resolution : null) as { kind: string; entries: { kind: string;
    target?: Reference & { readonly occurrence?: Reference }; outcome?: string; code?: string }[] } | null;
  assert.equal(entries?.kind, "fanOut");
  assert.deepEqual(entries?.entries.map((entry) => [entry.kind,
    entry.target?.processInstanceId ?? entry.target?.occurrence?.processInstanceId, entry.outcome ?? null, entry.code ?? null]), [
    ["delivered", "Echo_A", null, null], ["failed", "Echo_B", "unsupported", population.historyBudgetCode]],
  "Echo_A's delivery stays committed, Echo_B is never reached, and the stop names the receiver the snapshot reaches first");
});

/**
 * A population of one process the Signal *go* starts, which throws *go* again and holds a User Task, so each start
 * starts the next, under its program's identity bound or `identityBytes`; the answer to broadcasting *go*.
 */
async function relayPopulation(identityBytes: number | null) {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t:relay">
  <signal id="Signal_Go" name="go" />
  <process id="P" isExecutable="true">
    <startEvent id="Started"><signalEventDefinition signalRef="Signal_Go" /></startEvent>
    <intermediateThrowEvent id="Relay"><signalEventDefinition signalRef="Signal_Go" /></intermediateThrowEvent>
    <userTask id="Hold" />
    <sequenceFlow id="f1" sourceRef="Started" targetRef="Relay" />
    <sequenceFlow id="f2" sourceRef="Relay" targetRef="Hold" />
  </process>
</definitions>`;
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  const decoded = kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)) as JsonValue);
  const program = identityBytes === null ? decoded
    : { ...decoded, options: { ...decoded.options, bounds: { ...decoded.options.bounds, instanceIdentityBytes: identityBytes } } };
  const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers,
    heldChains(new Map<string, PopulationChain<Program, State>>()), frame);
  memory.deploy("d", "digest", program, 0);
  const go = { kind: "broadcast", commandId: "go", variables: [], address: { signalRef: { id: "Signal_Go", namespace: "urn:t:relay" } } };
  const answer = answerOf(memory.command("go", "broadcast", go, "go", 10)) as { resolution: { entries: { kind: string; code?: string }[] } };
  const entries = answer.resolution.entries;
  assert.deepEqual(entries.slice(0, -1).map((entry) => entry.kind), entries.slice(0, -1).map(() => "started"));
  return { memory, answer, entries };
}

async function takesTheNextCommand(memory: Awaited<ReturnType<typeof relayPopulation>>["memory"]) {
  const later = answerOf(memory.command("none", "evaluateConditions", { kind: "evaluateConditions", commandId: "none", variables: [] }, "n", 20)) as
    { resolution: { kind: string; code?: string } };
  assert.deepEqual(later.resolution, { kind: "rejected", code: "no-conditional-start" }, "the ingress takes the next command");
}

// The instances' names stay short however deep the cascade is (`derivedInstanceId`), so the room of its answer bounds it:
// 753 instances (measured 2026-12-31).
test("a cascade of Signal starts that rethrow their Signal stops at the Query bound, and the ingress goes on", async () => {
  const { memory, answer, entries } = await relayPopulation(null);
  assert.deepEqual([entries.at(-1)?.kind, entries.at(-1)?.code], ["failed", population.fanOutCapacityCode]);
  assert.ok(entries.length < populationCapacity.receivers, `the bytes stop it before the receiver cap (${String(entries.length)} entries)`);
  assert.ok(capacity.canonicalBytes({ kind: "settled", answer }) <= chainCapacity.queryBytes, "the answer fits the Query bound");
  await takesTheNextCommand(memory);
});

test("a cascade of Signal starts whose names pass a deployment's own identity bound stops there, and the ingress goes on", async () => {
  const { memory, entries } = await relayPopulation(96);
  assert.deepEqual([entries.at(-1)?.kind, entries.at(-1)?.code], ["failed", population.instanceIdentityBoundCode]);
  await takesTheNextCommand(memory);
});

// The kernel refuses a broadcast's and a Conditional evaluation's form before anything else
// (`broadcastFormRefusal`, `evaluationFormRefusal`); the ingress asks the same functions, so it skips neither.
test("a broadcast or a Conditional evaluation that marks a variable transient or names a tenant settles refused before any scan", async () => {
  const { memory } = await echoPopulation(binding.populationPort, populationCapacity.receivers, heldChains);
  const address = { signalRef: { id: "Signal_Echo", namespace: "urn:bpmn-lean:scenarios:signal-broadcast-population:echo-relay" } };
  const go = [{ name: "go", value: { kind: "boolean", value: true } }];
  const forms: readonly (readonly [JsonValue, JsonValue])[] = [
    [{ variables: go, transients: [{ name: "go" }], tenant: { tenantId: "a" } }, { kind: "rejected", code: "transient-variables-not-admitted" }],
    [{ variables: [], tenant: { tenantId: "a" } }, { kind: "unsupported", code: "command-tenant-selector" }],
    [{ variables: [], tenant: { withoutTenantId: true } }, { kind: "unsupported", code: "command-tenant-selector" }],
  ];
  forms.forEach(([form, expected], index) => {
    const sent = { kind: "broadcast", commandId: `b${String(index)}`, address, ...(form as object) } as JsonValue;
    const evaluated = { kind: "evaluateConditions", commandId: `e${String(index)}`, ...(form as object) } as JsonValue;
    const broadcast = answerOf(memory.command(`b${String(index)}`, "broadcast", sent, `b${String(index)}`, 20)) as { resolution: JsonValue };
    const evaluation = answerOf(memory.command(`e${String(index)}`, "evaluateConditions", evaluated, `e${String(index)}`, 20)) as
      { resolution: JsonValue };
    assert.deepEqual([broadcast.resolution, evaluation.resolution], [expected, expected]);
  });
});

test("a job definition's overriding priority settles unsupported with the kernel's code and reads nothing", () => {
  const command = { commandId: "o", deploymentId: 1, definition: { element: "S", subject: "element", kind: "timer" }, priority: "7", cascade: false };
  const decoded = binding.populationPort.decodeCommand("overrideJobPriority", command);
  const kernel = port({ ...rendered, decodeCommand: () => ({ view: decoded.view, command: "command" }) });
  const [state, ticket] = enqueueCommand({ ...emptyIngress, deployments: 1, currentIds: [1] }, "o", "overrideJobPriority", {}, "d");
  assert.ok(ticket !== null);
  const [settled, action] = advance(kernel, state, 10);
  assert.equal(action, null);
  assert.deepEqual(takeAnswer(settled, ticket)?.[1],
    { commandId: "o", ordinal: 1, atMs: 10, resolution: { kind: "unsupported", code: "job-priority-override" }, chain: null });
});
