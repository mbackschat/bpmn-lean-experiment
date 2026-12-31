/**
 * The population ingress's stated capacities reached through the real kernel port (T48): each count is refused with
 * its own code, never first with `host.capacity.continuation`, on an ingress that carries nothing else.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { Program, State } from "@bpmn-lean/kernel";

import type { PopulationChain } from "../src/population-memory.ts";
import type { JsonValue, Wire } from "../src/port.ts";

const population = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const registrations = await import(new URL("../dist/population-registration.js", import.meta.url).href) as
  typeof import("../src/population-registration.ts");
const binding = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");
const timerLedger = await import(new URL("../dist/population-timers.js", import.meta.url).href) as typeof import("../src/population-timers.ts");
const { MemoryPopulation, heldChains } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");
const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as typeof import("../src/kernel-port.ts");
const keys = await import(new URL("../dist/population-keys.js", import.meta.url).href) as typeof import("../src/population-keys.ts");
const { canonicalBytes, chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const carry = await import(new URL("../dist/population-carry.js", import.meta.url).href) as typeof import("../src/population-carry.ts");
const answer = await import(new URL("../dist/population-answer.js", import.meta.url).href) as typeof import("../src/population-answer.ts");
const { populationCapacity } = population;

const frame = { population: "P", config: { scheduling: "external", historyEventBudget: null }, rolloverEvents: null,
  continuationBytes: chainCapacity.continuationBytes, queryBytes: chainCapacity.queryBytes } as import("../src/population-carry.ts").IngressFrame;

const hourMs = 3_600_000;

/** The wire form of the program the reader makes of `xml`. */
async function programWire(xml: string): Promise<string> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.stringify(read.program);
}

async function program(xml: string): Promise<Program> {
  return kernelPort.decodeProgram(JSON.parse(await programWire(xml)) as JsonValue);
}

/** A process an unbounded hourly cycle starts, which ends at once, so no chain stays registered. */
const hourlyXml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D"
  targetNamespace="urn:t">
  <bpmn:process id="Hourly" isExecutable="true">
    <bpmn:startEvent id="EveryHour"><bpmn:timerEventDefinition><bpmn:timeCycle xsi:type="bpmn:tFormalExpression">R/PT1H</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:startEvent>
    <bpmn:sequenceFlow id="f1" sourceRef="EveryHour" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;

function resolutionOf(answered: { readonly answer: JsonValue } | { readonly refused: string }): JsonValue {
  if ("refused" in answered) throw new Error(`the ingress refused the command: ${answered.refused}`);
  return (answered.answer as { resolution: JsonValue }).resolution;
}

function hourlyPopulation(continuationBytes: number) {
  return new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers,
    heldChains(new Map<string, PopulationChain<Program, State>>()), { ...frame, continuationBytes });
}

function fire(memory: ReturnType<typeof hourlyPopulation>, index: number, atMs = index * hourMs): JsonValue {
  const firing = { commandId: `fire-${String(index)}-${String(atMs)}`, deploymentId: 1, startEvent: "EveryHour", dueMs: index * hourMs };
  return resolutionOf(memory.command(firing.commandId, "timerStart", firing, firing.commandId, atMs));
}

const started = (resolution: JsonValue): boolean => (resolution as { entries?: { kind: string }[] }).entries?.[0]?.kind === "started";

// A list of consumed occurrences grew by one per firing until the continuation bound refused the 3,829th (T48); the
// bound here leaves 48 KiB beside the answer reserve, which such a list would fill within about 800 firings.
test("an hourly Timer start fired in order keeps one ledger entry, so the continuation bound never refuses it", async () => {
  const memory = hourlyPopulation(carry.answerReserve(frame) + 49_152);
  memory.deploy("d", "digest", await program(hourlyXml), 0);
  for (let index = 1; index <= 1_500; index += 1) assert.ok(started(fire(memory, index)), `firing ${String(index)}`);
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), 1);
  assert.deepEqual(fire(memory, 750, 1_500 * hourMs), { kind: "rejected", code: "timer-start-occurrence-consumed" });
});

// Listed one by one, the occurrences after one skipped date filled the population's whole ledger within its 4,107th
// firing, 5.7 hours of a cycle of five seconds, and the refusal then met every other process's Timer start.
test("a start that skipped one date and fired 5,000 later ones holds two ledger entries, and another process's Timer start is taken", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  memory.deploy("skipping", "digest", await program(hourlyXml), 0);
  memory.deploy("other", "digest", await program(hourlyXml.replace('id="Hourly"', 'id="Other"')), 0);
  let timers = memory.ingress.timers;
  for (let index = 2; index <= 5_001; index += 1) {
    timers = timerLedger.consumeTimer(timers, 1, 0, index * hourMs, (afterMs) => (Math.floor((afterMs ?? 0) / hourMs) + 1) * hourMs);
  }
  assert.equal(timerLedger.timerLedgerEntries(timers), 2, "the start and the range behind its gap");
  memory.ingress = { ...memory.ingress, timers };
  const other = { commandId: "other", deploymentId: 2, startEvent: "EveryHour", dueMs: hourMs };
  assert.ok(started(resolutionOf(memory.command("other", "timerStart", other, "other", 5_002 * hourMs))), "another process's start");
  assert.ok(started(fire(memory, 5_002)), "the start's own next date");
  assert.deepEqual(fire(memory, 2_500, 5_002 * hourMs), { kind: "rejected", code: "timer-start-occurrence-consumed" });
  assert.ok(started(fire(memory, 1, 5_002 * hourMs)), "the skipped date");
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), 2, "one entry for each of the two starts");
});

// The queue's room is momentary, so a firing it refused would lose its occurrence for good. The firing's queue entry
// gives way to the entry its occurrence adds to the ledger, so a full ingress takes it.
for (const [title, index] of [["its first date", 1], ["a date behind a gap, the most a new start adds", 2]] as const) test(`a Timer start fires ${title}, though the ingress has no byte of room`, async () => {
  const hourly = await program(hourlyXml);
  const port = binding.populationPort;
  const memory = hourlyPopulation(frame.continuationBytes);
  memory.deploy("d", "digest", hourly, 0);
  const firing = { commandId: "f", deploymentId: 1, startEvent: "EveryHour", dueMs: index * hourMs };
  const queued = population.enqueueCommand(frame, memory.ingress, "f", "timerStart", firing, "d".repeat(64), []);
  assert.ok("state" in queued);
  let state = queued.state;
  // A bound the ingress reaches exactly, an override's own digits included.
  const lowered = { ...frame, continuationBytes: frame.continuationBytes - 1 };
  const full = { ...lowered, continuationBytes: carry.restingIngressBytes(lowered, state) + carry.answerReserve(frame) };
  assert.notEqual(carry.admittedAtRest(full, state), null);
  assert.equal(carry.admittedAtRest({ ...full, continuationBytes: full.continuationBytes - 1 }, state), null);
  const answers: Record<string, import("../src/population.ts").Answer> = {
    readDeployment: { kind: "deployment", summary: (memory as unknown as { summaries: ReadonlyMap<number, Wire> }).summaries.get(1)! },
    readRegistry: { kind: "registry", records: memory.keyShards.map(keys.keyShardRecords).find((held) => held.keys.length > 0)! },
    start: { kind: "reached", outcome: { kind: "committed", instanceId: "i", intents: [] } },
    readRecord: { kind: "record", record: null },
  };
  const asked: string[] = [];
  while (state.ledger.length === memory.ingress.ledger.length) {
    const [next, action] = population.advance(port, full, state, index * hourMs);
    state = next;
    const answer = action?.kind === "writeRecord" ? { kind: "recorded", record: action.record } as const : action === null ? undefined : answers[action.kind];
    if (action === null || answer === undefined) break;
    asked.push(action.kind);
    state = population.answer(port, full, state, answer, populationCapacity.receivers);
  }
  const settled = state.ledger.at(-1);
  assert.ok(settled?.kind === "command" && started(settled.answer.resolution as JsonValue), JSON.stringify([asked, settled]));
  assert.deepEqual(state.timers, [index === 1 ? [1, 0, hourMs, 0, []] : [1, 0, null, 0, [[index * hourMs, index * hourMs]]]]);
});

/** `count` ledger entries of other deployments' starts, each fired once. */
const otherStarts = (count: number) => Array.from({ length: count }, (_, index): import("../src/population-timers.ts").TimerWatermark => [index + 2, 0, hourMs, 0, []]);

test("a firing that would add a 4,097th ledger entry is refused with the ledger's code, and one that fills a gap is not", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  memory.deploy("d", "digest", await program(hourlyXml), 0);
  // Occurrences 3 to 4,096 were consumed while 1 and 2 were not: the start's entry and one range behind its gap.
  memory.ingress = { ...memory.ingress, timers: [[1, 0, null, 0, [[3 * hourMs, 4_096 * hourMs]]], ...otherStarts(4_093)] };
  const late = 5_000 * hourMs;
  assert.ok(started(fire(memory, 4_098, late)), "the 4,096th entry is held");
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), populationCapacity.timerOccurrences);
  assert.deepEqual(fire(memory, 4_100, late), { kind: "rejected", code: population.timerLedgerCapacityCode });
  assert.ok(started(fire(memory, 4_097, late)), "the date between two ranges makes them one");
  assert.ok(started(fire(memory, 2, late)) && started(fire(memory, 1, late)));
  assert.deepEqual(memory.ingress.timers.at(-1), [1, 0, 4_098 * hourMs, 0, []]);
});

// The firings of the dates due while no Worker ran are Workflows of their own and reach the ingress in any order.
test("sixty overdue dates of one start that arrive out of order all start", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  memory.deploy("d", "digest", await program(hourlyXml), 0);
  // Every date once, since 61 is prime, and neighbours far apart, so that many gaps are open at a time.
  const order = Array.from({ length: 60 }, (_, index) => ((index + 1) * 37) % 61);
  assert.equal(new Set(order).size, 60);
  let gaps = 0;
  for (const index of order) {
    assert.ok(started(fire(memory, index, 60 * hourMs)), `date ${String(index)}`);
    gaps = Math.max(gaps, timerLedger.timerLedgerEntries(memory.ingress.timers) - 1);
  }
  assert.ok(gaps > 16, `${String(gaps)} gaps at a time`);
  assert.deepEqual(memory.ingress.timers, [[1, 0, 60 * hourMs, 0, []]]);
});

test("a date of a closed gap is refused as closed, never as consumed, and after the kernel's own refusals", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  memory.deploy("d", "digest", await program(hourlyXml), 0);
  const late = 5_000 * hourMs;
  const closed = { kind: "rejected", code: population.timerOccurrenceClosedCode };
  // Every second date starts, the first one skipped, so each of them opens a gap.
  const last = 2 * populationCapacity.timerGapsPerStart;
  for (let index = 2; index <= last; index += 2) assert.ok(started(fire(memory, index, late)), `date ${String(index)}`);
  assert.deepEqual(fire(memory, 2, late + 1), { kind: "rejected", code: "timer-start-occurrence-consumed" });
  assert.ok(started(fire(memory, last + 2, late)));
  assert.deepEqual(fire(memory, 1, late), closed, "the date the closed gap holds");
  assert.deepEqual(fire(memory, 2, late + 2), closed, "a date that started, which the ledger no longer tells apart");
  assert.deepEqual(fire(memory, 4, late + 1), { kind: "rejected", code: "timer-start-occurrence-consumed" });
  assert.deepEqual(fire(memory, 1.5, late), { kind: "rejected", code: "timer-occurrence-unknown" });
  assert.deepEqual(fire(memory, 1, 0), { kind: "rejected", code: "timer-not-due" });
  assert.ok(started(fire(memory, 3, late)), "a date of the oldest open gap");
});

/** A process a Signal *go* starts and that then waits for the Signal *stop*, so its chain stays registered. */
const signalStartXml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:signal id="Go" name="go"/><bpmn:signal id="Stop" name="stop"/>
  <bpmn:process id="Started" isExecutable="true">
    <bpmn:startEvent id="OnGo"><bpmn:signalEventDefinition signalRef="Go"/></bpmn:startEvent>
    <bpmn:sequenceFlow id="f1" sourceRef="OnGo" targetRef="Wait"/>
    <bpmn:intermediateCatchEvent id="Wait"><bpmn:signalEventDefinition signalRef="Stop"/></bpmn:intermediateCatchEvent>
    <bpmn:sequenceFlow id="f2" sourceRef="Wait" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;

const identityBound = binding.populationPort.identityBytes;

/** The command ID whose population start names an instance identity of exactly `bytes` UTF-8 bytes, at most 255. */
function commandIdFor(bytes: number): string {
  const commandId = "c".repeat(bytes - Buffer.byteLength(binding.populationPort.startedInstanceId("c".repeat(100), 1, "OnGo")) + 100);
  assert.equal(Buffer.byteLength(binding.populationPort.startedInstanceId(commandId, 1, "OnGo")), bytes);
  return commandId;
}

function broadcast(memory: ReturnType<typeof hourlyPopulation>, commandId: string) {
  const command = { kind: "broadcast", commandId, variables: [], address: { signalRef: { id: "Go", namespace: "urn:t" } } };
  return resolutionOf(memory.command(commandId, "broadcast", command, commandId, 0)) as { entries: { kind: string; code?: string }[] };
}

// OD14: the fan-out reserves the stop entry of an identity at the deployment's bound, so no identity it names may be
// longer, a started one included.
test("a population start naming an identity past its deployment's bound is recorded failed with the identity code, one at it starts", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const wide = await program(signalStartXml);
  const signalled = { ...wide, options: { ...wide.options, bounds: { ...wide.options.bounds, instanceIdentityBytes: 200 } } };
  memory.deploy("d", "digest", signalled, 0);
  const bound = identityBound(signalled);
  assert.equal(broadcast(memory, commandIdFor(bound)).entries[0]?.kind, "started");
  const past = broadcast(memory, commandIdFor(bound + 1)).entries[0];
  assert.deepEqual([past?.kind, past?.code], ["failed", population.instanceIdentityBoundCode]);
});

test("a chain registering an identity past its deployment's bound is refused with the identity code, one at it registers", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const signalled = await program(signalStartXml);
  memory.deploy("d", "digest", signalled, 0);
  const bound = identityBound(signalled);
  const startAs = (instanceId: string) => {
    const step = kernelPort.step(signalled, null, kernelPort.decodeStimulus({ kind: "start", commandId: instanceId, instanceId, startEvent: "OnGo", variables: [] }).input);
    if (!step.committed) throw new Error(`the start did not commit: ${step.code}`);
    memory.committed(instanceId, 1, signalled, step.state, instanceId);
  };
  startAs("x".repeat(bound));
  assert.equal(memory.halts.get("x".repeat(bound)), undefined);
  assert.equal(registrations.registeredChains(memory.ingress), 1);
  startAs("é".repeat(Math.ceil((bound + 1) / 2)));
  assert.equal(memory.halts.get("é".repeat(Math.ceil((bound + 1) / 2))), population.instanceIdentityBoundCode);
  assert.equal(registrations.registeredChains(memory.ingress), 1, "the refused chain holds no registration");
});

test("the fan-out's stop reserve is the entry of an identity at the deployments' bound and an identifier at a program's, however short the registered ones, beside its lost deployments", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const signalled = await program(signalStartXml);
  memory.deploy("d", "digest", signalled, 0);
  const identifiers = Math.max(binding.populationPort.identifierBytes(signalled), chainCapacity.elementIdentifierBytes + 2);
  // Escaping makes a control character six bytes of canonical JSON: the most UTF-8 bytes of identity can take.
  const stop = binding.populationPort.stopEntryBytes(6 * identityBound(signalled) + 2, identifiers);
  // A cascade learns of a lost deployment after any of its entries, so the room for both is kept from its first one on.
  const lost = canonicalBytes({ lostDeployments: { count: Number.MAX_SAFE_INTEGER, first: Number.MAX_SAFE_INTEGER } }) - canonicalBytes({}) + 1;
  assert.deepEqual(answer.fanOutBounds(binding.populationPort, memory.ingress), { identityBytes: identityBound(signalled), stopBytes: stop + lost });
});

/** A process `id` that starts and ends at once. */
const plainXml = (id: string) => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:process id="${id}" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;

// The ingress holds the current deployments' ordinals, never their summaries, so versions of a few keys reach the count;
// every deployment's summary lives in its deployment Workflow.
test("the 4,097th deployment of a population is refused with the deployment count's code, whatever room is left", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const programs = [await program(plainXml("Orders")), await program(plainXml("Invoices"))];
  for (let index = 0; index < populationCapacity.deployments; index += 1) {
    const answer = memory.deploy(`r${String(index)}`, "d", programs[index % 2]!, index);
    assert.ok("deploymentId" in answer, `deployment ${String(index + 1)}: ${JSON.stringify(answer)}`);
  }
  assert.ok(carry.admittedAtRest(frame, memory.ingress) !== null, "the ingress has room left");
  assert.deepEqual(memory.deploy("over", "d", programs[0]!, populationCapacity.deployments), { refused: registrations.deploymentCapacityCode });
  assert.deepEqual(memory.requested("r0"), {
    deploymentRequestId: "r0", digest: "d", answer: { deploymentId: 1, versions: [["Orders", 1]], deployedAtMs: 0 },
  }, "the first request answers again, with the digest it registered");
});

/**
 * The process of a distinct key of `length` characters for each index (`plainXml`), read once and keyed by
 * substitution: reading thousands of models would cost the witness more than the ingress does.
 */
async function keyedPrograms(length: number, xml = plainXml): Promise<(index: number) => Program> {
  const placeholder = "K".repeat(length);
  const wire = await programWire(xml(placeholder));
  return (index) => kernelPort.decodeProgram(JSON.parse(wire.replaceAll(placeholder, `P${String(index).padStart(length - 1, "0")}`)) as JsonValue);
}

/** `memory` with 4,096 deployments of distinct keys of `length` characters, each answered with its ordinal. */
async function distinctKeys(length: number, memory = hourlyPopulation(frame.continuationBytes)) {
  const keyed = await keyedPrograms(length);
  for (let index = 0; index < populationCapacity.deployments; index += 1) {
    const answer = memory.deploy(`r${String(index)}`, "d", keyed(index), index);
    assert.ok("deploymentId" in answer, `deployment ${String(index + 1)}: ${JSON.stringify(answer)}`);
  }
  return { memory, keyed };
}

// The ingress keeps the current deployments' ordinals and the registry's readings, never a key: the key shards hold each
// key's record, so neither the number of distinct keys nor their length reaches the continuation bound.
test("4,096 deployments of distinct 36- and 255-character keys reach the deployment count's code, never the continuation bound", async () => {
  const resting: number[] = [];
  // 36 characters is a UUID's text; 255 is the width of CIB's `ACT_RE_PROCDEF.KEY_` column.
  for (const length of [36, 255]) {
    const { memory, keyed } = await distinctKeys(length);
    assert.ok(carry.admittedAtRest(frame, memory.ingress) !== null, "the ingress has room left");
    assert.deepEqual(memory.deploy("over", "d", keyed(populationCapacity.deployments), populationCapacity.deployments),
      { refused: registrations.deploymentCapacityCode });
    assert.equal(memory.ingress.currentIds.length, populationCapacity.deployments);
    assert.ok(memory.keyShards.every((shard) => shard.bytes <= keys.keyShardCapacity.bytes));
    resting.push(carry.restingIngressBytes(frame, memory.ingress));
  }
  assert.equal(resting[0], resting[1], "the ingress at rest is the same whatever the keys' length");
});

/** A process of key `id` a Message named `name` starts. */
const messageStartXml = (id: string, name: string) => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:message id="M" name="${name}"/>
  <bpmn:process id="${id}" isExecutable="true">
    <bpmn:startEvent id="S"><bpmn:messageEventDefinition messageRef="M"/></bpmn:startEvent>
    <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;

// The records a deployment leaves grow with its request identifier, its digest, its process keys and its Message start
// names, so each has a bound of its own, measured in UTF-8 bytes; a request past one takes no ordinal and records nothing.
test("a deployment request past an identifier's byte bound is refused with that bound's code before it takes an ordinal", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const twoByte = (bytes: number) => "\u00e9".repeat(Math.floor(bytes / 2)) + "x".repeat(bytes % 2);
  const plain = await program(plainXml("Orders"));
  const named = async (bytes: number) => program(messageStartXml("Orders", twoByte(bytes)));
  const longKey = await keyedPrograms(populationCapacity.processKeyBytes + 1);
  assert.deepEqual(memory.deploy(twoByte(populationCapacity.deploymentRequestIdBytes + 1), "d", plain, 0),
    { refused: registrations.deploymentRequestIdBoundCode });
  assert.deepEqual(memory.deploy("r", "d".repeat(populationCapacity.deploymentDigestBytes + 1), plain, 0),
    { refused: registrations.deploymentDigestBoundCode });
  assert.deepEqual(memory.deploy("r", "d", longKey(0), 0), { refused: registrations.processKeyBoundCode });
  assert.deepEqual(memory.deploy("r", "d", await named(populationCapacity.messageStartNameBytes + 1), 0),
    { refused: registrations.messageStartNameBoundCode });
  assert.equal(memory.ingress.deployments, 0, "no refusal took an ordinal");
  assert.equal(memory.requested("r"), null, "no refusal recorded an answer");
  const atBound = await keyedPrograms(populationCapacity.processKeyBytes);
  assert.ok("deploymentId" in memory.deploy(twoByte(populationCapacity.deploymentRequestIdBytes), "d".repeat(populationCapacity.deploymentDigestBytes),
    atBound(0), 0));
  assert.ok("deploymentId" in memory.deploy("n", "d", await named(populationCapacity.messageStartNameBytes), 0));
});

/**
 * Definitions of `keys` processes, each of key `id` with a two-digit suffix, the root's `00`, whose root `names` Message
 * starts subscribe `name` with a one-digit suffix: the shape whose key and name counts a deployment bounds.
 */
const wideXml = (keys: number, names: number) => (id: string, name = "order") => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
${Array.from({ length: names }, (_, index) => `  <bpmn:message id="M${String(index)}" name="${name}${String(index)}"/>`).join("\n")}
  <bpmn:process id="${id}00" isExecutable="true">
${Array.from({ length: names }, (_, index) => `    <bpmn:startEvent id="S${String(index)}"><bpmn:messageEventDefinition messageRef="M${String(index)}"/></bpmn:startEvent>
    <bpmn:sequenceFlow id="f${String(index)}" sourceRef="S${String(index)}" targetRef="E${String(index)}"/><bpmn:endEvent id="E${String(index)}"/>`).join("\n")}
  </bpmn:process>
${Array.from({ length: keys - 1 }, (_, index) => `  <bpmn:process id="${id}${String(index + 1).padStart(2, "0")}" isExecutable="true">
    <bpmn:startEvent id="T${String(index)}"/><bpmn:sequenceFlow id="g${String(index)}" sourceRef="T${String(index)}" targetRef="F${String(index)}"/><bpmn:endEvent id="F${String(index)}"/>
  </bpmn:process>`).join("\n")}
</bpmn:definitions>`;

// The records a deployment leaves grow with its process keys and its root Message start names, so each count has a
// bound of its own (CIB-LIM-0141); a request past one takes no ordinal and records nothing.
test("a deployment of more process keys or root Message starts than its bound is refused with that bound's code", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const { deploymentKeys, deploymentMessageStarts } = populationCapacity;
  assert.deepEqual(memory.deploy("r", "d", await program(wideXml(deploymentKeys + 1, 1)("Orders")), 0),
    { refused: registrations.deploymentKeysBoundCode });
  assert.deepEqual(memory.deploy("r", "d", await program(wideXml(1, deploymentMessageStarts + 1)("Orders")), 0),
    { refused: registrations.deploymentMessageStartsBoundCode });
  assert.equal(memory.ingress.deployments, 0, "no refusal took an ordinal");
  assert.equal(memory.requested("r"), null, "no refusal recorded an answer");
  const answer = memory.deploy("r", "d", await program(wideXml(deploymentKeys, deploymentMessageStarts)("Orders")), 0);
  assert.ok("deploymentId" in answer && answer.versions.length === deploymentKeys, JSON.stringify(answer));
});

// Where names do not address (the standards profile) any number of keys may subscribe one name; the name's record lists
// them all, so the count is bounded: the deployment that would add one key too many is refused, taking no ordinal.
test("a deployment that would make a Message start name's subscribers pass their bound is refused with that bound's code", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  const subscriber = wideXml(1, 1);
  for (let index = 0; index < populationCapacity.messageStartSubscribers; index += 1) {
    const answer = memory.deploy(`r${String(index)}`, "d", await program(subscriber(`K${String(index)}`)), 0);
    assert.ok("deploymentId" in answer, `deployment ${String(index + 1)}: ${JSON.stringify(answer)}`);
  }
  const deployments = memory.ingress.deployments;
  assert.deepEqual(memory.deploy("over", "d", await program(subscriber("Over")), 0),
    { refused: registrations.messageStartSubscribersBoundCode });
  assert.equal(memory.ingress.deployments, deployments, "the refusal took no ordinal");
  assert.ok("deploymentId" in memory.deploy("again", "d", await program(subscriber("K0")), 0), "a subscribed key deploys again");
});

// One arithmetic sizes the key shards: a deployment at every bound leaves 16 key records of 255-byte keys, the root's
// listing 4 names of 255 bytes, 4 name records and its request's record of a 255-byte identifier, a 64-byte digest and
// 16 versions (CIB-LIM-0141). Their spread over the shards is statistical, so the witness's identifiers are as a caller's.
test("4,096 deployments at every key, name and identifier bound reach the deployment count's code, never a key shard's", async () => {
  const keyHole = "K".repeat(populationCapacity.processKeyBytes - 2);
  const nameHole = "N".repeat(populationCapacity.messageStartNameBytes - 1);
  const xml = wideXml(populationCapacity.deploymentKeys, populationCapacity.deploymentMessageStarts)(keyHole, nameHole);
  const wire = await programWire(xml);
  const widest = (index: number) => kernelPort.decodeProgram(JSON.parse(wire
    .replaceAll(keyHole, `P${String(index).padStart(keyHole.length - 1, "0")}`)
    .replaceAll(nameHole, `Q${String(index).padStart(nameHole.length - 1, "0")}`)) as JsonValue);
  const request = (index: number) => `r${String(index).padStart(populationCapacity.deploymentRequestIdBytes - 1, "0")}`;
  const digest = "d".repeat(populationCapacity.deploymentDigestBytes);
  const memory = hourlyPopulation(frame.continuationBytes);
  for (let index = 0; index < populationCapacity.deployments; index += 1) {
    const answer = memory.deploy(request(index), digest, widest(index), index);
    assert.ok("deploymentId" in answer, `deployment ${String(index + 1)}: ${JSON.stringify(answer).slice(0, 200)}`);
  }
  assert.deepEqual(memory.deploy(request(-1), digest, widest(-1), 0), { refused: registrations.deploymentCapacityCode });
  const fullest = Math.max(...memory.keyShards.map((shard) => shard.bytes));
  assert.ok(fullest <= keys.keyShardCapacity.bytes, `the fullest key shard holds ${String(fullest)} bytes`);
  const first = memory.requested(request(0))?.answer;
  assert.ok(first !== undefined && "deploymentId" in first && first.deploymentId === 1, "the first request's record answers it again");
});

/** A process of key `id` an hourly cycle starts at a start event of 255 characters, the longest the witness names. */
const longStart = `S${"t".repeat(254)}`;
const hourlyKeyedXml = (id: string) => hourlyXml.replace('id="Hourly"', `id="${id}"`).replaceAll("EveryHour", longStart);

// The ledger's entries are numbers, never the start's identifier, so 4,096 starts of 255-character identifiers fill the
// ledger's count long before the continuation bound; when entries held the identifier, the 798th firing was refused with
// the continuation code. Every 256th deployment's start fires through the driver and the others' entries are planted as
// those firings leave them, since each firing measures the whole ingress and 4,096 of them took 90 s (2026-12-09).
test("4,096 Timer ledger entries of 255-character start identifiers reach the ledger's code, never the continuation bound", async () => {
  const keyed = await keyedPrograms(36, hourlyKeyedXml);
  const memory = hourlyPopulation(frame.continuationBytes);
  const fire = (deploymentId: number, dueMs: number) => {
    const firing = { commandId: `fire-${String(deploymentId)}-${String(dueMs)}`, deploymentId, startEvent: longStart, dueMs };
    return resolutionOf(memory.command(firing.commandId, "timerStart", firing, firing.commandId, dueMs));
  };
  for (let index = 0; index < populationCapacity.deployments; index += 1) {
    // Every deployment at 0, so each cycle's occurrences fall on the hours.
    const answer = memory.deploy(`r${String(index)}`, "d", keyed(index), 0);
    assert.ok("deploymentId" in answer, `deployment ${String(index + 1)}: ${JSON.stringify(answer)}`);
    if (index % 256 === 0) {
      assert.ok(started(fire(answer.deploymentId, hourMs)), `firing ${String(answer.deploymentId)}`);
      assert.deepEqual(memory.ingress.timers.at(-1), [answer.deploymentId, 0, hourMs, 0, []], "a fired start's entry holds numbers only");
    } else {
      memory.ingress = { ...memory.ingress, timers: [...memory.ingress.timers, [answer.deploymentId, 0, hourMs, 0, []]] };
    }
  }
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), populationCapacity.timerOccurrences);
  assert.ok(carry.admittedAtRest(frame, memory.ingress) !== null, "the ingress has room left");
  // The third occurrence before the second would add a range, a 4,097th entry.
  assert.deepEqual(fire(1, 3 * hourMs), { kind: "rejected", code: population.timerLedgerCapacityCode });
});

// What the ingress holds at rest between commands is numbers and counts its capacity rows bound, so no input within the
// declared bounds fills it: only queued commands and emits, which settle, take the room an admission measures. Each
// figure is its widest: ordinals, tickets and instants at the largest safe integer, a start's position below 100,000,
// since a program within the program bound holds fewer start events, and the Timer start ledger full of starts alone or of
// starts with the most gaps, whichever is wider. So an ingress's continuation refusal ends by itself (`passingRefuser`):
// without a queue it takes the largest command.
test("the ingress's widest state at rest between commands leaves room for an admission beside the answer reserve", () => {
  const widest = Number.MAX_SAFE_INTEGER;
  const deployments = populationCapacity.deployments;
  const ordinals = Array.from({ length: deployments }, (_, index) => deployments - index);
  const ledgerOf = (gaps: number) => Array.from({ length: Math.ceil(populationCapacity.timerOccurrences / (1 + gaps)) },
    (): import("../src/population-timers.ts").TimerWatermark =>
      [deployments, 99_999, widest, 1, Array.from({ length: gaps }, () => [widest, widest] as const)]);
  const [widestTimers] = [ledgerOf(0), ledgerOf(populationCapacity.timerGapsPerStart)].sort((left, right) => canonicalBytes(right) - canonicalBytes(left));
  const state = {
    ...population.emptyIngress, ordinal: widest, deployments, refused: ordinals.slice(0, deployments / 2), currentIds: ordinals.slice(deployments / 2),
    readings: binding.populationPort.readingsOf({ counts: [], current: [], readings: ["modeledKey", "apiCriteria"] }),
    identityBytes: widest, identifierBytes: widest, tickets: widest,
    timers: widestTimers,
  } as import("../src/population.ts").IngressState<Wire>;
  const room = frame.continuationBytes - carry.answerReserve(frame) - carry.restingIngressBytes(frame, state);
  // The largest command under the longest identifier the default bound admits, which its queue entry repeats beside it.
  const shell = { kind: "broadcast", commandId: "c".repeat(1_024), variables: "" };
  const largest = { ...shell, variables: "v".repeat(chainCapacity.stimulusBytes - JSON.stringify(shell).length) };
  const taken = (margin: number) =>
    "state" in population.enqueueCommand({ ...frame, continuationBytes: frame.continuationBytes - margin }, state, shell.commandId, "broadcast", largest, "d".repeat(64), []);
  // Measured 2026-12-31: 68,311 bytes of room, 1,577 more than the largest command's entry.
  assert.ok(taken(restingMargin), `${String(room)} bytes of room at rest leave the largest command less than ${String(restingMargin)} to spare. Whatever was added to what the ingress ` +
    "holds back at rest took them: give it a smaller bound, or room from another part of that state (`noticeBytes` in signal-notices.ts, the counts of `registeredAtMost`, the Timer start " +
    "ledger). Below the entry itself, a full population refuses that command for good; so this margin is lowered only by a decision, never to pass.");
});

/** What the largest command leaves free in an ingress at its widest, for whatever the state at rest has to hold later. */
const restingMargin = 1_024;

test("a key shard whose records would pass its room refuses the deployment with its own code before it takes an ordinal", async () => {
  // Every record planted in one shard, as a skewed spread would put them.
  const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers,
    heldChains(new Map<string, PopulationChain<Program, State>>()), frame, undefined, undefined, () => 0);
  const keyed = await keyedPrograms(255);
  let index = 0;
  let refused: unknown = null;
  for (; refused === null && index < populationCapacity.deployments; index += 1) {
    const answer = memory.deploy(`r${String(index)}`, "d", keyed(index), index);
    if (!("deploymentId" in answer)) refused = answer;
  }
  assert.deepEqual(refused, { refused: keys.registryKeysFullCode });
  // Each deployment leaves its key's record and its request's record, about 700 bytes together.
  assert.ok(index > 200, `${String(index)} deployments of 255-character keys filled one shard`);
  assert.equal(memory.ingress.deployments, index - 1, "the refusal took no ordinal");
  assert.ok(memory.keyShards[0]!.bytes <= keys.keyShardCapacity.bytes);
  assert.ok("deploymentId" in memory.deploy("again", "d", keyed(0), index), "a new version of a held key still fits");
});
