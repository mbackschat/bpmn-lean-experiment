/**
 * The capacity table on the memory host, which judges candidates exactly as the Workflow does (`chain-candidate.ts`):
 * each enforced byte or count bound with an input that fits it exactly and one a single byte or unit past it, and the
 * realistic sixteen-body parallel Multi-Instance journey fitting every bound. Every overflow commits, publishes and
 * starts nothing: the state, the host view (its open waits, so its effects and Timers) and the publication stay as they
 * were. A knob that adds one ASCII character to a value the state holds once moves a measure by exactly one byte, so
 * the largest admitted knob is the exact fit wherever a bound is not directly observable.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { cascadeInstanceId } from "@bpmn-lean/kernel";

import type { HostConfig } from "../src/protocol.ts";
import type { JsonValue } from "../src/port.ts";
import type { MemoryProcessHost } from "../src/memory-host.ts";
import type { PopulationHost } from "../src/process-port.ts";
import * as fx from "./fixtures/capacity-journey.ts";
import { effectOf, firesAt } from "./fixtures/host-views.ts";
import { asyncBefore, flows, model, service, user } from "./fixtures/service-tasks.ts";
import { firstDisagreement } from "./large-values.ts";

const { createMemoryProcessHost } = await import(new URL("../dist/memory-host.js", import.meta.url).href) as
  typeof import("../src/memory-host.ts");
const { Scheduling } = await import(new URL("../dist/protocol.js", import.meta.url).href) as typeof import("../src/protocol.ts");
const { canonicalBytes, chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as
  typeof import("../src/capacity.ts");
const { ChainState } = await import(new URL("../dist/process-port.js", import.meta.url).href) as
  typeof import("../src/process-port.ts");
const { NotTakenError } = await import(new URL("../dist/not-taken.js", import.meta.url).href) as typeof import("../src/not-taken.ts");
const { processInstanceWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const codec = await import(new URL("../dist/wire-codec.js", import.meta.url).href) as typeof import("../src/wire-codec.ts");
const { planHost } = await import(new URL("../dist/host-machine.js", import.meta.url).href) as typeof import("../src/host-machine.ts");

const durable: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
const external: HostConfig = { scheduling: Scheduling.External, historyEventBudget: null };
const workflowId = "W";

/** The state pad's variable count: each holds at most 15,000 characters, and a fixed count keeps one byte per character. */
const padVariableCount = 4;

const fresh = (populationContinuationBytes?: number) =>
  createMemoryProcessHost({ taskQueue: "capacity", now: () => 5_000, ...populationContinuationBytes === undefined ? {} : { populationContinuationBytes } });

/** Every stimulus through the host's route for it, the first as the start; each must commit. */
async function drive(host: MemoryProcessHost, program: JsonValue, config: HostConfig, inputs: readonly JsonValue[]): Promise<void> {
  for (const [index, stimulus] of inputs.entries()) {
    const result = await submit(host, program, config, stimulus, index === 0);
    assert.equal(result.outcome, "committed", `input ${String(index + 1)}: ${JSON.stringify(result)}`);
  }
}

function submit(host: MemoryProcessHost, program: JsonValue, config: HostConfig, stimulus: JsonValue, first: boolean) {
  const kind = (stimulus as { readonly kind: string }).kind;
  if (first) return host.start({ workflowId, program, config, start: stimulus });
  return kind === "effectResult" ? host.arrive(workflowId, stimulus) : host.command(workflowId, stimulus);
}

/** What an overflow must leave as it was: the committed state, the host view and the whole retained publication. */
async function observed(host: MemoryProcessHost): Promise<JsonValue> {
  return { state: await host.state(workflowId), view: await host.hostView(workflowId), page: await host.publication(workflowId, 0) } as unknown as JsonValue;
}

/** Commits `fits` and refuses `over` with `code` from the same committed state, which `over` leaves untouched. */
async function pair(setup: () => Promise<Readonly<{ host: MemoryProcessHost; program: JsonValue; config: HostConfig }>>,
  fits: JsonValue, over: JsonValue, code: string, outcome = "rejected"): Promise<MemoryProcessHost> {
  const fitting = await setup();
  const fitted = await submit(fitting.host, fitting.program, fitting.config, fits, false);
  assert.equal(fitted.outcome, "committed", JSON.stringify(fitted));
  const overflowing = await setup();
  const before = await observed(overflowing.host);
  const refused = await submit(overflowing.host, overflowing.program, overflowing.config, over, false);
  assert.equal(refused.outcome, outcome);
  assert.equal(refused.code, code);
  const after = await observed(overflowing.host);
  assert.equal(firstDisagreement((after as { state: JsonValue }).state, (before as { state: JsonValue }).state), null, "no commit");
  assert.equal(firstDisagreement((after as { page: JsonValue }).page, (before as { page: JsonValue }).page), null, "no publication");
  assert.equal(firstDisagreement(((after as { view: { view: JsonValue } }).view).view, ((before as { view: { view: JsonValue } }).view).view), null,
    "no effect or Timer");
  return fitting.host;
}

test("the realistic sixteen-body parallel journey fits every bound, with sixteen effects pending at once", async () => {
  const program = await fx.scenarioProgram(fx.parallelModel);
  const journey = fx.realisticJourney();
  const host = fresh();
  await drive(host, program, durable, [journey.start, ...journey.commercial, ...journey.compliance]);
  const snapshot = await host.hostView(workflowId);
  assert.equal(snapshot.view?.openWaits.filter((wait) => effectOf(wait) !== undefined).length, 16);
  const encoded = await host.state(workflowId);
  const peak = canonicalBytes(encoded);
  // The 240,000-byte floor is the journey's volume, which the codec's interning no longer writes: the state as the
  // kernel holds it (every interned String expanded) keeps it, and the peak the Workflow bounds is the interned form.
  const volume = canonicalBytes(codec.expandStrings(encoded as JsonValue));
  assert.ok(volume > 240_000, `journey volume ${String(volume)}`);
  assert.ok(peak < volume && peak <= chainCapacity.stateBytes, `peak state ${String(peak)}`);
  for (const result of journey.results) assert.equal((await host.arrive(workflowId, result)).outcome, "committed");
  assert.equal((await host.command(workflowId, journey.publish)).outcome, "committed");
  assert.equal((await host.hostView(workflowId)).view?.status, "completed");
});

test("committed state: exactly 256 KiB commits, one byte more refuses the sixteenth Compliance completion", async () => {
  const program = await fx.scenarioProgram(fx.parallelModel);
  const journey = (knob: number) => fx.realisticJourney(fx.padVariables("pad", knob, padVariableCount));
  const before = async (knob: number) => {
    const host = fresh();
    const phases = journey(knob);
    await drive(host, program, durable, [phases.start, ...phases.commercial, ...phases.compliance.slice(0, 15)]);
    return { host, program, config: durable };
  };
  const knob = await fx.exactly(chainCapacity.stateBytes, async (candidate) => {
    const { host } = await before(candidate);
    assert.equal((await host.command(workflowId, journey(candidate).compliance[15]!)).outcome, "committed");
    return canonicalBytes(await host.state(workflowId));
  }, 0);
  const fitting = await before(knob);
  assert.equal((await fitting.host.command(workflowId, journey(knob).compliance[15]!)).outcome, "committed");
  const over = await before(knob + 1);
  const unchanged = await observed(over.host);
  assert.deepEqual(await over.host.command(workflowId, journey(knob + 1).compliance[15]!),
    { outcome: "rejected", code: "host.capacity.state", revision: null });
  assert.equal(firstDisagreement(await observed(over.host), unchanged), null, "no commit, publication, effect or Timer");
});

/** What an input published, batch by batch, its two batches of one place together. */
async function published(host: MemoryProcessHost): Promise<readonly { readonly bytes: number; readonly transitions: number }[]> {
  const pairs: { bytes: number; transitions: number }[] = [];
  for (let through = 0; ;) {
    const page = await host.publication(workflowId, through);
    assert.ok(page.kind === "available");
    pairs.push(...page.execution.map((batch, index) =>
      ({ bytes: canonicalBytes(batch) + canonicalBytes(page.occurrences[index]), transitions: batch.transitions.length })));
    const last = page.execution.at(-1);
    if (last === undefined || (through = last.throughRevision) === page.headRevision) return pairs;
  }
}
const sum = (pairs: Awaited<ReturnType<typeof published>>): number => pairs.reduce((all, { bytes }) => all + bytes, 0);

test("publication: an input publishing exactly 160 KiB in all commits, one byte more is refused before it is published", async () => {
  const program = await fx.scenarioProgram(fx.automaticLoopModel);
  // The start runs the automatic loop 126 times in one closure. Its command identifier, twice in each pair of batches, brings
  // it near the bound, and its business key, once in the root instance's record (S13), up to it one byte a character.
  const start = (commandPad: number, keyPad: number): JsonValue => ({
    kind: "start", commandId: `s${"c".repeat(commandPad)}`, instanceId: "I", businessKey: "k".repeat(keyPad),
    variables: [{ name: "limit", value: fx.int(126) }, { name: "n", value: fx.int(0) }],
  });
  const started = async (stimulus: JsonValue): Promise<number> => {
    const host = fresh();
    assert.equal((await host.start({ workflowId, program, config: external, start: stimulus })).outcome, "committed");
    const pairs = await published(host);
    assert.equal(pairs.length, 3);
    assert.ok(pairs.every(({ bytes }) => bytes <= chainCapacity.publicationBatchBytes));
    return sum(pairs);
  };
  const base = await started(start(0, 0));
  assert.equal(await started(start(0, 1)) - base, 1, "the business key is published once");
  assert.equal(await started(start(1, 0)) - base, 6, "the command identifier is published twice in each pair");
  const missing = chainCapacity.inputPublicationBytes - base;
  const sized = (extra: number): JsonValue => start(Math.floor((missing - 6) / 6), missing % 6 + 6 + extra);
  assert.equal(await started(sized(0)), chainCapacity.inputPublicationBytes, "exact fit");
  const host = fresh();
  assert.deepEqual(await host.start({ workflowId, program, config: external, start: sized(1) }),
    { outcome: "rejected", code: "host.capacity.publicationBatch", revision: null });
  assert.equal(await host.observation(workflowId), null, "nothing committed");
  assert.deepEqual(await host.publication(workflowId, 0), { kind: "available", headRevision: 0, execution: [], occurrences: [] });
});

/** `body`, `count` times by `isSequential` or at once, then a User Task. */
const repeated = (count: number, isSequential: boolean, body: (loop: string) => string): Promise<JsonValue> =>
  model(body(`<bpmn:multiInstanceLoopCharacteristics isSequential="${String(isSequential)}"><bpmn:loopCardinality>${String(count)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`),
    user("UserTask_Then"), flows(["Start", "Activity_Lines"], ["Activity_Lines", "UserTask_Then"], ["UserTask_Then", "End"]));
/** An order whose lines are checked, priced and booked without a wait. */
const order = (lines: number): Promise<JsonValue> => repeated(lines, true, (loop) => `<bpmn:subProcess id="Activity_Lines">${loop}<bpmn:startEvent id="Line_Start"/>
  <bpmn:manualTask id="Activity_Check"/><bpmn:manualTask id="Activity_Price"/><bpmn:manualTask id="Activity_Book"/><bpmn:endEvent id="Line_End"/>
  <bpmn:sequenceFlow id="L0" sourceRef="Line_Start" targetRef="Activity_Check"/><bpmn:sequenceFlow id="L1" sourceRef="Activity_Check" targetRef="Activity_Price"/>
  <bpmn:sequenceFlow id="L2" sourceRef="Activity_Price" targetRef="Activity_Book"/><bpmn:sequenceFlow id="L3" sourceRef="Activity_Book" targetRef="Line_End"/></bpmn:subProcess>`);
/** One User Task for `count` people at once. */
const vote = (count: number): Promise<JsonValue> => repeated(count, false, (loop) => `<bpmn:userTask id="Activity_Lines">${loop}</bpmn:userTask>`);

for (const { what, program, onePair, most, pairs, code } of [
  { what: "an order of lines that take three automatic steps each", program: order, onePair: 16, most: 42, pairs: 3, code: "host.capacity.publicationBatch" },
  // The open tasks fill the state before their publication is too long.
  { what: "one task for many people", program: vote, onePair: 148, most: 268, pairs: 2, code: "host.capacity.state" },
]) {
  test(`publication: ${what} starts in one step with ${String(most)}, though one pair of batches holds ${String(onePair)}, and is refused with one more`, async () => {
    const started = async (count: number) => {
      const host = fresh();
      const start = { kind: "start", commandId: "11111111-0000-4000-8000-000000000000", instanceId: "00000000-0000-4000-8000-000000000000", variables: [] };
      return { host, result: await host.start({ workflowId, program: await program(count), config: durable, start }) };
    };
    for (const [count, taken] of [[onePair, 1], [onePair + 1, 2], [most, pairs]] as const) {
      const { host, result } = await started(count);
      assert.equal(result.outcome, "committed");
      assert.equal((await published(host)).length, taken, String(count));
    }
    const { host, result } = await started(most + 1);
    assert.deepEqual(result, { outcome: "rejected", code, revision: null });
    assert.equal(await host.observation(workflowId), null);
  });
}

/** The arming model after `armed` completions of *Arm*, each having left one open wait of `wait`'s kind. */
async function armed(wait: "timer" | "effect" | "job", count: number): Promise<MemoryProcessHost> {
  const program = await fx.cibProgram(fx.armingModel(wait));
  const host = fresh();
  await drive(host, program, durable, [{ kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] },
    ...Array.from({ length: count }, (_, index) => arm(index + 1))]);
  return host;
}

const arm = (activation: number): JsonValue => fx.completeTask(`arm-${String(activation)}`, "Arm", activation);

for (const { characters, open, bytes } of [{ characters: 36, open: 437, bytes: 71_000 }, { characters: 1_024, open: 435, bytes: 500_000 }]) {
  test(`publication: an instance with an identifier of ${String(characters)} characters that opened as many User Tasks as its state holds is cancelled`, async () => {
    const instanceId = "0".repeat(characters);
    const program = await model(user("UserTask_More"), user("UserTask_Wait"), '<bpmn:parallelGateway id="Fork"/>',
      flows(["Start", "UserTask_More"], ["UserTask_More", "Fork"], ["Fork", "UserTask_Wait"], ["Fork", "UserTask_More"], ["UserTask_Wait", "End"]));
    const host = fresh();
    await drive(host, program, durable, [{ kind: "start", commandId: "start", instanceId, variables: [] }]);
    // One task is open after the start, and each completion of it leaves one more.
    let [refused, tasks] = [null as string | null, 0];
    for (let activation = 1; refused === null; activation += 1) {
      const { outcome, code } = await host.command(workflowId, { kind: "command", commandId: `more-${String(activation)}`,
        occurrence: { processInstanceId: instanceId, elementId: "UserTask_More", activation }, action: { kind: "completeUserTask", values: [] } });
      if (outcome === "committed") tasks = activation + 1;
      else refused = code;
    }
    assert.deepEqual([refused, tasks], ["host.capacity.state", open]);
    const { revision } = await host.hostView(workflowId);
    const cancelled = await host.command(workflowId, { kind: "cancelInstance", commandId: "11111111-0000-4000-8000-000000000000", processInstanceId: instanceId, externallyTerminated: true });
    assert.equal(cancelled.outcome, "committed");
    assert.equal((await host.hostView(workflowId)).view?.status, "cancelled");
    let [through, ended, largest] = [revision, 0, 0];
    while (through < cancelled.revision!) {
      const page = await host.publication(workflowId, through);
      assert.ok(page.kind === "available" && page.execution.length > 0);
      through = page.execution.at(-1)!.throughRevision;
      ended += page.occurrences.flatMap(({ transitions }) => transitions.flatMap((step) => step.ended)).filter(({ terminal }) => terminal === "cancelled").length;
      largest = Math.max(largest, canonicalBytes(page));
    }
    assert.equal(ended, open, "the publication names each of them");
    assert.ok(largest > 0.95 * bytes && largest < 1.05 * bytes, String(largest));
  });
}

test("publication batch: a Terminate End Event that would end more open User Tasks than one batch names is refused, and the instance is still cancelled", async () => {
  const instanceId = "00000000-0000-4000-8000-000000000000";
  const program = await model(user("UserTask_More"), user("UserTask_Wait"), user("UserTask_Last"),
    '<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Fork"/><bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent>',
    flows(["Start", "Split"], ["Split", "UserTask_Last"], ["Split", "UserTask_More"], ["UserTask_More", "Fork"], ["Fork", "UserTask_Wait"],
      ["Fork", "UserTask_More"], ["UserTask_Wait", "End"], ["UserTask_Last", "Stop"]));
  const completing = (elementId: string, activation: number): JsonValue => ({ kind: "command", commandId: `${elementId}-${String(activation)}`,
    occurrence: { processInstanceId: instanceId, elementId, activation }, action: { kind: "completeUserTask", values: [] } });
  const host = fresh();
  // Two tasks are open after the start, and each completion of `UserTask_More` leaves one more.
  await drive(host, program, durable, [{ kind: "start", commandId: "start", instanceId, variables: [] },
    ...Array.from({ length: 429 }, (_, index) => completing("UserTask_More", index + 1))]);
  assert.equal((await host.hostView(workflowId)).view?.openWaits.length, 431);
  const before = await observed(host);
  assert.deepEqual(await host.command(workflowId, completing("UserTask_Last", 1)),
    { outcome: "rejected", code: "host.capacity.publicationBatch", revision: null });
  assert.equal(firstDisagreement(await observed(host), before), null);
  const cancelling = { kind: "cancelInstance", commandId: "11111111-0000-4000-8000-000000000000", processInstanceId: instanceId, externallyTerminated: true };
  assert.equal((await host.command(workflowId, cancelling)).outcome, "committed");
  assert.equal((await host.hostView(workflowId)).view?.status, "cancelled");
});

test("committed state: an instance that a loop of compensable work filled, so that no completion commits any more, is still cancelled", async (context) => {
  const program = await model(`<bpmn:subProcess id="Trip"><bpmn:startEvent id="Begin"/><bpmn:exclusiveGateway id="Again"/>${user("Book")}
    <bpmn:userTask id="Unbook" isForCompensation="true"/><bpmn:boundaryEvent id="Undo" attachedToRef="Book"><bpmn:compensateEventDefinition/></bpmn:boundaryEvent>
    <bpmn:sequenceFlow id="T0" sourceRef="Begin" targetRef="Again"/><bpmn:sequenceFlow id="T1" sourceRef="Again" targetRef="Book"/>
    <bpmn:sequenceFlow id="T2" sourceRef="Book" targetRef="Again"/><bpmn:association id="Undoes" associationDirection="One" sourceRef="Undo" targetRef="Unbook"/>
    </bpmn:subProcess>`, flows(["Start", "Trip"], ["Trip", "End"]));
  const host = fresh();
  await drive(host, program, durable, [{ kind: "start", commandId: "start", instanceId: fx.instanceId, variables: [] }]);
  const completed = async (activation: number) => host.command(workflowId, fx.completeTask(`book-${String(activation)}`, "Book", activation));
  let activation = 1, result = await completed(1);
  while (result.outcome === "committed") result = await completed(++activation);
  assert.deepEqual(result, { outcome: "rejected", code: "host.capacity.state", revision: null });
  const full = canonicalBytes(await host.state(workflowId) as unknown as JsonValue);
  context.diagnostic(`completion ${String(activation)} is refused at ${String(full)} bytes`);
  assert.ok(chainCapacity.stateBytes - full < 1_024, "the state is full");
  const cancellation = { kind: "cancelInstance", commandId: "operator", processInstanceId: fx.instanceId, externallyTerminated: true };
  assert.equal((await host.command(workflowId, cancellation)).outcome, "committed");
  assert.equal((await host.hostView(workflowId)).view?.status, "cancelled");
});

test("pending Activities: a thirty-third concurrent effect commits as the ones before it do", async () => {
  const host = await armed("effect", chainCapacity.pendingActivities);
  assert.equal((await host.hostView(workflowId)).view?.openWaits.filter((wait) => effectOf(wait) !== undefined).length,
    chainCapacity.pendingActivities);
  assert.equal((await host.command(workflowId, arm(chainCapacity.pendingActivities + 1))).outcome, "committed");
  assert.equal((await host.hostView(workflowId)).view?.openWaits.filter((wait) => effectOf(wait) !== undefined).length, chainCapacity.pendingActivities + 1);
});

test("pending Timers: the sixty-fourth durable Timer is armed, a sixty-fifth is refused", async () => {
  const host = await armed("timer", chainCapacity.pendingTimers);
  assert.equal((await host.hostView(workflowId)).view?.openWaits.filter((wait) => firesAt(wait) !== undefined).length,
    chainCapacity.pendingTimers);
  const unchanged = await observed(host);
  assert.deepEqual(await host.command(workflowId, arm(chainCapacity.pendingTimers + 1)),
    { outcome: "rejected", code: "host.capacity.pendingTimers", revision: null });
  assert.equal(firstDisagreement(await observed(host), unchanged), null);
});

test("pending Timers count the jobs of asynchronous continuations: the sixty-fourth is armed, a command that opens a sixty-fifth is refused and leaves its instance as it was", async () => {
  const host = await armed("job", chainCapacity.pendingTimers);
  assert.equal((await host.hostView(workflowId)).view?.openWaits.filter((wait) => wait.id.role === "job").length, chainCapacity.pendingTimers);
  const unchanged = await observed(host);
  assert.deepEqual(await host.command(workflowId, arm(chainCapacity.pendingTimers + 1)),
    { outcome: "rejected", code: "host.capacity.pendingTimers", revision: null });
  assert.equal(firstDisagreement(await observed(host), unchanged), null);
});

test("pending Timers count the jobs of asynchronous continuations: a start that opens sixty-four commits, one that opens sixty-five starts nothing", async () => {
  /** A start that opens `count` jobs at once, one before each branch's User Task. */
  const begin = async (count: number) => {
    const [host, ids] = [fresh(), Array.from({ length: count }, (_, index) => `T${String(index)}`)];
    const program = await model(`<bpmn:parallelGateway id="Split"/>`, ...ids.map((id) => asyncBefore(user(id))),
      flows(["Start", "Split"], ...ids.flatMap((id) => [["Split", id], [id, "End"]] as const)));
    return { host, answer: await host.start({ workflowId, program, config: durable, start: { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] } }) };
  };
  const fits = await begin(chainCapacity.pendingTimers);
  assert.equal(fits.answer.outcome, "committed", JSON.stringify(fits.answer));
  assert.equal((await fits.host.hostView(workflowId)).view?.openWaits.length, chainCapacity.pendingTimers);
  const over = await begin(chainCapacity.pendingTimers + 1);
  assert.deepEqual(over.answer, { outcome: "rejected", code: "host.capacity.pendingTimers", revision: null });
  assert.equal(await over.host.observation(workflowId), null, "nothing committed");
});

const sizingVariables = fx.sizingVariables;

test("effect request: an Activity request of exactly 64 KiB is planned, one byte more refuses the input that opens it", async () => {
  const program = await fx.cibProgram(fx.sizingModel(2, ["a", "b", "c", "d", "e"], 0));
  const filled = (knob: number) => fx.completeTask("fill-1", "Fill1", 1, [...sizingVariables(["d"], 13_000), { name: "e", value: fx.pad(fx.padLengths(knob), "e") }]);
  const before = (knob: number) => async () => {
    const host = fresh();
    await drive(host, program, durable, [{ kind: "start", commandId: "s", instanceId: fx.instanceId, variables: sizingVariables(["a", "b", "c"], 13_000) },
      filled(knob)]);
    return { host, program, config: durable };
  };
  const open = fx.completeTask("fill-2", "Fill2", 1);
  const knob = await fx.exactly(chainCapacity.effectRequestBytes, async (candidate) => {
    const { host } = await before(candidate)();
    assert.equal((await host.command(workflowId, open)).outcome, "committed");
    const view = (await host.hostView(workflowId)).view;
    assert.ok(view !== null);
    const [request] = planHost({ ...view, journal: [] }, { timers: new Set(), effects: new Set() }, () => null, true, 0).startEffects;
    return canonicalBytes(request);
  }, 0);
  const fitting = await before(knob)();
  assert.equal((await fitting.host.command(workflowId, open)).outcome, "committed");
  const over = await before(knob + 1)();
  const unchanged = await observed(over.host);
  assert.deepEqual(await over.host.command(workflowId, open), { outcome: "rejected", code: "host.capacity.effectRequest", revision: null });
  assert.equal(firstDisagreement(await observed(over.host), unchanged), null);
});

test("handler key: an effect whose protocol and operation take exactly 720 bytes is planned, one byte more or half a character refuses the step that reaches it", async () => {
  const probe = "urn:bpmn-lean:effect-operation:probe-v1";
  const text = JSON.stringify(await model(user("U"), service("S"), flows(["Start", "U"], ["U", "S"], ["S", "End"])));
  /** `operation` as JSON writes it. */
  const reach = async (operation: string) => {
    const host = fresh();
    await drive(host, JSON.parse(text.replaceAll(probe, operation)) as JsonValue, durable,
      [{ kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] }]);
    return { host, answer: await host.command(workflowId, fx.completeTask("open", "U", 1)) };
  };
  const longest = "o".repeat(chainCapacity.handlerKeyBytes - canonicalBytes(["urn:bpmn-lean:effect-protocol:activity-v1", ""]));
  assert.ok(text.includes(probe), "the model's Service Task has the operation that is replaced");
  const fitting = await reach(longest);
  assert.equal(fitting.answer.outcome, "committed", JSON.stringify(fitting.answer));
  // Half a character is no text a Worker can register, so an effect with it would wait forever.
  for (const operation of [`${longest}o`, "\\ud800"]) {
    const over = await reach(operation);
    assert.deepEqual(over.answer, { outcome: "rejected", code: "host.capacity.handlerKey", revision: null }, operation.slice(0, 8));
    assert.deepEqual((await over.host.hostView(workflowId)).view?.openWaits.map(({ id }) => id.elementId), ["U"], "the User Task stays open");
  }
});

test("effect result: a result of exactly 64 KiB is applied, one byte more holds the step without applying it", async () => {
  const program = await fx.cibProgram(fx.sizingModel(1, [], 0));
  const before = async () => {
    const host = fresh();
    await drive(host, program, durable, [{ kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] },
      fx.completeTask("fill-1", "Fill1", 1)]);
    return host;
  };
  const sized = (extra: number): JsonValue => ({
    kind: "effectResult", commandId: "sent", occurrence: { processInstanceId: fx.instanceId, elementId: "Send", activation: 1 },
    outcome: fx.effectOutcomeAtBound(extra),
  });
  const fitting = await before();
  assert.equal((await fitting.arrive(workflowId, sized(0))).outcome, "committed");
  const over = await before();
  const unchanged = await observed(over) as unknown as Readonly<{ state: JsonValue; page: JsonValue; view: { view: JsonValue } }>;
  const held = await over.arrive(workflowId, sized(1));
  assert.deepEqual([held.outcome, held.code], ["held", "answerTooLarge"]);
  const after = await observed(over) as unknown as Readonly<{ state: JsonValue; page: JsonValue; view: { view: JsonValue } }>;
  assert.equal(firstDisagreement([after.state, after.page, after.view.view], [unchanged.state, unchanged.page, unchanged.view.view]), null);
  const { firstRunId, holds: [step], halt } = await over.hostView(workflowId);
  assert.deepEqual([halt, (await over.describe(workflowId))?.chain], [null, ChainState.Running]);
  await over.release(workflowId, { life: firstRunId, number: step!.number, occurrence: step!.occurrence, commandId: "release" }, Infinity);
  assert.equal((await over.arrive(workflowId, sized(0))).outcome, "committed", "its next attempt may answer less");
});

test("caller stimulus, start stimulus and program: each exactly at its bound is taken, one byte more refused", async () => {
  const program = await fx.cibProgram(fx.sizingModel(2, [], 0));
  const sizedTo = (target: number, make: (characters: number) => JsonValue): JsonValue => {
    let characters = target - 2_000;
    characters += target - canonicalBytes(make(characters));
    characters += target - canonicalBytes(make(characters));
    assert.equal(canonicalBytes(make(characters)), target);
    return make(characters);
  };
  // Values hold at most 16,384 bytes, so a stimulus at the bound spreads its characters over five variables.
  const spread = (characters: number): JsonValue[] => ["a", "b", "c", "d", "e"].map((name, index) =>
    ({ name, value: fx.pad(fx.padLengths(Math.floor(characters / 5) + (index < characters % 5 ? 1 : 0)), name) }));
  const startOf = (characters: number): JsonValue => ({ kind: "start", commandId: "s", instanceId: fx.instanceId, variables: spread(characters) });
  const startFits = sizedTo(chainCapacity.startBytes, startOf);
  const startOver = sizedTo(chainCapacity.startBytes + 1, startOf);
  assert.equal((await fresh().start({ workflowId, program, config: external, start: startFits })).outcome, "committed");
  const refusedStart = fresh();
  assert.deepEqual(await refusedStart.start({ workflowId, program, config: external, start: startOver }),
    { outcome: "rejected", code: "host.capacity.start", revision: null });
  assert.equal((await refusedStart.start({ workflowId, program, config: external, start: startFits })).outcome, "committed", "the refused start took no Workflow ID");

  const fillOf = (characters: number): JsonValue => fx.completeTask("fill-1", "Fill1", 1, spread(characters));
  const started = async () => {
    const host = fresh();
    await drive(host, program, external, [{ kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] }]);
    return { host, program, config: external };
  };
  await pair(started, sizedTo(chainCapacity.stimulusBytes, fillOf), sizedTo(chainCapacity.stimulusBytes + 1, fillOf), "host.capacity.stimulus");

  const programOf = async (pad: number) => fx.cibProgram(fx.sizingModel(2, [], pad));
  const base = canonicalBytes(await programOf(0));
  const exactProgram = await programOf(chainCapacity.programBytes - base);
  assert.equal(canonicalBytes(exactProgram), chainCapacity.programBytes);
  const start = { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] };
  assert.equal((await fresh().start({ workflowId, program: exactProgram, config: external, start })).outcome, "committed");
  assert.deepEqual(await fresh().start({ workflowId, program: await programOf(chainCapacity.programBytes - base + 1), config: external, start }),
    { outcome: "rejected", code: "host.capacity.program", revision: null });
});

test("continuation: a candidate whose successor would carry exactly 448 KiB, its input ledger's reserve included, commits; one byte more is refused", async () => {
  const { program, inputs, last } = await fx.continuationCase();
  const before = async () => {
    const host = fresh();
    await drive(host, program, external, inputs);
    return { host, program, config: external };
  };
  const knob = await fx.continuationKnob(async (candidate) => {
    const { host } = await before();
    return (await host.command(workflowId, last(candidate))).outcome === "committed";
  });
  const host = await pair(before, last(knob), last(knob + 1), "host.capacity.continuation");
  assert.ok(canonicalBytes(await host.state(workflowId)) <= chainCapacity.stateBytes, "the state bound is not the one that decides");
});

test("a population refuses a deployment program or a command past its byte bound before acceptance", async () => {
  const host = fresh();
  const population = host.createPopulation("P", external);
  const programOf = async (pad: number) => fx.cibProgram(fx.sizingModel(1, [], pad));
  const base = canonicalBytes(await programOf(0));
  assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "fits", label: null, digest: "fits",
    program: await programOf(chainCapacity.programBytes - base) }));
  assert.deepEqual(await population.registerDeployment({ deploymentRequestId: "over", label: null, digest: "over",
    program: await programOf(chainCapacity.programBytes - base + 1) }), { refused: "host.capacity.program" });
  assert.deepEqual(await population.registerDeployment({ deploymentRequestId: "named", label: "l".repeat(chainCapacity.stimulusBytes), digest: "named",
    program: await programOf(0) }), { refused: "host.capacity.stimulus" });
  const broadcast = (characters: number, top: number) => ({
    kind: "broadcast", commandId: "b", address: { kind: "named", name: "S" },
    variables: [...["v1", "v2", "v3", "v4"].map((name) => ({ name, value: fx.pad(fx.padLengths(characters), name) })),
      { name: "v5", value: fx.str("t".repeat(top)) }],
  });
  const top = chainCapacity.stimulusBytes - canonicalBytes(broadcast(15_000, 0));
  assert.equal(canonicalBytes(broadcast(15_000, top)), chainCapacity.stimulusBytes);
  const answer = await population.command("broadcast", broadcast(15_000, top) as never);
  assert.equal("commandId" in answer && answer.commandId, "b", "taken at the bound");
  assert.deepEqual(await population.command("broadcast", { ...broadcast(15_000, top + 1), commandId: "b2" } as never),
    { refused: "host.capacity.stimulus" });
});

/** A process whose user task's identifier has `bytes` bytes; the reader takes only ASCII identifiers. */
const identifiedProgram = (bytes: number) => {
  const id = `T${"x".repeat(bytes - 1)}`;
  return fx.cibProgram(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="${id}"/><bpmn:userTask id="${id}"/>
    <bpmn:sequenceFlow id="f2" sourceRef="${id}" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`));
};

// Every receiver of a population answer names its element, so the longest identifier bounds those answers.
test("a deployment or start whose element identifier passes its byte bound is refused with its own code", async () => {
  const fits = await identifiedProgram(chainCapacity.elementIdentifierBytes);
  const over = await identifiedProgram(chainCapacity.elementIdentifierBytes + 1);
  const start = { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] };
  assert.equal((await fresh().start({ workflowId, program: fits, config: external, start })).outcome, "committed");
  const refused = fresh();
  assert.deepEqual(await refused.start({ workflowId, program: over, config: external, start }),
    { outcome: "rejected", code: "host.capacity.elementIdentifier", revision: null });
  assert.equal(await refused.observation(workflowId), null);
  const population = fresh().createPopulation("P", external);
  assert.deepEqual(await population.registerDeployment({ deploymentRequestId: "over", label: null, digest: "over", program: over }),
    { refused: "host.capacity.elementIdentifier" });
  assert.equal(await population.deployment("over"), null, "the refusal recorded nothing");
  const deployed = await population.registerDeployment({ deploymentRequestId: "fits", label: null, digest: "fits", program: fits });
  assert.ok("deploymentId" in deployed && deployed.deploymentId === 1, "the refusal took no ordinal");
});

/**
 * A process whose identifier of `kind` has `bytes` bytes: a sequence flow's, which a job wait and an incident publish,
 * or the Message's or Signal's an occurrence waits on, which its open wait and a Message scan's receiver publish.
 */
// An identifier is padded with ASCII to `length` bytes; a name with "é", two UTF-8 bytes each, to `length` characters,
// since a name is bounded in characters as CIB's `EVENT_NAME_` counts them, and an identifier in bytes.
const referencedProgram = (kind: "flow" | "message" | "signal" | "messageName" | "signalName", length: number) => {
  const names = { flow: "f1", message: "Msg", signal: "Sig", messageName: "m", signalName: "s" } as const;
  const pad = kind === "messageName" || kind === "signalName" ? "é" : "x";
  const id = (name: keyof typeof names) => kind === name ? `${names[name]}${pad.repeat(length - names[name].length)}` : names[name];
  return fx.cibProgram(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:message id="${id("message")}" name="${id("messageName")}"/><bpmn:signal id="${id("signal")}" name="${id("signalName")}"/>
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="${id("flow")}" sourceRef="S" targetRef="C"/>
    <bpmn:intermediateCatchEvent id="C"><bpmn:messageEventDefinition messageRef="${id("message")}"/></bpmn:intermediateCatchEvent>
    <bpmn:sequenceFlow id="f2" sourceRef="C" targetRef="G"/>
    <bpmn:intermediateCatchEvent id="G"><bpmn:signalEventDefinition signalRef="${id("signal")}"/></bpmn:intermediateCatchEvent>
    <bpmn:sequenceFlow id="f3" sourceRef="G" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`));
};

// CIB-LIM-0142: the bound covers every identifier and literal name the host publishes, not only an occurrence's element.
test("a start whose flow, Message or Signal identifier passes its byte bound, or whose literal name passes its character bound, is refused with its code", async () => {
  const start = { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] };
  for (const kind of ["flow", "message", "signal", "messageName", "signalName"] as const) {
    const fits = await referencedProgram(kind, chainCapacity.elementIdentifierBytes);
    const over = await referencedProgram(kind, chainCapacity.elementIdentifierBytes + 1);
    assert.equal((await fresh().start({ workflowId, program: fits, config: external, start })).outcome, "committed", kind);
    assert.deepEqual(await fresh().start({ workflowId, program: over, config: external, start }),
      { outcome: "rejected", code: "host.capacity.elementIdentifier", revision: null }, kind);
  }
});

// #138: the ingress defers a hand-off it cannot hold, and the emitter carries it, so the overflow lands on the emitter's
// own continuation row before its next Signal throw commits, never on the ingress after publication.
test("an emitter whose deferred hand-offs fill its continuation row has its next Signal throw refused before commit; they are delivered once room appears", async () => {
  const bound = await handoffBound("emitter");
  const holding = async (count: number) => {
    const { host } = await handoffSetup("emitter", bound);
    for (let activation = 1; activation <= count; activation += 1) {
      assert.equal((await host.command(workflowId, fx.emitterCompletion(activation, 20_000))).outcome, "committed");
    }
    return host;
  };
  const filled = await holding(0);
  // The emitter's own row bounds what it holds to about 22 hand-offs of 20 KB; 30 only stops a run that never refuses.
  let held = 0;
  let refused = null;
  while (refused === null && held < 30) {
    const result = await filled.command(workflowId, fx.emitterCompletion(held + 1, 20_000));
    if (result.outcome === "committed") held += 1;
    else refused = result;
  }
  assert.deepEqual(refused, { outcome: "rejected", code: "host.capacity.continuation", revision: null });
  assert.ok(held > 10, `the emitter held ${String(held)} deferred hand-offs`);
  assert.ok((await filled.hostView("R")).view?.openWaits.some((wait) => wait.id.elementId === "Catch"), "no hand-off was delivered");
  const last = held + 1;
  const knob = await fx.continuationKnob(async (candidate) =>
    (await (await holding(held)).command(workflowId, fx.emitterCompletion(last, candidate))).outcome === "committed", 20_000);
  const fitting = await holding(held);
  assert.equal((await fitting.command(workflowId, fx.emitterCompletion(last, knob))).outcome, "committed", "exact fit");
  const over = await holding(held);
  const unchanged = await observed(over);
  assert.deepEqual(await over.command(workflowId, fx.emitterCompletion(last, knob + 1)),
    { outcome: "rejected", code: "host.capacity.continuation", revision: null });
  assert.equal(firstDisagreement(await observed(over), unchanged), null, "no commit, publication, effect or Timer");
  await fx.freeHandoffRoom(over.population("P", external));
  assert.ok((await over.hostView("R")).view?.openWaits.some((wait) => wait.id.elementId === "Hold"), "the first hand-off reached the receiver");
  assert.equal((await over.command(workflowId, fx.emitterCompletion(last, knob + 1))).outcome, "committed",
    "the settled hand-offs left the emitter's row");
});

type Emitter = "emitter" | "watcher" | "ticker" | "arriving";

/**
 * The instance identity of the ticker whose own Timer the host fires: every hand-off of such an arrival names it several
 * times, which is the pressure a caller's start can put on the emitter's row.
 */
const longIdentity = "I".repeat(2_000);

/**
 * The hand-off witness's population under `emitter`, its ingress's continuation bound lowered to `bound`: `ticker` takes
 * its firings from a caller, `arriving` is the same program on durable scheduling, whose firings the host itself makes.
 */
async function handoffSetup(emitter: Emitter, bound: number) {
  const host = fresh(bound);
  const config = emitter === "arriving" ? durable : external;
  const population = host.createPopulation("P", config);
  const chains = { emitter: workflowId, receiver: "R" };
  const set = emitter === "arriving"
    ? await fx.handoffPopulation(host, population, config, chains, "ticker", "receiver", longIdentity)
    : await fx.handoffPopulation(host, population, config, chains, emitter);
  return { host, population, set };
}

/** The emitter's `activation`th hand-off: a completion, a caller's firing of its Timer or the host's own, the first two with a 20 KB identifier. */
function handOff(host: MemoryProcessHost, emitter: Emitter, activation = 1) {
  switch (emitter) {
    case "emitter":
    case "watcher": return host.command(workflowId, fx.emitterCompletion(activation, 20_000));
    case "ticker": return host.timerFire(workflowId, fx.submittedFiring(activation, 20_000));
    case "arriving": return host.arrive(workflowId, fx.tickerFiring(activation, longIdentity, 5_000));
  }
}

/**
 * `handoffGap` bytes below the lowest continuation bound at which `emitter`'s first hand-off is accepted: under it
 * that hand-off waits until the freeable deployments free room.
 */
async function handoffBound(emitter: Emitter): Promise<number> {
  return await fx.handoffBound(async (candidate) => {
    const { host, population, set } = await handoffSetup(emitter, candidate);
    if (!set) return false;
    await handOff(host, emitter);
    return await population.backlog() === 0;
  }) - fx.handoffGap;
}

/** The hand-off witness's population under emitter program `emitter`, below its hand-off's bound (`handoffBound`). */
async function handoffHost(emitter: Emitter) {
  const setup = await handoffSetup(emitter, await handoffBound(emitter));
  assert.ok(setup.set, "the witness is set up below the bound");
  return setup;
}

/** Hands Signals off until one is refused: the refusal, and how many the emitter holds. */
async function handOffUntilRefused(host: MemoryProcessHost, emitter: Emitter, most: number) {
  for (let held = 0; held < most; held += 1) {
    const result = await handOff(host, emitter, held + 1);
    if (result.outcome !== "committed") return { held, refused: result };
  }
  return assert.fail(`${String(most)} hand-offs were taken`);
}

test("behind a deferred hand-off a population command is refused as waiting on the drain, and an input that throws no Signal still commits", async () => {
  const { host, population } = await handoffHost("watcher");
  assert.equal((await host.command(workflowId, fx.emitterCompletion(1, 20_000))).outcome, "committed");
  await assert.rejects(population.command("broadcast", { kind: "broadcast", commandId: "b", address: { kind: "named", name: "go" }, variables: [] } as never),
    (error: unknown) => error instanceof NotTakenError && error.code === "host.population.handOffsWaiting");
  const { deploymentId } = (await population.deployment("Free_0"))!.answer as { readonly deploymentId: number };
  const fired = { commandId: `fire-${String(deploymentId)}`, deploymentId, startEvent: "S", dueMs: 5_000 };
  assert.deepEqual({ kind: "settled", answer: await population.command("timerStart", fired) }, await population.result(fired.commandId),
    "a command that settled before is answered as it was, as on Temporal");
  assert.equal((await host.deliver(workflowId, fx.watchDelivery)).outcome, "committed", "the watcher's Message closes its wait");
  assert.ok((await host.hostView("R")).view?.openWaits.some((wait) => wait.id.elementId === "Catch"), "no hand-off was delivered");
  await fx.freeHandoffRoom(population);
  assert.ok((await host.hostView("R")).view?.openWaits.some((wait) => wait.id.elementId === "Hold"), "the hand-off reached the receiver");
});

test("a caller's Timer firing whose Signal throw the deferred hand-offs leave no room for is refused, and taken once room appears", async () => {
  const { host, population } = await handoffHost("ticker");
  // The emitter's own row bounds what it holds to about 22 hand-offs of 20 KB; 30 only stops a run that never refuses.
  const { held, refused } = await handOffUntilRefused(host, "ticker", 30);
  assert.deepEqual(refused, { outcome: "rejected", code: "host.capacity.continuation", revision: null });
  assert.ok(held > 10, `the emitter held ${String(held)} deferred hand-offs`);
  assert.equal((await host.hostView(workflowId)).halt, null);
  await fx.freeHandoffRoom(population);
  assert.equal((await handOff(host, "ticker", held + 1)).outcome, "committed", "the settled hand-offs left the emitter's row");
});

test("the host's own Timer firing whose Signal throw the deferred hand-offs leave no room for is held, and commits when released once room appears", async () => {
  const { host, population } = await handoffHost("arriving");
  const { held, refused } = await handOffUntilRefused(host, "arriving", 400);
  assert.deepEqual([refused.outcome, refused.code], ["held", "limitReached"]);
  assert.ok(held > 10, `the emitter held ${String(held)} deferred hand-offs`);
  const { firstRunId, holds, halt, owed } = await host.hostView(workflowId);
  assert.deepEqual([holds.map(({ number, received, occurrence }) => [number, received, occurrence.activation]), halt, owed], [[[1, "none", held + 1]], null, null]);
  const release = async (number: number) => host.release(workflowId, { life: firstRunId, number, occurrence: holds[0]!.occurrence, commandId: `release ${String(number)}` }, Infinity);
  assert.equal((await release(1)).kind, "released");
  assert.deepEqual((await host.hostView(workflowId)).holds.map(({ number }) => number), [2], "without room its next attempt is held again");
  await fx.freeHandoffRoom(population);
  assert.equal((await release(2)).kind, "released");
  const after = await host.hostView(workflowId);
  assert.deepEqual([after.holds, after.halt], [[], null]);
  assert.ok(!after.view!.openWaits.some(({ id }) => id.activation === held + 1), "the Timer fired");
});

/** The numbers of the *Fill* tasks of `fillable`. */
const fills = [1, 2, 3, 4, 5, 6];

/** The process `key` which the Signal *go* starts, its program at its own bound, and which waits at its *Fill* tasks in turn, then at *Final*, so that its Script never runs. */
async function fillable(key: string): Promise<JsonValue> {
  const chain = ["Go", ...fills.map((index) => `Fill${String(index)}`), "Final", "Script", "End"];
  const programOf = (scriptPad: number) => fx.cibProgram(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:capacity:handoff">
  <signal id="Signal_Go" name="go" />
  <process id="${key}" isExecutable="true">
    <startEvent id="Go"><signalEventDefinition signalRef="Signal_Go" /></startEvent>
    ${fills.map((index) => `<userTask id="Fill${String(index)}" />`).join("")}<userTask id="Final" />
    <scriptTask id="Script" scriptFormat="javascript"><script>// ${"p".repeat(scriptPad)}
</script></scriptTask><endEvent id="End" />
    ${chain.slice(1).map((target, index) => `<sequenceFlow id="f${String(index)}" sourceRef="${chain[index]!}" targetRef="${target}" />`).join("")}
  </process>
</definitions>`));
  const program = await programOf(chainCapacity.programBytes - canonicalBytes(await programOf(0)));
  assert.equal(canonicalBytes(program), chainCapacity.programBytes);
  return program;
}

// The new version frees the room its process's fired Timer start took, so the deferred hand-off starts an instance of it
// before the registration answers. The oracle is the same hand-off thrown once the deployment is there.
test("an instance that a deferred hand-off starts of the very deployment that freed its room is charged that deployment's program", async () => {
  // Long enough that the hand-off outgrows what the deployments leave.
  const thrown = fx.emitterCompletion(1, 200);
  const program = await fillable("Free_1");
  const deploymentId = 8;
  const startedId = cascadeInstanceId(`complete-1-${"x".repeat(200)}`, deploymentId, "Go", { processInstanceId: "Instance_1", element: "Throw", activation: 1 });
  const started = processInstanceWorkflowId("P", startedId);
  const fill = (index: number, values: readonly JsonValue[]): JsonValue => ({ kind: "command", commandId: `fill-${String(index)}`,
    occurrence: { processInstanceId: startedId, elementId: `Fill${String(index)}`, activation: 1 }, action: { kind: "completeUserTask", values } });
  const last = (knob: number) => fill(6, [...fx.sizingVariables(["fixed"], 15_000), { name: "last", value: fx.pad(fx.padLengths(knob), "last") }]);
  const throwing = async (host: MemoryProcessHost) => assert.equal((await host.command(workflowId, thrown)).outcome, "committed");
  const deploying = async (population: PopulationHost) => {
    const deployed = await population.registerDeployment({ deploymentRequestId: "fillable", label: null, digest: "fillable", program });
    assert.equal("deploymentId" in deployed ? deployed.deploymentId : deployed.refused, deploymentId);
  };
  const filled = async (host: MemoryProcessHost) => {
    assert.deepEqual((await host.describe(started))?.memo, { populationStart: { population: "P", deploymentId, processInstanceId: startedId } });
    for (const index of fills.slice(0, -1)) {
      const variables = fx.sizingVariables(["a", "b", "c"].map((name) => `v${String(index)}${name}`), 15_000);
      assert.equal((await host.command(started, fill(index, variables))).outcome, "committed");
    }
    return host;
  };
  const thrownAfter = async () => {
    const { host, population } = await handoffSetup("emitter", chainCapacity.continuationBytes);
    await fx.freeHandoffRoom(population, 1);
    await deploying(population);
    await throwing(host);
    return filled(host);
  };
  const bound = await fx.handoffBound(async (candidate) => {
    const { host, population, set } = await handoffSetup("emitter", candidate);
    if (!set) return false;
    await throwing(host);
    return await population.backlog() === 0;
  }) - fx.handoffGap;
  const deferred = async () => {
    const { host, population, set } = await handoffSetup("emitter", bound);
    assert.ok(set, "the witness is set up below the bound");
    await throwing(host);
    await fx.freeHandoffRoom(population, 1);
    assert.equal(await population.backlog(), 1, "the first new version frees too little");
    assert.equal(await host.describe(started), null);
    await deploying(population);
    assert.equal(await population.backlog(), 0, "the second takes the hand-off");
    return filled(host);
  };
  const knob = await fx.continuationKnob(async (candidate) => (await (await thrownAfter()).command(started, last(candidate))).outcome === "committed");
  assert.equal((await (await deferred()).command(started, last(knob))).outcome, "committed", "exact fit");
  assert.deepEqual(await (await deferred()).command(started, last(knob + 1)), { outcome: "rejected", code: "host.capacity.continuation", revision: null });
});
