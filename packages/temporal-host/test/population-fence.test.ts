/**
 * What a Run of the ingress keeps for the fan-out in flight and takes beside it (`RunFence`), for a broadcast to 1,000
 * receivers beside a queue that holds all the ingress admits.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { SignalAddressTag } from "@bpmn-lean/kernel";

import { Order, orderInstances, orderProgram, recall } from "./fixtures/order-burst.ts";
import { advancedPastRecords } from "./fixtures/records.ts";
import type { JsonValue, Wire } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { closingBytes } = await load("population-closing") as typeof import("../src/population-closing.ts");
const { historyBudget } = await load("population-history") as typeof import("../src/population-history.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort: port } = await load("population-port") as typeof import("../src/population-port.ts");
const { noShards } = await load("population-shards") as typeof import("../src/population-shards.ts");
const population = await load("population") as typeof import("../src/population.ts");
const { withRegistered } = await load("population-registration") as typeof import("../src/population-registration.ts");
const carry = await load("population-carry") as typeof import("../src/population-carry.ts");
const { noNotices, noticesKept, widestNotices, withCutSignals, withFailedSignal } = await load("signal-notices") as typeof import("../src/signal-notices.ts");
const { RunFence, countedDigits, loads, receiverLoad, updateBudget } = await load("population-fence") as typeof import("../src/population-fence.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { fanOutCapacityCode, historyBudgetCode, populationCapacity } = population;

const frame = { population: "P", config: { scheduling: Scheduling.Durable, historyEventBudget: null },
  rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
/** The ingress with every registry shard open, as after its first few hundred instances. */
const idle = { ...population.emptyIngress, shards: { ...noShards, registry: noShards.registry.replace(/./gu, "_") } };
type State = Extract<ReturnType<typeof population.enqueueCommand<ReturnType<typeof port.machineOf>>>, { state: unknown }>["state"];

const digest = "d".repeat(64);
const program = kernelPort.decodeProgram(await orderProgram(Order.Recalled));
const receiver = (() => {
  const [{ start } = assert.fail()] = orderInstances(0, 1);
  const started = kernelPort.step(program, null, kernelPort.decodeStimulus(start).input);
  assert.ok(started.committed);
  const [first] = port.signalReceivers(program, started.state,
    port.emissionAddress(port.broadcastEmission(port.decodeCommand("broadcast", recall).command)), null);
  return JSON.stringify(first);
})();

const enqueue = (state: State, commandId: string, kind: "broadcast" | "evaluateConditions" | "publish", command: JsonValue) =>
  population.enqueueCommand(frame, state, commandId, kind, command, digest, []);

/** The ingress about to scan for `command`, beside a queue filled with what it admits. */
function scanning(identityBytes: number, command: { readonly commandId: string } & JsonValue = recall, kind: "broadcast" | "evaluateConditions" = "broadcast"): State {
  const first = enqueue({ ...idle, deployments: 1, currentIds: [1], identityBytes, identifierBytes: 20 }, command.commandId, kind, command);
  assert.ok("state" in first);
  let [state] = advancedPastRecords(population, port, frame, first.state, 1);
  for (let bytes = 60_000, index = 0; bytes >= 1;) {
    const queued = enqueue(state, `q${String(index)}`, "publish", { pad: "x".repeat(bytes) });
    if ("state" in queued) [state, index] = [queued.state, index + 1];
    else bytes = Math.floor(bytes / 2);
  }
  return state;
}

const waiting = (instanceId: string, workflowId: string) => ({ workflowId, instanceId, refusesVariables: false,
  receivers: [JSON.parse(receiver.replaceAll("recalled_0", instanceId)) as Wire] });

/** The ingress once it scanned the broadcast's `count` receivers. */
function scanned(identityLength: number, workflowIdLength: number, count: number = populationCapacity.receivers): State {
  const chains = Array.from({ length: count }, (_, index) =>
    waiting(String(index).padStart(identityLength, "I"), String(index).padEnd(workflowIdLength, "w")));
  return population.answer(port, frame, scanning(identityLength), { kind: "signalScan", chains, starts: [] }, populationCapacity.receivers);
}

const startEvent = (index: number): string => `Start${String(index).padStart(3, "0")}`;
/** The identifier of a command whose starts have names of 255 bytes, the longest a started instance has. */
const longestStarts = "c".repeat(255 - `start:000::1:1:8:${startEvent(0)}`.length);

/** Signal starts of `count` deployments, at `events` start Events of each. */
const startsOf = (count: number, events = 1) => Array.from({ length: count }, (_, index) => {
  const registered = port.registerSummary(port.emptyRegistry, index + 1, port.deploymentSummary(program), 0);
  assert.ok("summary" in registered);
  return { deploymentId: index + 1, refusesVariables: false, summary: registered.summary, receivers: Array.from({ length: events }, (_, at) => port.startReceiver(index + 1, startEvent(at))) };
});

const snapshotOf = (deployments: number, events = 1) => ({ kind: "signalScan", chains: [], starts: startsOf(deployments, events) }) as const;

/** The ingress once the broadcast's first receiver, of `identityLength` bytes, threw a Signal, before `behind`, and `snapshot` answered it. */
function cascading(identityLength: number, snapshot: import("../src/population.ts").SignalScan | Extract<import("../src/population.ts").Answer, { readonly kind: "closed" }>,
  behind: readonly ReturnType<typeof waiting>[] = []): State {
  const thrower = "A".repeat(identityLength);
  const thrown = { address: { tag: SignalAddressTag.Named, name: "orders-recalled" }, variables: [], businessKey: null,
    origin: { processInstanceId: thrower, element: "Throw", activation: 1 }, issuer: null } as unknown as Wire;
  return [
    { kind: "signalScan", chains: [waiting(thrower, "w"), ...behind], starts: [] } as const,
    { kind: "reached", outcome: { kind: "committed", instanceId: thrower, intents: [thrown] } } as const,
    snapshot,
  ].reduce<State>((state, given) => {
    const [next, action] = population.advance(port, frame, state, 1);
    assert.ok(action !== null);
    return population.answer(port, frame, next, given, populationCapacity.receivers);
  }, scanning(1_024));
}

/** `state` with a hand-off that the next receiver owes before what is under way. */
const interrupted = (state: State): State =>
  population.answer(port, frame, state, { kind: "owes", workflowId: "w", emit: { revision: 1, commandId: "threw", count: 1 } }, populationCapacity.receivers);

const noLoad = { bytes: 0, events: 0 };
const fenceOf = (state: State, used = noLoad) => new RunFence(port, frame, state, () => used);
type Fence = ReturnType<typeof fenceOf>;
const accept = async (fence: Fence, count: number) => {
  for (let index = 0; index < count; index += 1) await fence.accept(noLoad, () => undefined);
};
const updates = updateBudget.perRun - updateBudget.margin;
/** The most Updates of a receiver the fence takes beside `state`, below 0 where the Run lacks as many already. */
function room(fence: Fence, state: State): number {
  let [taken, refused]: [number, number] = [-updateBudget.perRun, updateBudget.perRun];
  while (refused - taken > 1) {
    const middle = Math.floor((taken + refused) / 2);
    if (fence.lacks(state, middle, noLoad, "receiver") === null) taken = middle;
    else refused = middle;
  }
  return taken;
}
/** The receivers the fence keeps the Run's Updates for, those until the ingress can carry `state` again. */
const needed = (fence: Fence, state: State): number => (updates - fence.acceptedUpdates - room(fence, state)) / updateBudget.receiver;
/** Whether they are `receivers`, asked twice instead of searched. */
const needs = (fence: Fence, state: State, receivers: number): boolean => {
  const left = updates - fence.acceptedUpdates - receivers * updateBudget.receiver;
  return fence.lacks(state, left, noLoad, "receiver") === null && fence.lacks(state, left + 1, noLoad, "receiver") !== null;
};

type Outcome = Extract<import("../src/population.ts").Answer, { kind: "reached" }>["outcome"];
const committed: Outcome = { kind: "committed", instanceId: "", intents: [] };
/** `state` once the next receiver answered `outcome` and threw nothing, or `null` without one. */
function reachedAs(fence: Fence, state: State, outcome: Outcome): State | null {
  const [next, action] = population.advance(port, frame, state, 1);
  if (action?.kind !== "deliver" && action?.kind !== "start") return null;
  const after = population.answer(port, frame, next, { kind: "reached", outcome }, populationCapacity.receivers);
  fence.reachedNext(next, after, outcome.kind === "committed");
  return after;
}
const reached = (fence: Fence, state: State): State => reachedAs(fence, state, committed) ?? assert.fail("no receiver is left");

for (const [identityLength, workflowIdLength] of [[36, 85], [36, 1_000], [100, 400]] as const) {
  test(`identities of ${String(identityLength)} and Workflow IDs of ${String(workflowIdLength)}: the need falls by one with each receiver reached, and at none the ingress can carry the fan-out`, () => {
    let state = scanned(identityLength, workflowIdLength);
    const fence = fenceOf(state);
    const most = needed(fence, state);
    assert.ok(most > 500, String(most));
    for (let index = 0; index < most; index += 1) {
      assert.equal(fence.fits(state), false);
      state = reached(fence, state);
      assert.ok(needs(fence, state, most - index - 1), `after ${String(index + 1)} of ${String(most)}`);
    }
    assert.ok(fence.fits(state));
    assert.notEqual(carry.fittedIngress(port, frame, state), null);
    assert.ok(needed(fenceOf(state), state) <= 1, "a walk begun here tells the same");
  });
}

/** `count` instances of 36 bytes that wait in an instance they called, whose name is not the one they were started under. */
const calledIn = (count: number) => ({ kind: "signalScan", starts: [], chains: Array.from({ length: count }, (_, index) => {
  const instanceId = String(index).padStart(36, "I");
  return { ...waiting(`call:36:${instanceId}:4:Call:1`, String(index).padEnd(85, "w")), instanceId };
}) }) as const;

const heldBytes = (state: State) => canonicalBytes(carry.carriedState(port, state).current);

for (const [name, begin] of [
  ["instances that wait", () => scanned(36, 85)],
  ["starts a thrower of 36 bytes cascades to", () => cascading(36, snapshotOf(900))],
  ["starts a thrower of 200 bytes cascades to", () => cascading(200, snapshotOf(900))],
  ["starts a thrower of 700 bytes cascades to", () => cascading(700, snapshotOf(900))],
  ["called instances that a thrower of 36 bytes cascades to", () => cascading(36, calledIn(900))],
] as const) {
  test(`${name}: the walk tells what the fan-out weighs once each receiver was reached, and where it fits the ingress can carry it`, () => {
    let state = begin();
    const fence = fenceOf(state);
    const walk = carry.fanOutWalk(port, frame, state.current!);
    const most = needed(fence, state);
    assert.ok(most > 100 && walk.freed.length >= most, String([most, walk.freed.length]));
    let carried = 0;
    // The last receiver also frees the emission they share, which the walk leaves out.
    for (const [index, freed] of walk.freed.slice(0, -1).entries()) {
      state = reached(fence, state);
      if (index % 20 === 0) {
        const weighs = heldBytes(state) - (walk.bytes - freed);
        assert.ok(weighs >= -9 && weighs <= countedDigits, `${String(weighs)} bytes more than told after ${String(index + 1)}`);
      }
      if (!fence.fits(state)) continue;
      if (carried % 50 === 0) assert.notEqual(carry.fittedIngress(port, frame, state), null);
      carried += 1;
    }
  });
}

test("a cascade that outgrows what the ingress can carry needs the receivers until it shrank again, those behind it included", () => {
  let state = cascading(200, snapshotOf(2, 200), Array.from({ length: 100 }, (_, index) => waiting(String(index).padStart(36, "I"), String(index).padEnd(1_200, "w"))));
  const fence = fenceOf(state);
  const told = [needed(fence, state)];
  while (told.length <= 500) {
    state = reached(fence, state);
    told.push(needed(fence, state));
  }
  const outgrown = told.findIndex((need) => need > 0);
  assert.ok(outgrown > 0 && outgrown < 100, told.join());
  const most = told[outgrown]!;
  assert.ok(outgrown + most > 100, "it shrinks only behind the starts");
  assert.deepEqual(told.slice(outgrown), Array.from({ length: told.length - outgrown }, (_, index) => Math.max(0, most - index)));
});

test("a cascade stopped for its Run's history at a start needs no receiver more", () => {
  const state = cascading(36, { kind: "closed", passed: 0, first: snapshotOf(1), lost: null });
  assert.ok(needed(fenceOf(state), state) <= 1);
  assert.notEqual(carry.carriedState(port, state).current, null);
  const [, action] = population.advance(port, frame, state, 1);
  assert.ok(action?.kind === "writeRecord");
  const { entries } = action.record.answer.resolution as unknown as { readonly entries: readonly { readonly code?: string }[] };
  assert.deepEqual(entries.map((entry) => entry.code), [undefined, historyBudgetCode]);
});

const variablesOf = (bytes: number) => Array.from({ length: Math.ceil(bytes / 900) }, (_, index) =>
  ({ name: `v${String(index).padStart(3, "0")}`, value: { kind: "string", value: "x".repeat(860) } }));

/** The starts of `starting`, whose entries outweigh what each frees while its deployment still owes others. */
const startCount = 500;

/** The broadcast of `bytes` of variables that starts `startCount` instances of four deployments, their names long, once scanned. */
function starting(bytes: number): State {
  return population.answer(port, frame, scanning(1_024, { ...recall, commandId: longestStarts, variables: variablesOf(bytes) }), snapshotOf(4, startCount / 4), populationCapacity.receivers);
}

for (const taken of [0, 1_780, 1_840]) {
  test(`starts that lengthen the carry past the bound again are all reached, though the Run took ${String(taken)} Updates before`, async () => {
    let state = starting(36_000);
    let fence = fenceOf(state);
    await accept(fence, taken);
    assert.equal(fence.lacks(state, 0, noLoad, "receiver"), null, "not refused");
    let [runs, longest] = [1, 0];
    for (let index = 0; index < startCount; index += 1) {
      // What the ingress does before each receiver.
      if (fence.rollsBefore(state) || (fence.spent && fence.fits(state))) {
        assert.notEqual(carry.fittedIngress(port, frame, state), null);
        [fence, runs] = [fenceOf(state), runs + 1];
      }
      assert.equal(fence.lacksNext({ start: 0 }, state), null, `stopped after ${String(index)}`);
      longest = Math.max(longest, needed(fence, state));
      await accept(fence, updateBudget.receiver);
      state = reached(fence, state);
      if (!fence.fits(state)) assert.equal(fence.lacks(state, 0, noLoad, "receiver"), null, `lacking after ${String(index + 1)}`);
    }
    assert.ok(longest > 50 && longest < startCount, String(longest));
    assert.equal(runs, taken === 0 ? 1 : 2);
  });
}

test("a broadcast is refused only when a fresh Run could not hold the longest stretch it cannot be carried in", () => {
  const state = starting(36_000);
  const lacksIn = (historyBytes: number) => new RunFence(port, { ...frame, historyBytes }, state, () => noLoad).lacks(state, 0, noLoad, "receiver");
  let [refused, held] = [0, historyBudget.bytes];
  while (held - refused > 1) {
    const middle = Math.floor((held + refused) / 2);
    if (lacksIn(middle) === null) held = middle;
    else refused = middle;
  }
  assert.equal(lacksIn(refused), historyBudgetCode);
  const each = receiverLoad.each.bytes + canonicalBytes(state.current!.item);
  const receivers = (held - record.bytes - receiverLoad.addresses - frame.continuationBytes - 1_024) / each;
  assert.ok(Number.isInteger(receivers) && receivers > 50 && receivers < startCount, String(receivers));
});

test("receivers that fail free less than told, and the need is that of a walk begun after them", () => {
  let state = scanned(36, 85);
  const fence = fenceOf(state);
  const told = needed(fence, state);
  for (let index = 0; index < 40; index += 1) {
    state = reachedAs(fence, state, { kind: "failed", failure: port.capacityFailure("host.capacity.publicationBatch") }) ?? assert.fail();
  }
  const most = needed(fence, state);
  assert.ok(most > told - 40, String([told, most]));
  assert.ok(Math.abs(most - needed(fenceOf(state), state)) <= 1);
});

/** The evaluation that asks `events` starts of each of two deployments, their names long, once scanned. */
const evaluating = (events: number): State => population.answer(port, frame,
  scanning(1_024, { kind: "evaluateConditions", commandId: longestStarts, variables: variablesOf(20_000) }, "evaluateConditions"),
  { kind: "conditionalStarts", starts: startsOf(2).map(({ deploymentId, summary }) => ({ deploymentId, summary, startEvents: Array.from({ length: events }, (_, at) => startEvent(at)) })) },
  populationCapacity.receivers);

// A walk takes every receiver for one that commits, so it ends where that many entries fill the answer.
for (const [name, begin, short, first] of [
  ["an evaluation whose first 200 starts pass", () => evaluating(400), 200, { kind: "passed" }],
  ["a cascade whose first 150 starts fail", () => cascading(200, snapshotOf(2, 400)), 150, { kind: "identityInUse" }],
] as const) {
  test(`${name} goes on past the end of its walk, and the fence tells after every receiver whether the ingress can carry it`, () => {
    let state = begin();
    const fence = fenceOf(state);
    const told = carry.fanOutWalk(port, frame, state.current!).freed.length;
    const registered = carry.widestCounts(state, updateBudget.perRun);
    const outcomes = new Set<boolean>();
    let count = 0;
    for (; ; count += 1) {
      const next = reachedAs(fence, state, count < short ? first : committed);
      if (next === null) break;
      state = next;
      const fits = fence.fits(state);
      outcomes.add(fits);
      // The fence counts each shard and what the ingress remembers of thrown Signals at their widest, and spares a few bytes for digits.
      const wide = { ...state, registered, notices: widestNotices as unknown as State["notices"] };
      const carried = carry.fittedIngress(port, fits ? frame : { ...frame, continuationBytes: frame.continuationBytes - 3 * countedDigits }, fits ? state : wide);
      assert.equal(carried !== null, fits, `after ${String(count + 1)}`);
    }
    assert.ok(count > told, String([count, told]));
    assert.deepEqual([...outcomes].sort(), [false, true]);
  });
}

/** The least continuation bound at which the fence that `fenceIn` brings there can carry `state`. */
function leastBound(fenceIn: (bounded: typeof frame) => Fence, state: State): number {
  let [lacks, fits] = [0, frame.continuationBytes];
  while (fits - lacks > 1) {
    const middle = Math.floor((lacks + fits) / 2);
    if (fenceIn({ ...frame, continuationBytes: middle }).fits(state)) fits = middle;
    else lacks = middle;
  }
  return fits;
}

// A rebuild runs no validator, so a fence that kept what one measured would weigh a state otherwise there, by the digits the counts gained.
for (const [name, outcomes] of [
  ["the walk of the first receiver a Run reaches", [committed]],
  ["what a receiver that failed left unmeasured", [{ kind: "failed", failure: port.capacityFailure("host.capacity.publicationBatch") }, committed]],
] as const) {
  test(`an Update whose validator asks the fence leaves it as it was: ${name}`, () => {
    const begun = (state: State): State => population.advance(port, frame, state, 1)[0];
    let state = begun(scanned(36, 85, 130));
    const least: (readonly number[])[] = [];
    // Within these the counts gain a digit.
    for (let receiver = 0; receiver < 12; receiver += 1) {
      const states = [state];
      for (const outcome of outcomes) states.push(begun(reachedAs(fenceOf(states.at(-1)!), states.at(-1)!, outcome) ?? assert.fail()));
      least.push([true, false].map((validates) => leastBound((bounded) => {
        const fence = new RunFence(port, bounded, state, () => noLoad);
        for (const [index, outcome] of outcomes.entries()) {
          // The main loop asks before each receiver but the first of a Run that goes on with a fan-out.
          if (index > 0 || outcomes.length > 1) fence.rollsBefore(states[index]!);
          if (validates && index === outcomes.length - 1) fence.admits(states[index]!, noLoad, "other");
          // Of the states themselves, since the walk goes on with the object it was told.
          fence.reachedNext(states[index]!, states[index + 1]!, outcome.kind === "committed");
        }
        return fence;
      }, states.at(-1)!)));
      state = begun(reached(fenceOf(state), state));
    }
    assert.deepEqual(least.map(([asked]) => asked), least.map(([, unasked]) => unasked));
  });
}

test("what the ingress comes to remember of failed receivers and cut Signals while a fan-out goes on lengthens nothing that was judged before", () => {
  const state = scanned(36, 85);
  const failure = { deploymentId: 1, code: "unknown-variable", atMs: 1, senderId: "S".repeat(300), receiver: { kind: "waits" as const, processInstanceId: "R".repeat(300) } };
  const failed = Array.from({ length: noticesKept }, (_, index) => ({ ...failure, elementId: `Catch_${String(index)}` })).reduce(withFailedSignal, noNotices);
  const beside = (notices: typeof failed) => carry.besideFanOutBytes(frame, { ...state, notices }, state.registered);
  assert.equal(beside(failed), beside(noNotices));
  assert.equal(beside(withCutSignals(failed, ["C".repeat(900)], 1, [])), beside(noNotices));
  assert.ok(carry.ingressContinuationBytes(port, frame, { ...state, notices: failed }) - carry.ingressContinuationBytes(port, frame, state) > 4_000, "they lengthen the carry");
});

test("the next Run begins while the room of a deployment under way is still left", async () => {
  const held = 9_000;
  const admission = { ...frame, continuationBytes: frame.continuationBytes - held };
  // The queue stops short of the room of the Signals the ingress may come to remember, so this command is as much larger.
  let state = starting(38_000);
  const fence = fenceOf(state);
  await accept(fence, 1_780);
  const rolls = { plain: -1, held: -1 };
  for (let index = 0; index < startCount && rolls.plain < 0; index += 1) {
    if (rolls.held < 0 && fence.rollsBefore(state, admission)) {
      rolls.held = index;
      assert.notEqual(carry.fittedIngress(port, admission, state), null, "it can still carry the state once the deployment landed");
    }
    if (fence.rollsBefore(state)) rolls.plain = index;
    state = reached(fence, state);
  }
  assert.ok(rolls.held > 0 && rolls.held < rolls.plain, JSON.stringify(rolls));
});

test("the Run holds a fan-out exactly while its Updates last for the receivers still needed, and others leave one more for each", async () => {
  const state = scanned(36, 85);
  const fence = fenceOf(state);
  const most = needed(fence, state);
  await accept(fence, updates - 3 * most);
  assert.equal(fence.lacks(state, 0, noLoad, "other"), null);
  assert.equal(fence.lacks(state, 1, noLoad, "other"), fanOutCapacityCode);
  await accept(fence, most);
  assert.equal(fence.lacks(state, 0, noLoad, "receiver"), null);
  assert.equal(fence.lacks(state, 1, noLoad, "receiver"), fanOutCapacityCode);
  const next = reached(fence, state);
  await accept(fence, updateBudget.receiver);
  assert.equal(fence.lacks(next, 0, noLoad, "receiver"), null, "a receiver reached keeps the invariant");
  assert.equal(updateBudget.resumed + 945 * updateBudget.receiver, updates);
});

test("a state that needs more receivers than the Run has Updates for is told, whatever lengthened it", async () => {
  const state = scanned(36, 85);
  const fence = fenceOf(state);
  const most = needed(fence, state);
  await accept(fence, updates - 3 * most);
  const longer: readonly State[] = [
    { ...state, queue: [...state.queue, { kind: "emit", ticket: null, reference: { workflowId: "w".repeat(300), revision: 1, commandId: "c".repeat(300), count: 1, digest: "" } }] },
    { ...state, currentIds: Array.from({ length: 200 }, (_, index) => index) },
  ];
  for (const candidate of longer) assert.equal(fence.lacks(candidate, 0, noLoad, "other"), fanOutCapacityCode);
  const registered = withRegistered(state, 255, { count: 1_024, keys: 60_000, version: 9 });
  assert.ok(needs(fence, registered, most), "a shard's count is held at its widest");
});

/** What the write of the widest answer takes, which stands in the Activity's request and in its result. */
const record = { bytes: 2 * chainCapacity.queryBytes + 1_024, events: 6 };

test("the next receiver is reached exactly while the Run's history holds it and the answer's record after it", () => {
  const state = scanned(36, 85);
  const delivery = { deliver: "x".repeat(500) };
  const lacksNext = (bytes: number, events: number) => fenceOf(state, { bytes, events }).lacksNext(delivery, state);
  const bytes = historyBudget.bytes - record.bytes - receiverLoad.each.bytes - canonicalBytes(delivery);
  const events = historyBudget.events - record.events - receiverLoad.each.events;
  assert.equal(lacksNext(bytes, events), null);
  assert.equal(lacksNext(bytes + 1, events), historyBudgetCode);
  assert.equal(lacksNext(bytes, events + 1), historyBudgetCode);
});

test("a page is read and a receiver reached exactly while the history holds the read that closes the cascade behind them", () => {
  const wide = (name: string) => ({ address: { tag: SignalAddressTag.Named, name }, variables: variablesOf(9_000), businessKey: null,
    origin: { processInstanceId: "A", element: "Throw", activation: 1 }, issuer: null }) as unknown as Wire;
  const [first, thrown] = [population.advance(port, frame, scanning(1_024), 1)[0], [wide("S-0"), wide("S-1")]];
  const scan = population.answer(port, frame, first, { kind: "signalScan", chains: [waiting("A", "w"), waiting("B", "v")], starts: [] }, populationCapacity.receivers);
  const [delivering] = population.advance(port, frame, scan, 1);
  const cascade = population.answer(port, frame, delivering, { kind: "reached", outcome: { kind: "committed", instanceId: "A", intents: thrown } }, populationCapacity.receivers);
  const ahead = population.thrownAhead(port, cascade);
  assert.deepEqual(ahead.map((signal) => (signal.address as { readonly name: string }).name), ["S-0", "S-1"], "and not past the next receiver");
  const holds = (bytes: number) => fenceOf(cascade, { bytes, events: 0 }).scanHolds(cascade, 1_000, 6);
  const room = historyBudget.bytes - 1_000 - closingBytes(frame.population, cascade.currentIds, ahead);
  assert.ok(room < historyBudget.bytes - 19_000);
  assert.deepEqual([holds(room), holds(room + 1)], [true, false]);
  const within = (bytes: number) => fenceOf(interrupted(cascade), { bytes, events: 0 }).scanHolds(interrupted(cascade), 1_000, 6);
  assert.deepEqual([within(room), within(room + 1)], [true, false], "a hand-off that goes first leaves that read its room");
  // The first Signal reaches a start; before it is made, the second still waits to be looked up.
  const reaching = population.answer(port, frame, cascade, snapshotOf(1), populationCapacity.receivers);
  const behind = population.thrownAhead(port, reaching);
  assert.deepEqual(behind.map((signal) => (signal.address as { readonly name: string }).name), ["S-1"]);
  const lacks = (bytes: number) => fenceOf(reaching, { bytes, events: 0 }).lacksNext({}, reaching);
  const left = historyBudget.bytes - record.bytes - receiverLoad.each.bytes - 2 - closingBytes(frame.population, reaching.currentIds, behind);
  assert.deepEqual([lacks(left), lacks(left + 1)], [null, historyBudgetCode]);
});

test("without a fan-out too an Update is taken exactly while the history holds it beside all that is under way", async () => {
  const state = { ...idle, deployments: 1, currentIds: [1] };
  const deployment = { bytes: 361_413, events: 480 };
  const admits = (bytes: number, events: number) => fenceOf(state, { bytes, events }).admits(state, deployment, "other");
  const [bytes, events] = [historyBudget.bytes - deployment.bytes - closingBytes(frame.population, state.currentIds, []), historyBudget.events - deployment.events];
  assert.deepEqual([admits(bytes, events), admits(bytes + 1, events), admits(bytes, events + 1), admits(historyBudget.bytes - 1, 300)], [true, false, false, false]);
  const busy = fenceOf(state, { bytes: bytes - 1_000, events: 0 });
  const [page, narrow] = [{ bytes: 1_001, events: 0 }, { bytes: 1_000, events: 0 }];
  assert.equal(await busy.holding(narrow, () => busy.admits(state, deployment, "other")), true);
  assert.equal(await busy.holding(page, () => busy.admits(state, deployment, "other")), false, "an action of the driver keeps its room");
  assert.equal(busy.admits(state, deployment, "other"), true, "until it settles");
});

test("a broadcast that a hand-off interrupts and that is sent again joins the one in flight", () => {
  const state = scanned(36, 85, 2);
  for (const each of [state, interrupted(state)]) assert.deepEqual(enqueue(each, recall.commandId, "broadcast", recall), { state: each, ticket: null });
});

for (const [name, stateOf] of [["", (state: State) => state], [" of a broadcast that a hand-off interrupts", interrupted]] as const) test(`the Run's history is kept for the receivers still needed${name}, the addresses they may register, the answer's record in its request and its result, and what its handlers may write`, async () => {
  const broadcast = scanned(36, 85);
  const state = stateOf(broadcast);
  const receivers = needed(fenceOf(state), state);
  // The hand-off counts as one more, and takes what it added to the carry with it.
  assert.equal(receivers - needed(fenceOf(broadcast), broadcast), state === broadcast ? 0 : 1);
  const kept = record.bytes + receiverLoad.addresses + receivers * (receiverLoad.each.bytes + canonicalBytes(broadcast.current!.item));
  const program = { bytes: historyBudget.bytes - kept, events: 0 };
  assert.equal(fenceOf(state, program).lacks(state, 0, noLoad, "receiver"), null);
  assert.equal(fenceOf(state, program).lacks(state, 1, { bytes: 1, events: 0 }, "receiver"), historyBudgetCode);
  const events = { bytes: 0, events: historyBudget.events - record.events - receivers * receiverLoad.each.events };
  assert.equal(fenceOf(state, events).lacks(state, 0, noLoad, "receiver"), null);
  assert.equal(fenceOf(state, events).lacks(state, 1, { bytes: 0, events: 1 }, "receiver"), historyBudgetCode);
  const handling = fenceOf(state, program);
  await handling.accept({ bytes: 1, events: 0 }, () => assert.equal(handling.lacks(state, 0, noLoad, "receiver"), historyBudgetCode));
  assert.equal(handling.lacks(state, 0, noLoad, "receiver"), null);
});

test("a fresh Run holds 203 receivers of a 64 KiB broadcast, the addresses of a whole population beside them, and no more", () => {
  const most = 203;
  const lacks = (receivers: number) => {
    const state = scanned(36, 85, receivers);
    const { current } = state;
    assert.ok(current?.item.kind === "command");
    const empty = { ...current.item, command: "" };
    const item = { ...empty, command: "x".repeat(65_536 - canonicalBytes(empty)) } as unknown as typeof current.item;
    assert.equal(canonicalBytes(item), 65_536);
    // No state is ever carried within this bound, so every receiver is needed.
    const uncarried = { ...frame, continuationBytes: 1 };
    const fence = new RunFence(port, uncarried, state, () => ({ bytes: chainCapacity.continuationBytes + 1_024, events: 6 }));
    return fence.lacks({ ...state, current: { ...current, item } }, 0, noLoad, "receiver");
  };
  assert.deepEqual([lacks(most), lacks(most + 1)], [null, historyBudgetCode]);
});

test("the Run's history is kept for opening the registry shard of each receiver still needed, as far as there are any not open", () => {
  const open = scanned(36, 85);
  const receivers = needed(fenceOf(open), open);
  /** The most of `kind` the Run may have written and still hold `state`'s fan-out, and its next receiver. */
  const most = (state: State, kind: "bytes" | "events", lacks: (fence: Fence) => string | null) => {
    let [held, refused]: [number, number] = [0, historyBudget[kind]];
    while (refused - held > 1) {
      const middle = Math.floor((held + refused) / 2);
      if (lacks(fenceOf(state, { ...noLoad, [kind]: middle })) === null) held = middle;
      else refused = middle;
    }
    return held;
  };
  for (const kind of ["bytes", "events"] as const) {
    for (const closed of [1, 4]) {
      const state = { ...open, shards: { ...open.shards, registry: open.shards.registry.slice(0, -1) + (closed === 1 ? "H" : "A") } };
      const fanOut = most(open, kind, (fence) => fence.lacks(open, 0, noLoad, "receiver")) - most(state, kind, (fence) => fence.lacks(state, 0, noLoad, "receiver"));
      assert.equal(fanOut, Math.min(receivers, closed) * receiverLoad.opening[kind], `${String(closed)} closed, ${kind}`);
      const next = most(open, kind, (fence) => fence.lacksNext({}, open)) - most(state, kind, (fence) => fence.lacksNext({}, state));
      assert.equal(next, receiverLoad.opening[kind], `the next receiver, ${kind}`);
    }
  }
});

test("the widest registration a population holds stands within the addresses kept for it", () => {
  const key = (index: number) => ({ message: { channel: String(index).padStart(32, "0"), name: String(index).padStart(32, "f") } });
  const addresses = Array.from({ length: 1_000 }, (_, index) => key(index));
  assert.ok(canonicalBytes(addresses) <= receiverLoad.addresses / 4 / populationCapacity.addressKeys * addresses.length + 2);
  assert.ok(loads.register({ addresses }).bytes >= 2 * canonicalBytes(addresses));
});
