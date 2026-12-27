/**
 * What a Run of the ingress keeps for the fan-out in flight and takes beside it (`RunFence`), for a broadcast to 1,000
 * receivers beside a queue that holds all the ingress admits.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Order, orderInstances, orderProgram, recall } from "./fixtures/order-burst.ts";
import { advancedPastRecords } from "./fixtures/records.ts";
import type { JsonValue, Wire } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { historyBudget } = await load("population-history") as typeof import("../src/population-history.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort: port } = await load("population-port") as typeof import("../src/population-port.ts");
const population = await load("population") as typeof import("../src/population.ts");
const carry = await load("population-carry") as typeof import("../src/population-carry.ts");
const { RunFence, loads, receiverLoad, updateBudget } = await load("population-fence") as typeof import("../src/population-fence.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { fanOutCapacityCode, historyBudgetCode, populationCapacity } = population;

const frame = { population: "P", config: { scheduling: Scheduling.Durable, effectStartToCloseMs: 60_000, historyEventBudget: null },
  rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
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

/** The ingress once it scanned the broadcast's 1,000 receivers, beside a queue filled with what it admits. */
function scanned(identityLength: number, workflowIdLength: number): State {
  const enqueue = (state: State, commandId: string, kind: "broadcast" | "publish", command: JsonValue) =>
    population.enqueueCommand(frame, state, commandId, kind, command, digest, []);
  const first = enqueue({ ...population.emptyIngress, identityBytes: identityLength, identifierBytes: 20 }, "recall", "broadcast", recall);
  assert.ok("state" in first);
  let [state] = advancedPastRecords(population, port, frame, first.state, 1);
  for (let bytes = 60_000, index = 0; bytes >= 1;) {
    const queued = enqueue(state, `q${String(index)}`, "publish", { pad: "x".repeat(bytes) });
    if ("state" in queued) [state, index] = [queued.state, index + 1];
    else bytes = Math.floor(bytes / 2);
  }
  const chains = Array.from({ length: populationCapacity.receivers }, (_, index) => {
    const instanceId = String(index).padStart(identityLength, "I");
    return { workflowId: String(index).padEnd(workflowIdLength, "w"), instanceId, refusesVariables: false,
      receivers: [JSON.parse(receiver.replaceAll("recalled_0", instanceId)) as Wire] };
  });
  return population.answer(port, frame, state, { kind: "signalScan", chains, starts: [] }, populationCapacity.receivers);
}

const noLoad = { bytes: 0, events: 0 };
const fenceOf = (state: State, used = noLoad) => new RunFence(port, frame, state, () => used);
type Fence = ReturnType<typeof fenceOf>;
const accept = async (fence: Fence, count: number) => {
  for (let index = 0; index < count; index += 1) await fence.accept(noLoad, () => undefined);
};
/** `state` once the next receiver committed and threw nothing. */
function reached(fence: Fence, state: State): State {
  const [next, action] = population.advance(port, frame, state, 1);
  assert.ok(action?.kind === "deliver");
  const after = population.answer(port, frame, next, { kind: "reached", outcome: { kind: "committed", instanceId: "", intents: [] } },
    populationCapacity.receivers);
  fence.reachedNext(next, after);
  return after;
}

for (const [identityLength, workflowIdLength] of [[36, 85], [36, 1_000], [100, 400]] as const) {
  test(`identities of ${String(identityLength)} and Workflow IDs of ${String(workflowIdLength)}: the need falls by one with each receiver reached, and at none the ingress can carry the fan-out`, () => {
    let state = scanned(identityLength, workflowIdLength);
    const fence = fenceOf(state);
    const needed = fence.needed(state);
    assert.ok(needed > 500, String(needed));
    for (let index = 0; index < needed; index += 1) {
      state = reached(fence, state);
      assert.equal(fence.needed(state), needed - index - 1);
    }
    assert.notEqual(carry.fittedIngress(port, frame, state), null);
    assert.ok(fenceOf(state).needed(state) <= 1, "a walk begun here tells the same");
  });
}

test("the Run holds a fan-out exactly while its Updates last for the receivers still needed, and others leave one more for each", async () => {
  const state = scanned(36, 85);
  const fence = fenceOf(state);
  const needed = fence.needed(state);
  const free = updateBudget.perRun - updateBudget.margin;
  await accept(fence, free - 3 * needed);
  assert.equal(fence.lacks(state, 0, noLoad, "other"), null);
  assert.equal(fence.lacks(state, 1, noLoad, "other"), fanOutCapacityCode);
  await accept(fence, needed);
  assert.equal(fence.lacks(state, 0, noLoad, "receiver"), null);
  assert.equal(fence.lacks(state, 1, noLoad, "receiver"), fanOutCapacityCode);
  const next = reached(fence, state);
  await accept(fence, updateBudget.receiver);
  assert.equal(fence.lacks(next, 0, noLoad, "receiver"), null, "a receiver reached keeps the invariant");
  assert.equal(updateBudget.resumed + 945 * updateBudget.receiver, free);
});

test("a state that needs more receivers than the Run has Updates for is told, whatever lengthened it", async () => {
  const state = scanned(36, 85);
  const fence = fenceOf(state);
  await accept(fence, updateBudget.perRun - updateBudget.margin - 3 * fence.needed(state));
  const longer: readonly State[] = [
    { ...state, queue: [...state.queue, { kind: "emit", ticket: null, reference: { workflowId: "w".repeat(300), revision: 1, commandId: "c".repeat(300), count: 1, digest: "" } }] },
    { ...state, currentIds: Array.from({ length: 200 }, (_, index) => index) },
  ];
  for (const candidate of longer) assert.equal(fence.lacks(candidate, 0, noLoad, "other"), fanOutCapacityCode);
  const registered = population.withRegistered(state, 255, { count: 1_024, keys: 60_000, version: 9 });
  assert.equal(fence.needed(registered), fence.needed(state), "a shard's count is held at its widest");
});

/** What the write of the widest answer takes, which stands in the Activity's request and in its result. */
const record = { bytes: 2 * chainCapacity.queryBytes + 1_024, events: 6 };

test("the next receiver is reached exactly while the Run's history holds it and the answer's record after it", () => {
  const state = scanned(36, 85);
  const delivery = { deliver: "x".repeat(500) };
  const lacksNext = (bytes: number, events: number) => fenceOf(state, { bytes, events }).lacksNext(delivery);
  const bytes = historyBudget.bytes - record.bytes - receiverLoad.each.bytes - canonicalBytes(delivery);
  const events = historyBudget.events - record.events - receiverLoad.each.events;
  assert.equal(lacksNext(bytes, events), null);
  assert.equal(lacksNext(bytes + 1, events), historyBudgetCode);
  assert.equal(lacksNext(bytes, events + 1), historyBudgetCode);
});

test("the Run's history is kept for the receivers still needed, the addresses they may register, the answer's record in its request and its result, and what its handlers may write", async () => {
  const state = scanned(36, 85);
  const receivers = fenceOf(state).needed(state);
  const kept = record.bytes + receiverLoad.addresses + receivers * (receiverLoad.each.bytes + canonicalBytes(state.current!.item));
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

test("the widest registration a population holds stands within the addresses kept for it", () => {
  const key = (index: number) => ({ message: { channel: String(index).padStart(32, "0"), name: String(index).padStart(32, "f") } });
  const addresses = Array.from({ length: 1_000 }, (_, index) => key(index));
  assert.ok(canonicalBytes(addresses) <= receiverLoad.addresses / 4 / populationCapacity.addressKeys * addresses.length + 2);
  assert.ok(loads.register({ addresses }).bytes >= 2 * canonicalBytes(addresses));
});
