/**
 * A broadcast reaches every receiver its scan found or none: one whose answer has no room for what each of them commits
 * with is refused before its first receiver (CIB-LIM-0144). A hand-off's cascade is refused by nobody, so it stops.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { SignalAddressTag, type FanOutMachine, type Program, type State } from "@bpmn-lean/kernel";

import { Order, orderInstances, orderProgram, recall } from "./fixtures/order-burst.ts";
import { answeredAndRecorded, advancedPastRecords } from "./fixtures/records.ts";
import type { PopulationChain } from "../src/population-memory.ts";
import type { JsonValue, Wire } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { historyBudget } = await load("population-history") as typeof import("../src/population-history.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort: port } = await load("population-port") as typeof import("../src/population-port.ts");
const { MemoryPopulation, heldChains } = await load("population-memory") as typeof import("../src/population-memory.ts");
const population = await load("population") as typeof import("../src/population.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { cutSignalsKept, emptyIngress, fanOutCapacityCode, populationCapacity } = population;
const { ingressContinuationBytes, restingIngressBytes } = await load("population-carry") as typeof import("../src/population-carry.ts");

const frame = { population: "P", config: { scheduling: Scheduling.External, historyEventBudget: null },
  rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
type Ingress = import("../src/population.ts").IngressState<FanOutMachine>;
type Scan = import("../src/population.ts").SignalScan;
interface Resolution { readonly kind: string; readonly code?: string; readonly entries?: readonly { readonly kind: string; readonly code?: string }[] }

const program = kernelPort.decodeProgram(await orderProgram(Order.Recalled));
const receiver = (() => {
  const [{ start } = assert.fail()] = orderInstances(0, 1);
  const started = kernelPort.step(program, null, kernelPort.decodeStimulus(start).input);
  assert.ok(started.committed);
  const [first] = port.signalReceivers(program, started.state,
    port.emissionAddress(port.broadcastEmission(port.decodeCommand("broadcast", recall).command)), null);
  return JSON.stringify(first);
})();

/** Identities as wide as the default bound admits, but for the few bytes a test adds. */
const identity = (index: number, length = 1_000) => String(index).padStart(length, "I");
const waiting = (identities: readonly string[]): Scan => ({ kind: "signalScan", starts: [], chains: identities.map((instanceId, index) =>
  ({ workflowId: `w${String(index)}`, instanceId, refusesVariables: false, receivers: [JSON.parse(receiver.replaceAll("recalled_0", instanceId)) as Wire] })) });

/** The state's fan-out run to its end over `scan`, each receiver committing and throwing nothing, and how many it reached. */
function run(initial: Ingress, scan: Scan, meanwhile: (state: Ingress) => Ingress = (state) => state): { readonly resolution: Resolution; readonly reached: number; readonly state: Ingress } {
  let state = initial;
  for (let reached = 0; ;) {
    const [next, action] = advancedPastRecords(population, port, frame, state, 1);
    if (action === null) {
      const settled = next.ledger.at(-1);
      assert.ok(settled !== undefined);
      const resolution = settled.kind === "command" ? settled.answer.resolution : { kind: "emit", entries: settled.entries };
      return { resolution: resolution as unknown as Resolution, reached, state: next };
    }
    let given: import("../src/population.ts").Answer;
    switch (action.kind) {
      case "scanSignal":
      case "scanSnapshot": given = scan; break;
      case "readIntents": given = { kind: "intents", instanceId: "thrower", intents: [thrown] }; break;
      case "settleEmit": given = { kind: "settled" }; break;
      case "deliver":
      case "start":
        reached += 1;
        given = { kind: "reached", outcome: { kind: "committed", instanceId: "", intents: [] } };
        break;
      default: assert.fail(action.kind);
    }
    state = answeredAndRecorded(population, port, frame, next, given, populationCapacity.receivers);
    if (reached === 1) state = meanwhile(state);
  }
}
const thrown = { address: { tag: SignalAddressTag.Named, name: "orders-recalled" }, variables: [], businessKey: null,
  origin: { processInstanceId: "thrower", element: "Throw", activation: 1 }, issuer: null } as unknown as Wire;

const resting: Ingress = { ...emptyIngress, identityBytes: 1_024, identifierBytes: 20 };
function broadcast(scan: Scan, commandId = "recall", meanwhile?: (state: Ingress) => Ingress) {
  const queued = population.enqueueCommand(frame, resting, commandId, "broadcast", { ...recall, commandId }, "d".repeat(64), []);
  assert.ok("state" in queued);
  return run(queued.state, scan, meanwhile);
}

const refusal = { kind: "rejected", code: fanOutCapacityCode };
/** Whether the broadcast was refused; one that was not reached all `count` receivers, and one that was reached none. */
function refused({ resolution, reached }: Pick<ReturnType<typeof run>, "resolution" | "reached">, count: number, kind: string): boolean {
  if (resolution.kind === "rejected") {
    assert.deepEqual([resolution, reached], [refusal, 0]);
    return true;
  }
  assert.equal(reached, count);
  assert.deepEqual(resolution.entries?.map((entry) => entry.kind), Array.from({ length: count }, () => kind));
  return false;
}

test("a broadcast reaches all of its waiting receivers or none, whichever their number", () => {
  const outcomes = Array.from({ length: 16 }, (_, index) => 165 + index).map((count) =>
    refused(broadcast(waiting(Array.from({ length: count }, (_, index) => identity(index)))), count, "delivered"));
  assert.deepEqual([...new Set(outcomes)], [false, true], "those with room for every receiver are the smaller ones");
  assert.deepEqual(outcomes, [...outcomes].sort((left, right) => Number(left) - Number(right)));
});

const starts = (count: number): Scan => ({ kind: "signalScan", chains: [], starts: Array.from({ length: count }, (_, index) => {
  const registered = port.registerSummary(port.emptyRegistry, index + 1, port.deploymentSummary(program), 0);
  assert.ok("summary" in registered);
  return { deploymentId: index + 1, refusesVariables: false, summary: registered.summary, receivers: [port.startReceiver(index + 1, "Start")] };
}) });

test("a broadcast reaches all of the starts its scan found or none, their identities embedding its command's", () => {
  const outcomes = Array.from({ length: 24 }, (_, index) => 160 + index).map((count) =>
    refused(broadcast(starts(count), "c".repeat(980)), count, "started"));
  assert.deepEqual([...new Set(outcomes)], [false, true]);
});

test("starts whose identities pass the bound take the room of the failure each records", () => {
  const { resolution, reached } = broadcast(starts(300), "c".repeat(1_020));
  assert.equal(reached, 0);
  assert.deepEqual(resolution.entries?.map((entry) => entry.code), Array.from({ length: 300 }, () => population.instanceIdentityBoundCode));
});

test("a start is judged by the identity bound of its scan, though a deployment of a wider one registers meanwhile", () => {
  const scan: Scan = { ...starts(300), chains: waiting(["A"]).chains };
  const { resolution, reached } = broadcast(scan, "c".repeat(1_015), (state) => ({ ...state, identityBytes: 4_096 }));
  assert.equal(reached, 1);
  assert.deepEqual(resolution.entries?.map((entry) => entry.code), [undefined, ...Array.from({ length: 300 }, () => population.instanceIdentityBoundCode)]);
});

test("the widest broadcast taken reaches all of its receivers though a deployment of longer identifiers registers meanwhile", () => {
  /** 160 receivers whose identities take 160,000 bytes and `bytes` more, spread evenly. */
  const padded = (bytes: number) =>
    waiting(Array.from({ length: 160 }, (_, index) => identity(index, 1_000 + Math.floor(bytes / 160) + (index < bytes % 160 ? 1 : 0))));
  let [taken, not] = [0, 160 * 200];
  assert.ok(refused(broadcast(padded(not)), 160, "delivered"));
  while (not - taken > 1) {
    const middle = Math.floor((taken + not) / 2);
    if (refused(broadcast(padded(middle)), 160, "delivered")) not = middle;
    else taken = middle;
  }
  const widened = broadcast(padded(taken), "recall", (state) => ({ ...state, identifierBytes: chainCapacity.elementIdentifierBytes + 2 }));
  assert.equal(refused(widened, 160, "delivered"), false);
});

test("a hand-off's cascade past its answer's room reaches the receivers that fit and settles", () => {
  const offered = population.enqueueEmit(frame, resting, { workflowId: "W", revision: 1, commandId: "own", count: 1, digest: "" }, []);
  assert.ok("state" in offered);
  const { resolution, reached } = run(offered.state, waiting(Array.from({ length: 180 }, (_, index) => identity(index))));
  assert.ok(reached > 160 && reached < 180, String(reached));
  assert.equal(resolution.entries?.length, reached + 1);
  assert.equal(resolution.entries?.at(-1)?.code, fanOutCapacityCode);
});

/** `state` once chain `workflowId` handed over a Signal for which `count` instances wait, and how many it reached. */
function handedOff(state: Ingress, workflowId: string, count: number, identityLength?: number) {
  const offered = population.enqueueEmit(frame, state, { workflowId, revision: 1, commandId: "own", count: 1, digest: "" }, []);
  assert.ok("state" in offered);
  return run(offered.state, waiting(Array.from({ length: count }, (_, index) => identity(index, identityLength))));
}

test("a hand-off whose Signal leaves waiting instances out is remembered with its thrower and how many it reached, and a whole one is not", () => {
  const whole = handedOff(resting, "whole", 20);
  assert.deepEqual([whole.reached, whole.state.cutSignals], [20, []]);
  const wide = handedOff(whole.state, "wide", 180);
  const capped = handedOff(wide.state, "capped", populationCapacity.receivers + 1, 8);
  assert.equal(capped.reached, populationCapacity.receivers);
  // Its own cap and the kernel's are the same number, and then the kernel's stop stands.
  assert.deepEqual(capped.state.cutSignals.map(({ workflowId, reached }) => [workflowId, reached]), [["wide", wide.reached], ["capped", capped.reached]]);
  assert.ok(capped.state.cutSignals.every(({ atMs }) => atMs === 1));
});

test("the ingress remembers the newest cut Signals alone, and what it measures at rest never grows with them", () => {
  const thrower = (index: number) => `bpmn-process-sha256:${String(index).padStart(64, "0")}`;
  const bytes = ({ ledger: _ledger, ...state }: Ingress) => restingIngressBytes(frame, { ...state, ledger: [] } as Ingress);
  let state = resting;
  for (let index = 0; index <= cutSignalsKept; index += 1) state = handedOff(state, thrower(index), 180).state;
  assert.deepEqual(state.cutSignals.map(({ workflowId }) => workflowId), Array.from({ length: cutSignalsKept }, (_, index) => thrower(index + 1)));
  assert.equal(bytes(state), bytes({ ...state, cutSignals: [] }));
  const widest = state.cutSignals.map((cut) => ({ ...cut, atMs: Number.MAX_SAFE_INTEGER, reached: populationCapacity.receivers, code: "population-cascade-bound" }));
  assert.ok(ingressContinuationBytes(port, frame, { ...state, cutSignals: widest }) <= bytes(state) + canonicalBytes(state.ledger));
});

test("a memory population refuses the broadcast alike, leaves every instance waiting and answers a repeat the same", () => {
  const chains = new Map<string, PopulationChain<Program, State>>();
  const memory = new MemoryPopulation(port, kernelPort.hostView, populationCapacity.receivers, heldChains(chains), frame);
  memory.deploy("d", "digest", program, 0);
  const begin = (count: number) => {
    for (let index = chains.size; index < count; index += 1) {
      const instanceId = identity(index);
      const [{ start } = assert.fail()] = orderInstances(0, 1);
      const started = kernelPort.step(program, null, kernelPort.decodeStimulus({ ...start as object, instanceId } as JsonValue).input);
      assert.ok(started.committed);
      chains.set(instanceId, { deploymentId: 1, program, state: started.state });
      memory.committed(instanceId, 1, program, started.state, instanceId);
    }
  };
  begin(180);
  const held = new Map(chains);
  /** The instances that took a step since, each of which holds another state object. */
  const stepped = () => [...chains].filter(([id, { state }]) => held.get(id)?.state !== state).length;
  const send = (commandId: string) => {
    const answered = memory.command(commandId, "broadcast", { ...recall, commandId }, commandId, 1);
    assert.ok("answer" in answered);
    return (answered.answer as unknown as { readonly resolution: Resolution }).resolution;
  };
  assert.deepEqual(send("wide"), refusal);
  assert.equal(stepped(), 0, "no instance took a step");
  for (const instanceId of [...chains.keys()].slice(160)) {
    const { deploymentId, state } = chains.get(instanceId)!;
    memory.committed(instanceId, deploymentId, program, { ...state, status: "cancelled" as State["status"] }, "cancel");
    chains.delete(instanceId);
  }
  assert.deepEqual(send("wide"), refusal, "the first answer stands");
  assert.deepEqual(send("fits").entries?.map((entry) => entry.kind), Array.from({ length: 160 }, () => "delivered"));
  assert.equal(stepped(), 160);
});
