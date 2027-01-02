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
const { emptyIngress, fanOutCapacityCode, populationCapacity } = population;
const { noNotices, noticesKept } = await load("signal-notices") as typeof import("../src/signal-notices.ts");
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

/** What the instances of a cascade do: the instance that threw the Signal to begin with, how many each one throws once reached, and who waits for each one's. */
type Cascade = Readonly<{ thrower: string; throws: Readonly<Record<string, number>>; scans: Readonly<Record<string, Scan>>;
  /** What a receiver answers that commits nothing, by its chain. */
  refuses?: Readonly<Record<string, import("../src/population.ts").ReachAnswer>> }>;

/** The state's fan-out run to its end over `scan`, each receiver committing and throwing nothing but what `cascade` tells, and how many it reached. */
function run(initial: Ingress, scan: Scan, meanwhile: (state: Ingress) => Ingress = (state) => state, cascade: Cascade = { thrower: "thrower", throws: {}, scans: {} }): { readonly resolution: Resolution; readonly reached: number; readonly state: Ingress } {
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
      case "scanSignal": given = scan; break;
      case "scanSnapshot": given = cascade.scans[action.emitter ?? ""] ?? scan; break;
      case "readIntents": given = { kind: "intents", instanceId: cascade.thrower, intents: [thrown] }; break;
      case "settleEmit": given = { kind: "settled" }; break;
      case "deliver":
      case "start":
        reached += 1;
        {
          const instanceId = action.kind === "start" ? action.instanceId : action.workflowId;
          given = { kind: "reached", outcome: cascade.refuses?.[instanceId] ?? { kind: "committed", instanceId, intents: Array.from({ length: cascade.throws[instanceId] ?? 0 }, () => thrown) } };
        }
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
function broadcast(scan: Scan, commandId = "recall", meanwhile?: (state: Ingress) => Ingress, from: Ingress = resting) {
  const queued = population.enqueueCommand(frame, from, commandId, "broadcast", { ...recall, commandId }, "d".repeat(64), []);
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

/** A command whose start at the Event `Start` of a deployment of three digits has a name of 255 bytes, the longest there is. */
const longest = "c".repeat(255 - "start:000::3:100:5:Start".length);

test("a broadcast reaches all of the starts its scan found or none, their identities embedding its command's", () => {
  const outcomes = Array.from({ length: 24 }, (_, index) => 540 + index).map((count) =>
    refused(broadcast(starts(count), longest), count, "started"));
  assert.deepEqual([...new Set(outcomes)], [false, true]);
});

/** A population whose deployments bound an identity below what a started instance's name may take. */
const narrow: Ingress = { ...resting, identityBytes: 252 };

test("starts whose identities pass the bound take the room of the failure each records", () => {
  const { resolution, reached } = broadcast(starts(300), longest, undefined, narrow);
  assert.equal(reached, 0);
  assert.deepEqual(resolution.entries?.map((entry) => entry.code), Array.from({ length: 300 }, () => population.instanceIdentityBoundCode));
});

test("a start is judged by the identity bound of its scan, though a deployment of a wider one registers meanwhile", () => {
  const scan: Scan = { ...starts(300), chains: waiting(["A"]).chains };
  const { resolution, reached } = broadcast(scan, longest, (state) => ({ ...state, identityBytes: 4_096 }), narrow);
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

/** `state` once the chain of the instance `thrower` handed over a Signal for which `count` instances wait, and how many it reached. */
function handedOff(state: Ingress, thrower: string, count: number, identityLength?: number) {
  return cascading(state, crowd(count, identityLength), { thrower, throws: {}, scans: {} });
}

/** `count` instances that wait for the Signal. */
const crowd = (count: number, identityLength?: number): Scan => waiting(Array.from({ length: count }, (_, index) => identity(index, identityLength)));

/** `state` once the chain of `cascade.thrower` handed over a Signal that reaches `scan`, whose receivers throw on as `cascade` tells. */
function cascading(state: Ingress, scan: Scan, cascade: Cascade, commandId = "own") {
  const offered = population.enqueueEmit(frame, state, { workflowId: `chain of ${cascade.thrower}`, revision: 1, commandId, count: 1, digest: "" }, []);
  assert.ok("state" in offered);
  return run(offered.state, scan, undefined, cascade);
}

/** The instances whose Signals the ingress remembers as cut. */
const cutBy = ({ notices }: Ingress) => notices.cut.map(({ processInstanceId }) => processInstanceId);

test("a hand-off whose Signal leaves waiting instances out is remembered with its thrower and how many it reached, and a whole one is not", () => {
  const whole = handedOff(resting, "whole", 20);
  assert.deepEqual([whole.reached, whole.state.notices.cut], [20, []]);
  const wide = handedOff(whole.state, "wide", 180);
  const capped = handedOff(wide.state, "capped", populationCapacity.receivers + 1, 8);
  assert.equal(capped.reached, populationCapacity.receivers);
  // Its own cap and the kernel's are the same number, and then the kernel's stop stands.
  assert.deepEqual(capped.state.notices.cut.map(({ processInstanceId, reached }) => [processInstanceId, reached]), [["wide", wide.reached], ["capped", capped.reached]]);
  assert.ok(capped.state.notices.cut.every(({ atMs }) => atMs === 1));
});

test("of a cascade, the instance whose Signal was cut is remembered, not the first one that threw", () => {
  const relay = waiting(["relay"]);
  // The stand-in's chains are named by position, so the one that throws on is the first of its scan.
  const { state } = cascading(resting, relay, { thrower: "first", throws: { w0: 1 }, scans: { w0: crowd(180) } });
  assert.deepEqual(cutBy(state), ["w0"]);
});

test("a Signal whose receivers were left out because one of them threw on is remembered as well", () => {
  const { state } = cascading(resting, waiting(["another", "behind"]), { thrower: "first", throws: { w0: 1 }, scans: { w0: crowd(180) } });
  assert.deepEqual(cutBy(state), ["first", "w0"], "the one at which it stopped is the newest");
});

test("the Signal of an instance that a Timer or a Message started is remembered with that instance", () => {
  const firing = { commandId: "fire", deploymentId: 1, startEvent: "Start", dueMs: 1 };
  const queued = population.enqueueCommand(frame, { ...resting, deployments: 1, currentIds: [1] }, "fire", "timerStart", firing, "d".repeat(64), []);
  assert.ok("state" in queued);
  const [item] = queued.state.queue;
  const registered = port.registerSummary(port.emptyRegistry, 1, port.deploymentSummary(program), 0);
  assert.ok(item !== undefined && "summary" in registered);
  // As it stands once the start was checked, which a Message's start does as well.
  const checked: Ingress = { ...queued.state, queue: [], current: { item, ordinal: 1, atMs: 1, ...port.decodeCommand("timerStart", firing),
    phase: { kind: "rootStart", deploymentId: 1, startEvent: "Start", instanceId: "daily", request: port.timerStartRequest("daily", "Start"), consumes: null },
    routes: [], reached: 0, summaries: [[1, registered.summary]], named: null, resumes: null } };
  const { state } = run(checked, crowd(180), undefined, { thrower: "none", throws: { daily: 1 }, scans: {} });
  assert.deepEqual(cutBy(state), ["daily"]);
});

test("a Process that a Signal starts and that was left out is a cut Signal too, although every waiting instance was reached", () => {
  const { reached, state } = cascading(resting, { ...crowd(populationCapacity.receivers, 8), starts: starts(1).starts }, { thrower: "sender", throws: {}, scans: {} });
  assert.equal(reached, populationCapacity.receivers);
  assert.deepEqual(state.notices.cut.map(({ processInstanceId, reached: told }) => [processInstanceId, told]), [["sender", populationCapacity.receivers]]);
});

test("a broadcast from outside is no instance's Signal, but what its receivers throw is theirs", () => {
  const queued = population.enqueueCommand(frame, resting, "recall", "broadcast", { ...recall, commandId: "recall" }, "d".repeat(64), []);
  assert.ok("state" in queued);
  const { state } = run(queued.state, waiting(["another", "behind"]), undefined, { thrower: "none", throws: { w0: 1 }, scans: { w0: crowd(180) } });
  assert.deepEqual(cutBy(state), ["w0"]);
});

test("the ingress remembers the newest cut Signals alone, and what it measures at rest never grows with them", () => {
  const bytes = ({ ledger: _ledger, ...state }: Ingress) => restingIngressBytes(frame, { ...state, ledger: [] } as Ingress);
  let state = resting;
  for (let index = 0; index <= noticesKept; index += 1) state = handedOff(state, `thrower ${String(index)}`, 180).state;
  assert.deepEqual(cutBy(state), Array.from({ length: noticesKept }, (_, index) => `thrower ${String(index + 1)}`));
  assert.equal(bytes(state), bytes({ ...state, notices: noNotices }));
  assert.ok(ingressContinuationBytes(port, frame, state) <= bytes(state) + canonicalBytes(state.ledger));
});

/** `state` once the chain of `thrower` handed over a Signal for `scan`, whose receivers answer as `refuses` tells. */
const refusing = (state: Ingress, scan: Scan, refuses: NonNullable<Cascade["refuses"]>, thrower = "thrower", commandId = "own") =>
  cascading(state, scan, { thrower, throws: {}, scans: {}, refuses }, commandId);
const failure = (code: string) => ({ kind: "failed", failure: port.hostRefusal(code), deploymentId: 7 }) as const;

test("each receiver of a thrown Signal that fails is counted at its cause, and one that waits no more is none", () => {
  const { reached, state } = refusing(resting, waiting(["A", "B", "C", "D"]), { w0: failure("one"), w1: { kind: "skipped" }, w2: failure("one"), w3: { kind: "gone" } });
  assert.equal(reached, 4);
  assert.deepEqual(state.notices, { cut: [], failed: [{ deploymentId: 7, elementId: "Await", code: "one", count: 2, firstMs: 1, lastMs: 1, senderId: "thrower",
    receiver: { kind: "waits", processInstanceId: "C" } }] });
  const other = refusing(state, waiting(["E"]), { w0: failure("other") }, "another").state;
  assert.deepEqual(other.notices.failed.map(({ code, count, senderId }) => [code, count, senderId]), [["one", 2, "thrower"], ["other", 1, "another"]]);
});

test("a receiver that fails where its Signal has no room for one entry more is counted as well as the Signal that is cut there", () => {
  const names = Array.from({ length: 180 }, (_, index) => identity(index));
  const { reached, state } = refusing(resting, waiting(names), Object.fromEntries(names.map((_, index) => [`w${String(index)}`, failure("one")])));
  assert.ok(reached < 180);
  assert.deepEqual([state.notices.failed.map(({ count }) => count), state.notices.cut.length], [[reached], 1]);
});

test("a start that is refused for the length of its identity is a failure of the Signal that asked for it", () => {
  const { state } = refusing({ ...resting, identityBytes: 80 }, starts(3), {}, "thrower", "c".repeat(250));
  assert.deepEqual(state.notices.failed.map(({ deploymentId, elementId, code, count, receiver }) => [deploymentId, elementId, code, count, receiver.kind]),
    [1, 2, 3].map((deploymentId) => [deploymentId, "Start", population.instanceIdentityBoundCode, 1, "start"]));
});

test("a thrown Signal that could not ask a lost version leaves one line with its thrower, though it reached everybody who waits", () => {
  const lost = (scan: Scan, first: number, count = 1): Scan => ({ ...scan, lost: { count, first } });
  const line = { deploymentId: 9, elementId: null, code: "host.population.deploymentLost", firstMs: 1, lastMs: 1, receiver: { kind: "mayStart" } };
  const { reached, resolution, state } = refusing(resting, lost(waiting(["A"]), 9, 2), {});
  assert.deepEqual([reached, resolution.entries?.map(({ kind }) => kind), state.notices], [1, ["delivered"], { cut: [], failed: [{ ...line, count: 1, senderId: "thrower" }] }]);
  const nested = cascading(state, waiting(["A"]), { thrower: "first", throws: { w0: 1 }, scans: { w0: lost(waiting([]), 9) } });
  assert.deepEqual(nested.state.notices.failed, [{ ...line, count: 2, senderId: "w0" }], "the instance whose Signal could not ask it, not the first of the cascade");
});

test("what fails for a broadcast from outside is told in its answer alone, but what its receivers throw is theirs", () => {
  const queued = population.enqueueCommand(frame, resting, "recall", "broadcast", { ...recall, commandId: "recall" }, "d".repeat(64), []);
  assert.ok("state" in queued);
  const { state } = run(queued.state, waiting(["A", "B"]), undefined, { thrower: "none", throws: { w0: 1 }, scans: { w0: waiting(["C"]) }, refuses: { w1: failure("one") } });
  assert.deepEqual(state.notices.failed, []);
  const second = population.enqueueCommand(frame, resting, "recall", "broadcast", { ...recall, commandId: "recall" }, "d".repeat(64), []);
  assert.ok("state" in second);
  const nested: Scan = { ...waiting(["C"]), chains: waiting(["C"]).chains.map((chain) => ({ ...chain, workflowId: "inner" })) };
  const thrownOn = run(second.state, waiting(["A"]), undefined, { thrower: "none", throws: { w0: 1 }, scans: { w0: nested }, refuses: { inner: failure("one") } });
  assert.deepEqual(thrownOn.state.notices.failed.map(({ senderId, count }) => [senderId, count]), [["w0", 1]]);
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
