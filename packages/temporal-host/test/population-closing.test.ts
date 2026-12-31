/**
 * What a Run of the ingress records in all once a cascade it cannot carry meets the Run's Event History budget, however
 * many Signals its receivers threw and however few of them reach anybody (CIB-LIM-0158). The driver, the fence and the
 * snapshot's pages are the product's; the registry shards and deployments answer here, and each request and result an
 * Activity would record is counted.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { nothingBeside } from "./fixtures/scanned-population.ts";
import { SignalAddressTag } from "@bpmn-lean/kernel";

import { Order, orderInstances, orderProgram, recall } from "./fixtures/order-burst.ts";
import { advancedPastRecords } from "./fixtures/records.ts";
import type { JsonValue, Wire } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const history = await load("population-history") as typeof import("../src/population-history.ts");
const { closed, closingBytes, closingParts, firstReceiver } = await load("population-closing") as typeof import("../src/population-closing.ts");
const { unhurried } = await load("population-attempt") as typeof import("../src/population-attempt.ts");
const { snapshotPage } = await load("population-snapshot") as typeof import("../src/population-snapshot.ts");
const { packReceivers, scanPageBytes, scanPageEnvelopeBytes, scanPageWorkflows } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort: port } = await load("population-port") as typeof import("../src/population-port.ts");
const population = await load("population") as typeof import("../src/population.ts");
const { RunFence, receiverLoad } = await load("population-fence") as typeof import("../src/population-fence.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { historyBudget } = history;
const { historyBudgetCode, populationCapacity } = population;

type Machine = ReturnType<typeof port.machineOf>;
type State = import("../src/population.ts").IngressState<Machine>;
type SnapshotAction = import("../src/population-contract.ts").SnapshotRequest["action"];

const program = kernelPort.decodeProgram(await orderProgram(Order.Recalled));
const waitingRef = (() => {
  const [{ start } = assert.fail()] = orderInstances(0, 1);
  const started = kernelPort.step(program, null, kernelPort.decodeStimulus(start).input);
  assert.ok(started.committed);
  return JSON.stringify(port.signalReceivers(program, started.state, port.emissionAddress(port.broadcastEmission(port.decodeCommand("broadcast", recall).command)), null)[0]);
})();
const receiversOf = (instanceId: string) => [JSON.parse(waitingRef.replaceAll("recalled_0", instanceId)) as Wire];

/** Temporal ends a Run past these (`limit.historySize.error`, `limit.historyCount.error`). */
const server = { bytes: 50 * 1_048_576, events: 51_200 };

interface Given {
  readonly population: string;
  readonly receivers: number;
  /** The Signals the receiver at an index throws, by name, each with a variable of `wide` bytes. */
  readonly throws: (index: number) => readonly string[];
  readonly wide?: number;
  /** The Run's history when the broadcast was scanned. */
  readonly used: number;
  /** The instances that wait on a thrown Signal. */
  readonly waits?: Readonly<Record<string, string>>;
  /** How many of the deployments a request names are asked, all but where only its bytes count. */
  readonly asks?: number;
}

/** Runs a broadcast the ingress cannot carry to its end, as the ingress does, and counts what its Run records. */
async function run({ population: name, receivers, throws, wide = 0, used, waits = {}, asks = populationCapacity.deployments }: Given) {
  const frame = { population: name, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
    rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
  const deployments = Array.from({ length: populationCapacity.deployments }, (_, index) => index + 1);
  const queued = population.enqueueCommand<Machine>(frame, { ...population.emptyIngress, deployments: deployments.length, currentIds: deployments, identityBytes: 1_024,
    identifierBytes: 20 }, "recall", "broadcast", recall as unknown as JsonValue, "d".repeat(64), []);
  assert.ok("state" in queued);
  const usage = { bytes: used, events: 0 };
  const record = (request: unknown, result: unknown): void => {
    usage.bytes += canonicalBytes(request) + canonicalBytes(result);
    usage.events += historyBudget.pageEvents;
  };
  const chains = Array.from({ length: receivers }, (_, index) => ({ workflowId: String(index).padStart(4, "0").padEnd(990, "w"),
    instanceId: `i${String(index).padStart(4, "0")}`, refusesVariables: false, receivers: receiversOf(`i${String(index).padStart(4, "0")}`) }));
  const [scanning] = advancedPastRecords(population, port, frame, queued.state, 1);
  let state: State = population.answer(port, frame, scanning, { kind: "signalScan", chains, starts: [] }, populationCapacity.receivers);
  const fence = new RunFence(port, frame, state, () => usage);
  const asked: string[] = [];
  const page = (action: SnapshotAction, from: Parameters<typeof snapshotPage>[2], want: number) => {
    const signal = (action.address as unknown as { readonly name: string }).name;
    if (from === null) asked.push(signal);
    const waiting = waits[signal];
    return snapshotPage({ shards: 1,
      lookup: async (_shard, after) => ({ chains: waiting !== undefined && after === null ? [[`w-${waiting}`, waiting]] : [], more: false }),
      chain: async (workflowId) => ({ workflowId, instanceId: waiting!, refusesVariables: false, receivers: packReceivers(receiversOf(waiting!) as unknown as readonly JsonValue[]) }),
      deployment: async (deploymentId) => ({ deploymentId, receivers: [], refusesVariables: false, summary: null }),
      ranOut: () => false,
      awaits: () => false,
      passesOver: () => undefined,
    }, action.deployments.slice(0, asks), from, want);
  };
  const readers = {
    page: () => assert.fail("a cascade reads snapshots alone"),
    snapshot: async (action: SnapshotAction, from: Parameters<typeof snapshotPage>[2], want: number) => {
      const answered = await page(action, from, want);
      pages += 1;
      record({ population: name, action, from, want }, answered);
      return answered;
    },
    closing: async (request: import("../src/population-closing.ts").ClosingRequest) => {
      assert.ok(!fence.fits(state), "the ingress cannot carry the cascade");
      closings += 1;
      const answered = await firstReceiver(request, (action, from) => page(action, from, 1), unhurried());
      record(request, answered);
      return answered;
    },
  };
  let [reached, closings, pages] = [0, 0, 0];
  for (let step = 0; step < 5_000; step += 1) {
    const [next, action] = population.advance(port, frame, state, 1);
    state = next;
    if (action === null || action.kind === "writeRecord") {
      if (action !== null) record(action, action.record);
      const phase = state.current?.phase;
      assert.ok(phase?.kind === "record");
      const { entries } = phase.record.answer.resolution as unknown as { readonly entries: readonly { readonly kind: string; readonly code?: string;
        readonly target?: { readonly processInstanceId?: string; readonly occurrence?: { readonly processInstanceId: string } } }[] };
      const last = entries.at(-1)!;
      return { usage, reached, asked, closings, pages, last: [last.kind, last.code, last.target?.occurrence?.processInstanceId ?? last.target?.processInstanceId] };
    }
    if (action.kind === "deliver") {
      const lacking = fence.lacksNext(action, state);
      if (lacking !== null) {
        state = population.stopFanOut(port, state, lacking);
        continue;
      }
      const instanceId = `i${String(reached).padStart(4, "0")}`;
      const intents = throws(reached).map((signal) => ({ address: { tag: SignalAddressTag.Named, name: signal },
        variables: wide === 0 ? [] : [{ name: "v", value: { kind: "string", value: "x".repeat(wide) } }], businessKey: null,
        origin: { processInstanceId: instanceId, element: "Throw", activation: 1 }, issuer: null })) as unknown as readonly Wire[];
      const outcome = { kind: "committed", instanceId, intents } as const;
      record(action, outcome);
      usage.bytes += receiverLoad.each.bytes;
      usage.events += receiverLoad.each.events - historyBudget.pageEvents;
      reached += 1;
      state = population.answer(port, frame, state, { kind: "reached", outcome }, populationCapacity.receivers);
      continue;
    }
    assert.ok(action.kind === "scanSnapshot", action.kind);
    const answer = await history.budgetedScan(name, action, { ...nothingBeside, room: (bytes, events) => fence.historyHolds(bytes, events), mayRoll: () => false,
      ahead: () => population.thrownAhead(port, state) }, readers);
    assert.ok(answer !== null);
    state = population.answer(port, frame, state, answer, populationCapacity.receivers);
    if (usage.bytes > server.bytes || usage.events > server.events) return { usage, reached, asked, closings, pages, last: ["terminated"] };
  }
  return assert.fail("the cascade ends");
}

const signals = (count: number, of = "S") => Array.from({ length: count }, (_, index) => `${of}-${String(index)}`);
const told = (usage: { readonly bytes: number; readonly events: number }) => `${String(usage.bytes)} B and ${String(usage.events)} events`;

test("forty Signals nobody waits for, thrown by a receiver of a cascade no Run can carry, end within the server's limits at the next receiver", async () => {
  const { usage, last, asked, reached, closings } = await run({ population: "P".repeat(100_000), receivers: 500, throws: () => signals(40), used: 3_000_000 });
  assert.deepEqual(last, ["failed", historyBudgetCode, "i0001"], told(usage));
  assert.deepEqual([reached, closings], [1, 1]);
  assert.deepEqual([...new Set(asked)], signals(40), "every Signal was looked for, in the order thrown");
  assert.ok(usage.bytes <= historyBudget.bytes, `the Signals it threw stand within the budget: ${told(usage)}`);
});

/** A Run whose history has no room for a page once its first receiver threw. */
const full = historyBudget.bytes - 1_000_000;

test("a cascade whose Run has no room left stops at the receiver the whole order names, whichever Signal reaches it", async () => {
  const cases = [
    [{ "S-2": "w0002", "S-3": "w0001" }, ["failed", historyBudgetCode, "w0002"], ["S-0", "S-1", "S-2"]],
    [{ "S-0": "w0009" }, ["failed", historyBudgetCode, "w0009"], ["S-0"]],
    [{}, ["failed", historyBudgetCode, "i0001"], signals(4)],
  ] as const;
  for (const [waits, last, asked] of cases) {
    const ended = await run({ population: "P", receivers: 500, throws: () => signals(4), used: full, waits });
    assert.deepEqual([ended.last, ended.asked, ended.reached, ended.closings, ended.pages], [last, asked, 1, 1, 0]);
  }
});

test("a cascade whose last Signals reach nobody ends as it would in a Run with room", async () => {
  for (const [used, closings] of [[full, 1], [1_000_000, 0]] as const) {
    const ended = await run({ population: "P", receivers: 1, throws: () => signals(5), wide: 91_000, used });
    assert.deepEqual([ended.last, ended.closings], [["delivered", undefined, "i0000"], closings]);
  }
});

test("a cascade in a Run with room reads the pages of each Signal as before, and closes with none", async () => {
  const ended = await run({ population: "P", receivers: 500, throws: (index) => index < 3 ? signals(2, `S${String(index)}`) : [], used: 0 });
  const pages = populationCapacity.deployments / scanPageWorkflows;
  assert.deepEqual([ended.reached, ended.closings, ended.pages, ended.last], [500, 0, 6 * pages, ["delivered", undefined, "i0499"]]);
});

// What a receiver throws is known only once it committed, at most what its chain carries (`chainCapacity.continuationBytes`).
for (const [name, count, wide] of [["one Signal", 1, 440_000], ["many Signals", 1_800, 0]] as const) {
  test(`whatever the Run held, ${name} of a chain's whole carry thrown last stay below the room beyond the history budget`, async () => {
    let most = 0;
    // Close to where the history has just room for the one receiver.
    for (let used = historyBudget.bytes - 600_000; used < historyBudget.bytes - 380_000; used += 20_000) {
      const { usage, last, reached, closings } = await run({ population: "P".repeat(100_000), receivers: 500, throws: () => signals(count), wide, used, asks: 1 });
      assert.ok(last[0] === "failed" && last[1] === historyBudgetCode && closings === reached && closings <= 1, `${String(last)} after ${String(closings)}`);
      assert.ok(usage.events < 1_000, told(usage));
      most = Math.max(most, usage.bytes - historyBudget.bytes);
    }
    // The one answer that holds a receiver, which nobody waits for here, takes a page more.
    const worst = most + scanPageBytes + scanPageEnvelopeBytes;
    assert.ok(most > 0 && worst <= 3_000_000 && worst < 0.9 * (server.bytes - historyBudget.bytes), `${String(most)} B and ${String(worst)} B`);
  });
}

test("a read of more than one Activity's request may hold goes in parts, in order, and ends with the first that reaches a receiver", async () => {
  const named = (name: string, wide: number): import("../src/population-closing.ts").ThrownSignal =>
    ({ lookup: { kind: "signal", address: { tag: SignalAddressTag.Named, name } as never }, address: { name }, variables: "x".repeat(wide), emitter: null });
  const wide = Array.from({ length: 9 }, (_, index) => named(String(index), chainCapacity.continuationBytes));
  const parts = closingParts(wide);
  assert.deepEqual([parts.length, parts.flat().map((signal) => (signal.address as { readonly name: string }).name).join("")], [3, "012345678"]);
  const deployments = [1, 2, 3];
  const found = { kind: "signalScan", chains: [], starts: [] } as const;
  const lost = { count: 2, first: 1 };
  let recorded = 0;
  const told: unknown[] = [];
  const read = (answers: readonly import("../src/population-closing.ts").ClosingAnswer[]) => {
    let asked = 0;
    return closed("P", deployments, wide, { silent: [] }, async (request) => {
      const answer = answers[asked]!;
      told.push([request.lately, request.awaitedMs]);
      asked += 1;
      const bytes = canonicalBytes(request);
      assert.ok(bytes < 2_000_000, `${String(bytes)} B in one payload`);
      recorded += bytes + canonicalBytes(answer);
      return answer;
    }).then((answer) => [asked, answer]);
  };
  // Instances passed over for any of the Signals are counted together, and the last is named by names as wide as any.
  const over = (count: number, name: string) => ({ passedOver: { count, workflowId: name.repeat(1_000), instanceId: name.repeat(1_024) } });
  assert.deepEqual(await read([{ passed: 3, first: null, lost: { count: 1, first: 3 }, ...over(2, "\u0001"), awaitedMs: 7 }, { passed: 3, first: null, lost, ...over(1, "\u0002") },
    { passed: 3, first: null, lost: null, ...over(1, "\u0003") }]), [3, { passed: 9, first: null, lost, ...over(4, "\u0003") }]);
  assert.deepEqual(told, [[undefined, undefined], [2, 7], [3, 7]], "from the first one on nobody is waited for as long, and for how long the look waited for a line counts on");
  const held = closingBytes("P", deployments, wide);
  assert.ok(recorded <= held && recorded > held - 1_000, `${String(recorded)} B recorded of ${String(held)} B held`);
  assert.deepEqual(await read([{ passed: 3, first: null, lost: null }, { passed: 1, first: found, lost: null }]), [2, { passed: 4, first: found, lost: null }]);
  assert.equal(closingBytes("P", deployments, []), 0);
});

test("the lost deployments of a cascade's closing read are those of the Signal that lacked the most", async () => {
  const signal = { lookup: { kind: "signal", address: {} as never }, address: {}, variables: [], emitter: null } as const;
  // Three Signals over two pages each, whose pages lose 1 and 1, 2 and 3, and 1 and none.
  const lost = [[1, 1], [2, 3], [1, 0]];
  let signals = 0;
  const awaited: unknown[] = [];
  const answer = await firstReceiver({ population: "P", deployments: [], signals: [signal, signal, signal], awaitedMs: 5 }, async (_action, from, { awaitedMs }) => {
    awaited.push(awaitedMs);
    const count = lost[signals]![from === null ? 0 : 1]!;
    if (from !== null) signals += 1;
    return { next: from === null ? { kind: "starts", index: 1 } : null, ...(awaited.length === 2 ? { awaitedMs: 9 } : {}),
      answer: { kind: "signalScan", chains: [], starts: [], ...(count === 0 ? {} : { lost: { count, first: from === null ? 1 : 9 } }) } };
  }, unhurried());
  assert.deepEqual(answer, { passed: 3, first: null, lost: { count: 5, first: 1 }, awaitedMs: 9 });
  assert.deepEqual(awaited, [5, 5, 9, 9, 9, 9], "each page is told for how long those before it waited for the Worker's line");
});
