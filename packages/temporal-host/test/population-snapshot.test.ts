/**
 * A cascade snapshot read lazily in the kernel's order (`population-snapshot.ts`) must reach exactly the receivers the
 * whole snapshot reaches: its linearization is a prefix of the whole read's, holding at least one receiver more than the
 * cascade's remaining reach, so the fan-out records the same entries from either. The populations spread chains over
 * shards so that shard order and identity order differ, with equal identities in one shard and across shards, chains
 * of several receivers, chains that reach none, and starts. About half of the receivers wait in an instance their chain
 * called, whose identity (`call:…`) sorts elsewhere than the chain's, by which the registry orders its pages.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { nothingBeside } from "./fixtures/scanned-population.ts";
import {
  FanOutEntryTag, FanOutNextTag, PendingTag, ReceiverTag, SignalAddressTag, fanOutBegin, fanOutNext, fanOutRecord, fanOutSnapshot,
  linearizeReceivers, type FanOutEntry, type Receiver,
} from "@bpmn-lean/kernel";

const registry = await import(new URL("../dist/population-registry.js", import.meta.url).href) as
  typeof import("../src/population-registry.ts");
const address = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const scan = await import(new URL("../dist/population-scan.js", import.meta.url).href) as typeof import("../src/population-scan.ts");
const snapshot = await import(new URL("../dist/population-snapshot.js", import.meta.url).href) as
  typeof import("../src/population-snapshot.ts");
const closing = await import(new URL("../dist/population-closing.js", import.meta.url).href) as typeof import("../src/population-closing.ts");
const history = await import(new URL("../dist/population-history.js", import.meta.url).href) as typeof import("../src/population-history.ts");
const { populationCapacity } = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const { registrationCapacityCode } = await import(new URL("../dist/population-registration.js", import.meta.url).href) as
  typeof import("../src/population-registration.ts");

type Ref = Readonly<{ processInstanceId: string; element: string; activation: number }>;
interface Chain {
  readonly workflowId: string;
  readonly instanceId: string;
  readonly shard: number;
  readonly receivers: number;
}

/** A deterministic generator, so a failing population can be rebuilt from its seed. */
function random(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4_294_967_296;
  };
}

const signal = { name: "S" };
const shards = 8;

/**
 * `count` chains over `shards` shards, identities drawn from few short strings so that many are equal, prefixes of one
 * another or ordered unlike their shards, each reaching 0 to 3 receivers; and starts at some of six deployments.
 */
function population(seed: number, count: number, padding = 0) {
  const next = random(seed);
  const alphabet = ["a", "b", "ab", "b\u0001", "é", "\u{1f600}", "A", "aa"];
  const chains: Chain[] = Array.from({ length: count }, (_, index) => ({
    workflowId: `W${String(index)}`, instanceId: alphabet[Math.floor(next() * alphabet.length)]!, shard: Math.floor(next() * shards),
    receivers: Math.floor(next() * 4),
  }));
  const states = Array.from({ length: shards }, () => registry.emptyShard);
  for (const chain of chains) {
    const [state, registered] = registry.shardRegister({ population: "P", shard: chain.shard }, states[chain.shard]!, address.keyedRegistration({
      workflowId: chain.workflowId, processInstanceId: chain.instanceId, deploymentId: 1, revision: 1, addresses: [{ signal }],
    }), true, registrationCapacityCode, populationCapacity.addressKeys);
    assert.equal(registered.verdict.kind, "current");
    states[chain.shard] = state;
  }
  const starts = new Map([6, 2, 4, 1, 5, 3].map((deploymentId) => [deploymentId, next() < 0.5 ? Math.floor(next() * 3) : 0] as const));
  return { chains, states, starts, padding };
}

type Population = ReturnType<typeof population>;
/** The identity of the instance the Call `C` of the chain's root entered. */
const calledBy = (instanceId: string): string => `call:${String(Buffer.byteLength(instanceId))}:${instanceId}:1:C:1`;
/**
 * A chain's receivers, in its called instance and in its root by turns, which of them first by the chain's number;
 * `padding` widens their element identifiers, so a page holds few chains and the reads resume from cursors.
 */
const refsOf = (chain: Chain, padding: number): Ref[] => Array.from({ length: chain.receivers }, (_, index) => ({
  processInstanceId: (Number(chain.workflowId.slice(1)) + index) % 2 === 0 ? calledBy(chain.instanceId) : chain.instanceId,
  element: `E${chain.workflowId}${"x".repeat(padding)}`, activation: index + 1,
}));
const startsOf = (deploymentId: number, count: number): Receiver[] =>
  Array.from({ length: count }, (_, index) => ({ tag: ReceiverTag.Start, deploymentId, startEvent: `S${String(index)}` }));

function readers(world: Population): import("../src/population-snapshot.ts").SnapshotReaders {
  const keyed = address.keyedLookup({ kind: "signal", address: signal });
  const byId = new Map(world.chains.map((chain) => [chain.workflowId, chain] as const));
  return {
    shards,
    lookup: async (shard, after, limit) => registry.shardIdentityLookup(world.states[shard]!, keyed, after, limit),
    chain: async (workflowId) => {
      const chain = byId.get(workflowId)!;
      return chain.receivers === 0 ? null
        : { workflowId, instanceId: chain.instanceId, receivers: scan.packReceivers(refsOf(chain, world.padding)), refusesVariables: false };
    },
    deployment: async (deploymentId) => ({ deploymentId, receivers: startsOf(deploymentId, world.starts.get(deploymentId) ?? 0) as never,
      refusesVariables: false, summary: null }),
    ranOut: () => false,
    awaits: () => false,
    passesOver: () => undefined,
  };
}

/** The whole snapshot linearized, its chains in the whole read's order: shard by shard, each by Workflow ID. */
function whole(world: Population): readonly Receiver[] {
  const keyed = address.keyedLookup({ kind: "signal", address: signal });
  const byId = new Map(world.chains.map((chain) => [chain.workflowId, chain] as const));
  const waiting = world.states.flatMap((state) => registry.shardLookupAll(state, keyed))
    .map((workflowId) => byId.get(workflowId)!).map((chain) => [chain.instanceId, refsOf(chain, world.padding)] as const);
  return linearizeReceivers(waiting as never, [...world.starts].map(([deploymentId, count]) => [deploymentId, startsOf(deploymentId, count)] as const));
}

/** The snapshot read lazily for receivers up to `want`, page by page, linearized as the driver does. */
async function lazy(world: Population, want: number): Promise<readonly Receiver[]> {
  return (await lazyPages(world, want)).receivers;
}

async function lazyPages(world: Population, want: number): Promise<Readonly<{ receivers: readonly Receiver[]; pages: number }>> {
  const read = readers(world);
  const pages: import("../src/population-scan.ts").ScanAnswer[] = [];
  let held = 0;
  for (let from: import("../src/population-snapshot.ts").SnapshotCursor | null = null, first = true; first || from !== null; first = false) {
    const page = await snapshot.snapshotPage(read, [...world.starts.keys()], from, want - held);
    const answer = scan.unpackScanAnswer(page.answer);
    held += scan.scanReceivers(answer);
    pages.push(answer);
    from = page.next;
  }
  const joined = scan.joinScanAnswers(pages);
  if (joined.kind !== "signalScan") throw new TypeError("a snapshot answers a Signal scan");
  return { pages: pages.length, receivers: linearizeReceivers(joined.chains.map((chain) => [chain.instanceId!, chain.receivers] as const) as never,
    joined.starts.map((start) => [start.deploymentId, start.receivers] as const) as never) };
}

/** The entries a fan-out of `reach` records from a snapshot of `receivers`, each reached receiver delivered or started. */
function fannedOut(receivers: readonly Receiver[], reach: number): readonly FanOutEntry[] {
  const intent = { tag: PendingTag.Intent, emitter: "E", intent: { address: { tag: SignalAddressTag.Named, name: "S" }, variables: [], businessKey: null,
    origin: { processInstanceId: "E", element: "Throw", activation: 1 }, issuer: null } } as const;
  let machine = fanOutBegin("c", [intent as never], reach);
  for (let steps = 0; steps < 10_000; steps += 1) {
    const next = fanOutNext(machine);
    if (next.tag === FanOutNextTag.Done) return next.entries;
    if (next.tag === FanOutNextTag.Snapshot) {
      const taken = fanOutSnapshot(machine, receivers, null);
      if (!taken.ok) throw new Error(taken.error);
      machine = taken.value;
      continue;
    }
    const entry: FanOutEntry = next.receiver.tag === ReceiverTag.Occurrence
      ? { tag: FanOutEntryTag.Delivered, target: next.receiver.ref }
      : { tag: FanOutEntryTag.Started, instanceId: `I${String(steps)}`, deploymentId: next.receiver.deploymentId, version: 1, startEvent: next.receiver.startEvent };
    machine = fanOutRecord(machine, entry, [], "");
  }
  throw new Error("the fan-out did not end");
}

const text = (value: unknown): string => JSON.stringify(value);

test("a snapshot read lazily in identity order is a prefix of the whole read's linearization, reaching one receiver past the reach", async () => {
  let differing = 0;
  for (let seed = 1; seed <= 60; seed += 1) {
    const world = population(seed, 5 + (seed % 40));
    const all = whole(world);
    const shardOrder = world.states.flatMap((state) => state.registrations.map((entry) => entry.instanceId));
    if (text(shardOrder) !== text([...shardOrder].sort((left, right) => (left < right ? -1 : left > right ? 1 : 0)))) differing += 1;
    for (let reach = 0; reach <= all.length + 1; reach += 1) {
      const read = await lazy(world, reach + 1);
      assert.equal(text(read), text(all.slice(0, read.length)), `seed ${String(seed)}, reach ${String(reach)}: a prefix of the whole`);
      assert.ok(read.length >= Math.min(reach + 1, all.length), `seed ${String(seed)}, reach ${String(reach)}: ${String(read.length)} receivers`);
      assert.equal(text(fannedOut(read, reach)), text(fannedOut(all, reach)), `seed ${String(seed)}, reach ${String(reach)}: the same entries`);
    }
  }
  assert.ok(differing > 50, `shard order and identity order differ in ${String(differing)} of 60 populations`);
});

test("a snapshot read across pages resumes past its cursor, in chains and in starts, and stays a prefix of the whole", async () => {
  for (let seed = 101; seed <= 106; seed += 1) {
    // About 150 KB a receiver: a page holds a few chains, so each read below resumes from cursors several times.
    const world = population(seed, 30, 150_000);
    const all = whole(world);
    for (const reach of [0, 4, 11, all.length]) {
      const { receivers, pages } = await lazyPages(world, reach + 1);
      assert.equal(text(receivers), text(all.slice(0, receivers.length)), `seed ${String(seed)}, reach ${String(reach)}`);
      assert.ok(receivers.length >= Math.min(reach + 1, all.length));
      if (reach === all.length) assert.ok(pages >= 3, `${String(pages)} pages`);
      assert.equal(text(fannedOut(receivers, reach)), text(fannedOut(all, reach)));
    }
  }
});

test("chains of one identity keep the whole read's order across shards and within one, and a stop names the same receiver", async () => {
  const chains = [["W5", 3], ["W1", 1], ["W4", 3], ["W2", 1], ["W3", 0]] as const;
  const states = Array.from({ length: shards }, () => registry.emptyShard);
  const world: Population = { chains: chains.map(([workflowId, shard]) => ({ workflowId, instanceId: "same", shard, receivers: 2 })), states,
    starts: new Map([[1, 1]]), padding: 0 };
  for (const chain of world.chains) {
    [states[chain.shard]] = registry.shardRegister({ population: "P", shard: chain.shard }, states[chain.shard]!, address.keyedRegistration({
      workflowId: chain.workflowId, processInstanceId: chain.instanceId, deploymentId: 1, revision: 1, addresses: [{ signal }] }),
    true, registrationCapacityCode, populationCapacity.addressKeys);
  }
  const all = whole(world);
  assert.equal(text(all.map((receiver) => receiver.tag === ReceiverTag.Occurrence ? receiver.ref.element : "start")),
    text(["EW3", "EW3", "EW1", "EW1", "EW2", "EW2", "EW4", "EW4", "EW5", "EW5", "start"]), "by shard, then by Workflow ID");
  for (let reach = 0; reach <= all.length; reach += 1) {
    const read = await lazy(world, reach + 1);
    assert.equal(text(read), text(all.slice(0, read.length)));
    assert.equal(text(fannedOut(read, reach)), text(fannedOut(all, reach)));
  }
});

/** A population of one chain per root identity, each waiting once, `called` naming those whose wait is in the instance they called. */
function rooted(instanceIds: readonly string[], called: ReadonlySet<string>): readonly [Population, import("../src/population-snapshot.ts").SnapshotReaders] {
  const states = Array.from({ length: shards }, () => registry.emptyShard);
  // An even number waits in the called instance (`refsOf`).
  const chains = instanceIds.map((instanceId, index): Chain =>
    ({ workflowId: `W${String(2 * index + (called.has(instanceId) ? 0 : 1))}`, instanceId, shard: index % shards, receivers: 1 }));
  for (const chain of chains) {
    [states[chain.shard]] = registry.shardRegister({ population: "P", shard: chain.shard }, states[chain.shard]!, address.keyedRegistration({
      workflowId: chain.workflowId, processInstanceId: chain.instanceId, deploymentId: 1, revision: 1, addresses: [{ signal }] }),
    true, registrationCapacityCode, populationCapacity.addressKeys);
  }
  const world: Population = { chains, states, starts: new Map([[1, 1]]), padding: 0 };
  return [world, readers(world)];
}
const reachedIn = (receivers: readonly Receiver[]): string[] =>
  receivers.map((receiver) => receiver.tag === ReceiverTag.Occurrence ? receiver.ref.processInstanceId : "start");

test("a receiver in a called instance takes its root's place in a page, and every budget stops at the receiver the whole order names", async () => {
  const [world] = rooted(["z", "d", "e"], new Set(["z"]));
  const all = whole(world);
  assert.deepEqual(reachedIn(all), ["d", "e", calledBy("z"), "start"]);
  for (let reach = 0; reach <= all.length; reach += 1) {
    const read = await lazy(world, reach + 1);
    assert.equal(text(read), text(all.slice(0, Math.min(reach + 1, all.length))), `reach ${String(reach)}`);
    assert.equal(text(fannedOut(read, reach)), text(fannedOut(all, reach)), `reach ${String(reach)}`);
  }
});

// The stop of a cascade whose snapshot passed the Run's history budget names the first receiver of what this read returns.
test("past the history budget the snapshot's fallback holds the receiver the whole order reaches first, called instances included", async () => {
  for (const [instanceIds, called, first] of [
    [["z", "d", "e"], ["z"], "d"], [["z", "d"], ["d"], calledBy("d")], [["é", "d"], ["é"], "d"], [["z"], ["z"], calledBy("z")], [[], [], "start"],
  ] as const) {
    const [world, read] = rooted(instanceIds, new Set(called));
    const action = { kind: "scanSnapshot", lookup: { kind: "signal", address: signal }, deployments: [...world.starts.keys()], address: signal,
      variables: [], emitter: null, reach: 5 } as const;
    const answer = await history.budgetedScan("P", action, { ...nothingBeside, room: () => false, mayRoll: () => false, ahead: () => [action] }, {
      page: async () => { throw new Error("a snapshot reads no scan page"); },
      snapshot: async () => { throw new Error("no page fits the budget"); },
      closing: async (request) => closing.firstReceiver(request, (asks, from) => snapshot.snapshotPage(read, asks.deployments, from, 1), { left: null, leave: () => undefined, note: () => undefined }),
    });
    assert.ok(answer?.kind === "closed" && answer.first !== null);
    const held = scan.unpackScanAnswer(answer.first);
    assert.ok(held.kind === "signalScan");
    const least = linearizeReceivers(held.chains.map((chain) => [chain.instanceId!, chain.receivers] as const) as never,
      held.starts.map((start) => [start.deploymentId, start.receivers] as const) as never);
    assert.deepEqual(reachedIn(least).slice(0, 1), [first]);
    assert.equal(text(least[0]), text(whole(world)[0]));
  }
});
