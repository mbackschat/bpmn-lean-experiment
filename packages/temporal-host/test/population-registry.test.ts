/**
 * The population's registry shards: the count the ingress holds across them, each shard's own cap and byte room, paged
 * lookups, and the deployment request records a shard keeps.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PopulationPort, Wire } from "../src/port.ts";

const population = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const registrations = await import(new URL("../dist/population-registration.js", import.meta.url).href) as
  typeof import("../src/population-registration.ts");
const registry = await import(new URL("../dist/population-registry.js", import.meta.url).href) as
  typeof import("../src/population-registry.ts");
const carry = await import(new URL("../dist/population-carry.js", import.meta.url).href) as typeof import("../src/population-carry.ts");
const { MemoryPopulation, heldChains } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const codec = await import(new URL("../dist/wire-codec.js", import.meta.url).href) as typeof import("../src/wire-codec.ts");
const { keyedLookup, keyedRegistration } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");

const { populationCapacity } = population;
const { registrationCapacityCode } = registrations;
const { addressKeyCapacityCode, registryCapacity, registryShardFullCode } = registry;
const frame = { population: "P", config: { scheduling: "external", historyEventBudget: null }, rolloverEvents: null,
  continuationBytes: chainCapacity.continuationBytes, queryBytes: chainCapacity.queryBytes } as
  import("../src/population-carry.ts").IngressFrame;
const shardFrame = { population: "P", shard: 0 };

const signalWait = (instanceId: string) => ({ occurrence: { processInstanceId: instanceId, elementId: "Catch", activation: 1 }, signal: { name: "S" } });

/**
 * A memory population whose chains are bare instance identities waiting on Signal `S`, or on what `waits` gives, spread
 * over its shards by `spread`; each `commit` registers the chain at its next revision, with no wait once `ended`.
 */
function waitingPopulation(spread?: (key: string) => number, waits: (instanceId: string) => readonly unknown[] = (id) => [signalWait(id)]) {
  const ended = new Set<string>();
  const port = { instanceIdOf: (state: string) => state, intentsOf: () => [] } as unknown as PopulationPort<string, string, Wire>;
  const hostView = (_program: string, state: string) =>
    (ended.has(state) ? { status: "completed" } : { status: "running", addresses: waits(state) }) as unknown as
      import("../src/port.ts").HostView;
  const memory = new MemoryPopulation<string, string, Wire>(port, hostView, populationCapacity.receivers, heldChains(new Map()), frame,
    undefined, spread);
  // A deployment's identity bound, which a chain's registration is checked against.
  memory.ingress = { ...memory.ingress, deployments: 1, identityBytes: 64 };
  return {
    memory,
    commit: (instanceId: string, end = false) => {
      if (end) ended.add(instanceId);
      memory.committed(instanceId, 1, "program", instanceId, `c-${instanceId}`);
      return memory.halts.get(instanceId) ?? null;
    },
  };
}

const chain = (index: number) => `I${String(index)}`;

test("the population counts its chains across the shards its spread fills: the 8,193rd new chain meets the count", () => {
  const { memory, commit } = waitingPopulation();
  for (let index = 0; index < populationCapacity.registrations; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  assert.equal(registrations.registeredChains(memory.ingress), populationCapacity.registrations);
  const sizes = memory.shards.map((shard) => shard.registrations.length);
  assert.ok(Math.max(...sizes) < registryCapacity.registrations, `no shard is full, so the count decides: ${sizes.join(",")}`);
  assert.equal(commit("Inew"), registrationCapacityCode);
  assert.equal(commit(chain(1)), null, "a held chain still registers a later revision at the count");
  assert.equal(commit(chain(2), true), null, "and leaves");
  assert.equal(registrations.registeredChains(memory.ingress), populationCapacity.registrations - 1);
  assert.equal(commit("Inext"), null, "the room it left takes the next new chain");
});

// A shard holds each address as the digest of what a lookup matches, never the value: values of 16,384 bytes, the
// canonical bound of one value (`Bounds.canonicalBytes`), filled a shard's continuation row at about 27 chains, so the
// 313th of 8,192 such chains met `host.capacity.continuation` long before the count (measured 2026-12-09).
test("8,192 chains each waiting on a Message of its own 16 KiB correlation value reach the count, never a shard's room", () => {
  const value = (instanceId: string) => ({ tag: "string", value: `${instanceId}:${"v".repeat(16_350)}` });
  const { memory, commit } = waitingPopulation(undefined, (instanceId) => [{
    occurrence: { processInstanceId: instanceId, elementId: "Catch", activation: 1 },
    message: { name: "M", channel: { name: "M", correlation: value(instanceId) } },
  }]);
  for (let index = 0; index < populationCapacity.registrations; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  assert.equal(commit("Inew"), registrationCapacityCode);
  assert.ok(memory.shards.every((shard) => shard.registrationBytes < registry.shardRoom(shardFrame)));
  const lookup = keyedLookup({ kind: "message", name: null, channel: { name: "M", correlation: value(chain(7)) }, deployments: null });
  assert.deepEqual(memory.shards.flatMap((shard) => registry.shardLookupAll(shard, lookup)), [chain(7)], "a lookup by the value finds its chain");
});

// A chain holds a key per distinct address of its open waits, about 414 in the cheapest wait measured within its state
// row (2026-12-09), so the population counts the keys too: 8,192 such chains would hold 3.4 million, which no registry
// shard count carries.
test("chains of 414 distinct Message addresses reach the address-key count before the chain count, never a shard's room", () => {
  const keysEach = 414;
  const { memory, commit } = waitingPopulation(undefined, (instanceId) => Array.from({ length: keysEach }, (_, index) => ({
    occurrence: { processInstanceId: instanceId, elementId: `C${String(index)}`, activation: 1 },
    message: { name: "M", channel: { name: "M", correlation: `${instanceId}:${String(index)}` } },
  })));
  const fits = Math.floor(populationCapacity.addressKeys / keysEach);
  for (let index = 0; index < fits; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  assert.equal(registrations.registeredAddressKeys(memory.ingress), fits * keysEach);
  assert.equal(commit("Inew"), addressKeyCapacityCode);
  assert.equal(registrations.registeredChains(memory.ingress), fits, "the refused chain holds nothing");
  assert.ok(memory.shards.every((shard) => shard.registrationBytes < registry.shardRoom(shardFrame)));
  assert.equal(commit(chain(1), true), null, "a chain leaving frees its keys");
  assert.equal(commit("Inext"), null, "which the next chain takes");
});

test("a chain bringing the registered address keys to exactly 65,536 is admitted, and one more key is refused", () => {
  const keysEach = 414;
  const fits = Math.floor(populationCapacity.addressKeys / keysEach);
  const rest = populationCapacity.addressKeys - fits * keysEach;
  // Chains named `I<n>` wait on 414 addresses each, `Ilast` on the keys left, `Iover` on one.
  const sizes: Readonly<Record<string, number>> = { Ilast: rest, Iover: 1 };
  const { memory, commit } = waitingPopulation(undefined, (instanceId) => Array.from({ length: sizes[instanceId] ?? keysEach }, (_, index) => ({
    occurrence: { processInstanceId: instanceId, elementId: `C${String(index)}`, activation: 1 },
    message: { name: "M", channel: { name: "M", correlation: `${instanceId}:${String(index)}` } },
  })));
  for (let index = 0; index < fits; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  assert.equal(commit("Ilast"), null, `the last ${String(rest)} keys`);
  assert.equal(registrations.registeredAddressKeys(memory.ingress), populationCapacity.addressKeys);
  assert.equal(commit("Iover"), addressKeyCapacityCode);
  assert.equal(registrations.registeredAddressKeys(memory.ingress), populationCapacity.addressKeys, "the refused key is not held");
});

test("a chain that waited before is refused at its next wait once the population is full", () => {
  let working: string | null = null;
  const { memory, commit } = waitingPopulation(undefined, (instanceId) => instanceId === working ? [] : [signalWait(instanceId)]);
  for (let index = 0; index < populationCapacity.registrations; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  // It took what it waited for and is at an open task, and another begins to wait meanwhile.
  working = chain(3);
  assert.equal(commit(chain(3)), null);
  assert.equal(commit("Inew"), null);
  working = null;
  assert.equal(commit(chain(3)), registrationCapacityCode);
  assert.equal(commit(chain(4)), null, "one that keeps waiting is not refused");
  assert.equal(registrations.registeredAddressKeys(memory.ingress), populationCapacity.registrations, "chains at one Signal hold a key each");
});

test("a chain that comes to a step with more addresses is refused without having stopped to wait", () => {
  const keysEach = 512;
  const wide = populationCapacity.addressKeys / keysEach;
  let added = 0;
  const { commit } = waitingPopulation(undefined, (instanceId) => Array.from({ length: instanceId === "I0" ? keysEach + added : keysEach }, (_, index) => ({
    occurrence: { processInstanceId: instanceId, elementId: `C${String(index)}`, activation: 1 },
    message: { name: "M", channel: { name: "M", correlation: `${instanceId}:${String(index)}` } },
  })));
  for (let index = 0; index < wide; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  added = 1;
  assert.equal(commit("I0"), addressKeyCapacityCode);
});

test("a shard at its own cap refuses a new chain with its own code, though the population's count would take it", () => {
  // A planted spread that sends every chain to shard 0.
  const { memory, commit } = waitingPopulation(() => 0);
  for (let index = 0; index < registryCapacity.registrations; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  assert.ok(registrations.admitsNewRegistration(memory.ingress, 0), "the count admits it");
  assert.equal(commit("Inew"), registryShardFullCode);
  assert.notEqual(registryShardFullCode, registrationCapacityCode);
  assert.equal(commit(chain(3)), null, "a held chain still registers a later revision in the full shard");
  assert.equal(registrations.registeredChains(memory.ingress), registryCapacity.registrations);
});

test("near the count, a registration waits for those at their shards, so concurrent new chains never pass it", () => {
  const near = registrations.withRegistered(population.emptyIngress, 3, { count: populationCapacity.registrations - 1, keys: 0, version: 1 });
  assert.ok(registrations.admitsNewRegistration(near, 0));
  assert.equal(registrations.admitsNewRegistration(near, 1), false, "one already at its shard may take the last place");
});

// The address-key count is one arithmetic: the keys the shards hold, those the registrations at their shards hold, each
// counted whole, and a registration's own change, which only an addition can be refused for.
test("the key room counts pending registrations whole and never refuses a removal or a smaller registration", () => {
  const keysOf = (count: number, tag: string, revision = 2) => keyedRegistration({ workflowId: "W", processInstanceId: "I", deploymentId: 1,
    revision, addresses: Array.from({ length: count }, (_, index) => ({ signal: { name: `${tag}${String(index)}` } })) });
  const near = registrations.withRegistered(population.emptyIngress, 0, { count: 10, keys: populationCapacity.addressKeys - 10, version: 1 });
  assert.equal(registrations.addressKeyRoom(near, 0), 10);
  assert.equal(registrations.addressKeyRoom(near, 6), 4, "a registration at its shard holds its keys whole");
  assert.ok(registrations.registrationProceeds(near, { registrations: 0, keys: 0 }, 12), "alone it proceeds, and its shard decides");
  assert.ok(registrations.registrationProceeds(near, { registrations: 1, keys: 6 }, 4), "beside one at its shard, within the room left");
  assert.equal(registrations.registrationProceeds(near, { registrations: 1, keys: 6 }, 5), false, "past it, it waits");
  const [held] = registry.shardRegister(shardFrame, registry.emptyShard, keysOf(10, "a", 1), true, registrationCapacityCode, 10);
  for (const room of [0, -5]) {
    const [smaller, shrunk] = registry.shardRegister(shardFrame, held, keysOf(9, "b"), true, registrationCapacityCode, room);
    assert.deepEqual([smaller.keys, shrunk.verdict.kind], [9, "current"], `a smaller registration with ${String(room)} keys of room`);
    const [, removed] = registry.shardRegister(shardFrame, held, keysOf(0, "c"), true, registrationCapacityCode, room);
    assert.deepEqual([removed.count, removed.keys, removed.verdict.kind], [0, 0, "current"], `a removal with ${String(room)} keys of room`);
  }
  const [, grown] = registry.shardRegister(shardFrame, held, keysOf(11, "d"), true, registrationCapacityCode, 0);
  assert.deepEqual(grown.verdict, { kind: "refused", code: addressKeyCapacityCode }, "a registration adding a key past the room is refused");
});

// An Activity whose Update its shard applied may retry it (`settlingOnCancellation`): the retry changes nothing and
// answers the shard's count again, and answers reaching the ingress out of order never undo a later one.
test("the count takes each shard's latest count, so a retried registration and answers out of order keep it exact", () => {
  const registration = { workflowId: "W", processInstanceId: "I", deploymentId: 1, revision: 1, addresses: [signalWait("I")] };
  const [once, first] = registry.shardRegister(shardFrame, registry.emptyShard, keyedRegistration(registration), true, registrationCapacityCode, populationCapacity.addressKeys);
  const [twice, retried] = registry.shardRegister(shardFrame, once, keyedRegistration(registration), true, registrationCapacityCode, populationCapacity.addressKeys);
  assert.deepEqual(first, { count: 1, keys: 1, version: 1, verdict: { kind: "current" } });
  assert.deepEqual(retried, { count: 1, keys: 1, version: 1, verdict: { kind: "current" } }, "the retry changed nothing");
  assert.equal(twice, once);
  const [, second] = registry.shardRegister(shardFrame, once, keyedRegistration({ ...registration, workflowId: "W2" }), true, registrationCapacityCode, populationCapacity.addressKeys);
  let state = registrations.withRegistered(population.emptyIngress, 0, first);
  state = registrations.withRegistered(state, 0, retried);
  state = registrations.withRegistered(state, 0, second);
  state = registrations.withRegistered(state, 0, first);
  assert.equal(registrations.registeredChains(state), 2);
  assert.equal(registrations.registeredChains(registrations.withRegistered(state, 15, first)), 3, "shards count apart");
});

test("a full shard's registrations stay within its byte room, and one that would pass it is refused with the continuation code", () => {
  const room = registry.shardRoom(shardFrame);
  let state = registry.emptyShard;
  for (let index = 0; index < registryCapacity.registrations; index += 1) {
    [state] = registry.shardRegister(shardFrame, state, keyedRegistration({ workflowId: `bpmn-chain-sha256:${"f".repeat(64)}${String(index)}`,
      processInstanceId: "I", deploymentId: 4_096, revision: 1, addresses: [signalWait("I"), signalWait("I")] }), true, registrationCapacityCode, populationCapacity.addressKeys);
  }
  assert.equal(state.registrations.length, registryCapacity.registrations);
  assert.ok(state.registrationBytes < room, "slim entries of digest Workflow IDs fit a full shard");
  assert.equal(state.registrations[0]?.addresses.length, 1, "addresses are held once, without their occurrences");
  const carried = { ...shardFrame, carried: state };
  assert.ok(Buffer.byteLength(JSON.stringify(carried)) <= chainCapacity.continuationBytes);
  const wide = keyedRegistration({ workflowId: "w".repeat(room), processInstanceId: "I", deploymentId: 1, revision: 1, addresses: [signalWait("I")] });
  assert.deepEqual(registry.shardRegister(shardFrame, registry.emptyShard, wide, true, registrationCapacityCode, populationCapacity.addressKeys)[1],
    { count: 0, keys: 0, version: 0, verdict: { kind: "refused", code: carry.ingressContinuationCode } });
});

test("a lookup answers a page at a time, in the order of the Workflow IDs, every match once", () => {
  let state = registry.emptyShard;
  for (let index = 0; index < 600; index += 1) {
    const message = index % 2 === 0 ? { name: "M", channel: null } : { name: "N", channel: null };
    [state] = registry.shardRegister(shardFrame, state, keyedRegistration({ workflowId: chain(index), processInstanceId: chain(index),
      deploymentId: 1 + (index % 3), revision: 1, addresses: [{ message }] }),
    true, registrationCapacityCode, populationCapacity.addressKeys);
  }
  const lookup = { kind: "message", name: "M", channel: null, deployments: null } as const;
  const first = registry.shardLookup(state, keyedLookup(lookup), null);
  assert.equal(first.chains.length, registryCapacity.pageEntries);
  assert.ok(first.more);
  const all = registry.shardLookupAll(state, keyedLookup(lookup));
  assert.deepEqual(all, Array.from({ length: 300 }, (_, index) => chain(2 * index)).sort());
  assert.deepEqual(registry.shardLookupAll(state, keyedLookup({ ...lookup, deployments: [1] })),
    Array.from({ length: 600 }, (_, index) => index).filter((index) => index % 2 === 0 && index % 3 === 0).map(chain).sort());
});

// The ingress reads a lookup a page at a time, one Query each, and a chain's Update may land between two of them. A cursor
// that a removal or a return moves a chain past answers that chain twice or misses it: a position in the list did, and so
// did a number each registration took when it entered the shard, which a chain that left and returned took anew.
test("a lookup paged across a re-registration, a removal and a return finds every chain still waiting once", () => {
  const wait = (index: number, revision: number, waiting = true) => keyedRegistration({ workflowId: chain(index), processInstanceId: chain(index),
    deploymentId: 1, revision, addresses: waiting ? [signalWait(chain(index))] : [] });
  let state = registry.emptyShard;
  for (let index = 0; index < 300; index += 1) [state] = registry.shardRegister(shardFrame, state, wait(index, 1), true, registrationCapacityCode, populationCapacity.addressKeys);
  const lookup = keyedLookup({ kind: "signal", address: { name: "S" } });
  const first = registry.shardLookup(state, lookup, null);
  assert.ok(first.more);
  // Between the two page Queries: chain 0 registers again, still waiting, chain 1 stops waiting, and the last chain of the
  // first page stops waiting and waits again.
  [state] = registry.shardRegister(shardFrame, state, wait(0, 2), true, registrationCapacityCode, populationCapacity.addressKeys);
  [state] = registry.shardRegister(shardFrame, state, wait(1, 2, false), true, registrationCapacityCode, populationCapacity.addressKeys);
  const last = Number(first.chains.at(-1)!.slice(1));
  [state] = registry.shardRegister(shardFrame, state, wait(last, 2, false), true, registrationCapacityCode, populationCapacity.addressKeys);
  [state] = registry.shardRegister(shardFrame, state, wait(last, 3), true, registrationCapacityCode, populationCapacity.addressKeys);
  const second = registry.shardLookup(state, lookup, first.chains.at(-1)!);
  assert.equal(second.more, false);
  const found = [...first.chains, ...second.chains];
  assert.equal(new Set(found).size, found.length, "no chain twice");
  assert.deepEqual([...new Set(found)].sort(), Array.from({ length: 300 }, (_, index) => chain(index)).sort(),
    "every chain the first page did not reach, the second finds");
  assert.deepEqual(registry.shardLookupAll(state, lookup), Array.from({ length: 300 }, (_, index) => chain(index)).filter((id) => id !== chain(1)).sort(),
    "a chain that registered again, or left and returned, keeps its place");
});

// A chain sends its registration to its Activity with values and all, since Workflow code has no `node:crypto` for the
// keys. Every distinct string its addresses hold comes from its committed state or its program, which their rows bound
// (256 and 192 KiB), so written once each they keep the request far below Temporal's 2 MB payload limit; 414 waits are
// the cheapest measured (633 bytes of state each, 2026-12-09); listed whole, a long Message name repeats in every channel.
test("a chain's widest registration request sends each address once and each string once, well within one payload", () => {
  const name = "n".repeat(150 * 1_024);
  const waits = Array.from({ length: 414 }, (_, index) => ({
    occurrence: { processInstanceId: "I", elementId: `C${String(index)}`, activation: 1 },
    message: { name, channel: { name, correlation: { tag: "string", value: `${String(index)}:${"v".repeat(600)}` } } },
  }));
  const addresses = registry.distinctAddresses([...waits, ...waits]);
  assert.equal(addresses.length, 414, "each address once, without its occurrence");
  assert.ok(Buffer.byteLength(JSON.stringify(waits)) > 2 * 1_024 * 1_024, "listed whole it passes the payload limit");
  const sent = codec.internStrings(addresses as unknown as Wire);
  assert.ok(Buffer.byteLength(JSON.stringify(sent)) < 512 * 1_024, `sent, ${String(Buffer.byteLength(JSON.stringify(sent)))} B`);
  const registration = { workflowId: "W", processInstanceId: "I", deploymentId: 1, revision: 1 };
  assert.deepEqual(keyedRegistration({ ...registration, addresses: codec.expandStrings(sent) as unknown as typeof addresses }),
    keyedRegistration({ ...registration, addresses: waits }));
});
