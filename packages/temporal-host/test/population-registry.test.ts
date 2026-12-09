/**
 * The population's registry shards: the count the ingress holds across them, each shard's own cap and byte room, paged
 * lookups, and the deployment request records a shard keeps.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PopulationPort, Wire } from "../src/port.ts";

const population = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const registry = await import(new URL("../dist/population-registry.js", import.meta.url).href) as
  typeof import("../src/population-registry.ts");
const carry = await import(new URL("../dist/population-carry.js", import.meta.url).href) as typeof import("../src/population-carry.ts");
const { MemoryPopulation, heldChains } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");

const { populationCapacity, registrationCapacityCode } = population;
const { registryCapacity, registryShardFullCode } = registry;
const frame = { population: "P", config: { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null }, rolloverEvents: null,
  continuationBytes: chainCapacity.continuationBytes, queryBytes: chainCapacity.queryBytes } as
  import("../src/population-carry.ts").IngressFrame;
const shardFrame = { population: "P", shard: 0 };

const signalWait = (instanceId: string) => ({ occurrence: { processInstanceId: instanceId, elementId: "Catch", activation: 1 }, signal: { name: "S" } });

/**
 * A memory population whose chains are bare instance identities waiting on Signal `S`, spread over its shards by
 * `spread`; each `commit` registers the chain at its next revision, with no wait once `ended`.
 */
function waitingPopulation(spread?: (key: string) => number) {
  const ended = new Set<string>();
  const port = { instanceIdOf: (state: string) => state, intentsOf: () => [] } as unknown as PopulationPort<string, string, Wire>;
  const hostView = (_program: string, state: string) =>
    (ended.has(state) ? { status: "completed" } : { status: "running", addresses: [signalWait(state)] }) as unknown as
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
  assert.equal(population.registeredChains(memory.ingress), populationCapacity.registrations);
  const sizes = memory.shards.map((shard) => shard.registrations.length);
  assert.ok(Math.max(...sizes) < registryCapacity.registrations, `no shard is full, so the count decides: ${sizes.join(",")}`);
  assert.equal(commit("Inew"), registrationCapacityCode);
  assert.equal(commit(chain(1)), null, "a held chain still registers a later revision at the count");
  assert.equal(commit(chain(2), true), null, "and leaves");
  assert.equal(population.registeredChains(memory.ingress), populationCapacity.registrations - 1);
  assert.equal(commit("Inext"), null, "the room it left takes the next new chain");
});

test("a shard at its own cap refuses a new chain with its own code, though the population's count would take it", () => {
  // A planted spread that sends every chain to shard 0.
  const { memory, commit } = waitingPopulation(() => 0);
  for (let index = 0; index < registryCapacity.registrations; index += 1) assert.equal(commit(chain(index)), null, chain(index));
  assert.ok(population.admitsNewRegistration(memory.ingress, 0), "the count admits it");
  assert.equal(commit("Inew"), registryShardFullCode);
  assert.notEqual(registryShardFullCode, registrationCapacityCode);
  assert.equal(commit(chain(3)), null, "a held chain still registers a later revision in the full shard");
  assert.equal(population.registeredChains(memory.ingress), registryCapacity.registrations);
});

test("near the count, a registration waits for those at their shards, so concurrent new chains never pass it", () => {
  const near = population.withRegistered(population.emptyIngress, 3, { count: populationCapacity.registrations - 1, version: 1 });
  assert.ok(population.admitsNewRegistration(near, 0));
  assert.equal(population.admitsNewRegistration(near, 1), false, "one already at its shard may take the last place");
});

// An Activity whose Update its shard applied may retry it (`settlingOnCancellation`): the retry changes nothing and
// answers the shard's count again, and answers reaching the ingress out of order never undo a later one.
test("the count takes each shard's latest count, so a retried registration and answers out of order keep it exact", () => {
  const registration = { workflowId: "W", processInstanceId: "I", deploymentId: 1, revision: 1, addresses: [signalWait("I")] };
  const [once, first] = registry.shardRegister(shardFrame, registry.emptyShard, registration, true, registrationCapacityCode);
  const [twice, retried] = registry.shardRegister(shardFrame, once, registration, true, registrationCapacityCode);
  assert.deepEqual(first, { count: 1, version: 1, refused: null });
  assert.deepEqual(retried, { count: 1, version: 1, refused: null }, "the retry changed nothing");
  assert.equal(twice, once);
  const [, second] = registry.shardRegister(shardFrame, once, { ...registration, workflowId: "W2" }, true, registrationCapacityCode);
  let state = population.withRegistered(population.emptyIngress, 0, first);
  state = population.withRegistered(state, 0, retried);
  state = population.withRegistered(state, 0, second);
  state = population.withRegistered(state, 0, first);
  assert.equal(population.registeredChains(state), 2);
  assert.equal(population.registeredChains(population.withRegistered(state, 15, first)), 3, "shards count apart");
});

test("a full shard's registrations stay within its byte room, and one that would pass it is refused with the continuation code", () => {
  const room = registry.shardRoom(shardFrame);
  let state = registry.emptyShard;
  for (let index = 0; index < registryCapacity.registrations; index += 1) {
    [state] = registry.shardRegister(shardFrame, state, { workflowId: `bpmn-chain-sha256:${"f".repeat(64)}${String(index)}`,
      processInstanceId: "I", deploymentId: 4_096, revision: 1, addresses: [signalWait("I"), signalWait("I")] }, true, registrationCapacityCode);
  }
  assert.equal(state.registrations.length, registryCapacity.registrations);
  assert.ok(state.registrationBytes < room, "slim entries of digest Workflow IDs fit a full shard");
  assert.equal(state.registrations[0]?.addresses.length, 1, "addresses are held once, without their occurrences");
  const carried = { ...shardFrame, carried: state };
  assert.ok(Buffer.byteLength(JSON.stringify(carried)) <= chainCapacity.continuationBytes - registryCapacity.requestBytes);
  const wide = { workflowId: "W", processInstanceId: "I", deploymentId: 1, revision: 1,
    addresses: [{ ...signalWait("I"), signal: { name: "s".repeat(room) } }] };
  assert.deepEqual(registry.shardRegister(shardFrame, registry.emptyShard, wide, true, registrationCapacityCode)[1],
    { count: 0, version: 0, refused: carry.ingressContinuationCode });
});

test("a lookup answers a page at a time, in registration order, every match once", () => {
  let state = registry.emptyShard;
  for (let index = 0; index < 600; index += 1) {
    const message = index % 2 === 0 ? { name: "M", channel: null } : { name: "N", channel: null };
    [state] = registry.shardRegister(shardFrame, state, { workflowId: chain(index), processInstanceId: chain(index), deploymentId: 1 + (index % 3),
      revision: 1, addresses: [{ occurrence: { processInstanceId: chain(index), elementId: "Catch", activation: 1 }, message }] },
    true, registrationCapacityCode);
  }
  const lookup = { kind: "message", name: "M", channel: null, deployments: null } as const;
  const first = registry.shardLookup(state, lookup, 0);
  assert.equal(first.chains.length, registryCapacity.pageEntries);
  assert.ok(first.next !== null);
  const all = registry.shardLookupAll(state, lookup);
  assert.deepEqual(all, Array.from({ length: 300 }, (_, index) => chain(2 * index)));
  assert.deepEqual(registry.shardLookupAll(state, { ...lookup, deployments: [1] }),
    Array.from({ length: 600 }, (_, index) => index).filter((index) => index % 2 === 0 && index % 3 === 0).map(chain));
});

// The ingress reads a lookup a page at a time, one Query each, and a chain's Update may land between two of them: paging
// by list position missed the chain the removal or re-registration shifted onto the first page's end and repeated the
// re-registered one, so a Signal missed a receiver and a Message could turn ambiguous.
test("a lookup paged across a re-registration and a removal finds every chain still waiting once", () => {
  const wait = (index: number, revision: number, waiting = true) => ({ workflowId: chain(index), processInstanceId: chain(index), deploymentId: 1,
    revision, addresses: waiting ? [signalWait(chain(index))] : [] });
  let state = registry.emptyShard;
  for (let index = 0; index < 300; index += 1) [state] = registry.shardRegister(shardFrame, state, wait(index, 1), true, registrationCapacityCode);
  const lookup = { kind: "signal", address: { name: "S" } } as const;
  const first = registry.shardLookup(state, lookup, 0);
  assert.ok(first.next !== null);
  // Between the two page Queries: chain 0 registers again, still waiting, and chain 1 stops waiting.
  [state] = registry.shardRegister(shardFrame, state, wait(0, 2), true, registrationCapacityCode);
  [state] = registry.shardRegister(shardFrame, state, wait(1, 2, false), true, registrationCapacityCode);
  const second = registry.shardLookup(state, lookup, first.next);
  assert.equal(second.next, null);
  const found = [...first.chains, ...second.chains].map(([workflowId]) => workflowId);
  assert.equal(new Set(found).size, found.length, "no chain twice");
  assert.deepEqual([...new Set(found)].sort(), Array.from({ length: 300 }, (_, index) => chain(index)).sort(),
    "every chain the first page did not reach, the second finds");
  assert.deepEqual(registry.shardLookupAll(state, lookup), Array.from({ length: 299 }, (_, index) => chain(index === 0 ? 0 : index + 1)),
    "a re-registered chain keeps its place");
});

test("a shard records a request's answer once and refuses a record it has no room for", () => {
  const record = (index: number) => ({ deploymentRequestId: `r${String(index)}`, digest: "d", answer: { refused: "x" } });
  let state = registry.emptyShard;
  for (let index = 0; index < registryCapacity.requests; index += 1) {
    assert.equal(registry.shardRequestRoom(state, record(index)), null);
    state = registry.shardRecord(state, record(index));
  }
  assert.equal(registry.shardRequestRoom(state, record(-1)), registryShardFullCode);
  assert.equal(registry.shardRecord(state, { ...record(0), digest: "other" }), state, "a request answers once");
  assert.deepEqual(registry.shardRequest(state, "r5"), record(5));
  const wide = { deploymentRequestId: "r".repeat(registryCapacity.requestBytes), digest: "d", answer: { refused: "x" } };
  assert.equal(registry.shardRequestRoom(registry.emptyShard, wide), carry.ingressContinuationCode);
});
