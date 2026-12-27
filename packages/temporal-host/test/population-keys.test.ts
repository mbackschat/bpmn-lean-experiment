/**
 * The key shards (`population-keys.ts`): a population that keeps its compact registry as key and name records and
 * registers each deployment over the records it reads answers every deployment as the kernel does over the whole
 * registry, and a shard's records change only as a deployment's writes say.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { compactRegistryWith, deploymentSummary, emptyCompactRegistry, registerSummary } from "@bpmn-lean/kernel";
import type { CompactRegistry, Program, State } from "@bpmn-lean/kernel";

import type { KeyShardState, KeyWrites } from "../src/population-keys.ts";
import type { PopulationChain } from "../src/population-memory.ts";
import { cibProgram } from "./fixtures/capacity-journey.ts";

const keys = await import(new URL("../dist/population-keys.js", import.meta.url).href) as typeof import("../src/population-keys.ts");
const binding = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");
const { MemoryPopulation, heldChains } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");
const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as typeof import("../src/kernel-port.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");

const frame = { population: "P", config: { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null }, rolloverEvents: null,
  continuationBytes: chainCapacity.continuationBytes, queryBytes: chainCapacity.queryBytes } as import("../src/population-carry.ts").IngressFrame;

/** Code-unit order, which no host locale changes. */
const byCodeUnit = (left: string, right: string): number => (left < right ? -1 : left > right ? 1 : 0);

/** A deterministic generator of `[0, bound)` (a 32-bit linear congruential sequence), so each case is replayable. */
function seeded(seed: number): (bound: number) => number {
  let state = seed >>> 0;
  return (bound) => {
    state = (Math.imul(state, 1_664_525) + 1_013_904_223) >>> 0;
    return state % bound;
  };
}

/** Process `key` started by the Message named `name` under the CIB profile, which makes Message start names addresses. */
const messageStarted = (key: string, name: string) => cibProgram(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <message id="Message_Start" name="${name}" />
  <process id="${key}" isExecutable="true">
    <startEvent id="S"><messageEventDefinition messageRef="Message_Start" /></startEvent>
    <sequenceFlow id="f1" sourceRef="S" targetRef="E" /><endEvent id="E" />
  </process>
</definitions>`));

/** The shard after `writes`, which the test keeps within its room. */
const afterWrite = (state: KeyShardState, writes: KeyWrites): KeyShardState => keys.keyShardWrite(state, writes)[0];

// `Kernel.Laws.Population.Deploy.registerSummary_agrees` proves the kernel answers alike over any part that agrees with
// the whole registry on the keys and names it reads; this checks that the records the host reads round by round make
// such a part.

test("deployments registered over the key records they read answer as the kernel does over the whole registry", async () => {
  const processKeys = ["Orders", "Invoices", "Shipments", "Returns"];
  const names = ["order", "invoice", "shipment"];
  const programs = new Map<string, Program>();
  // Under `MessageNames.description` a Message start name is no address, so keys may share one; a population may hold
  // both, and the name records must keep every key of either.
  for (const key of processKeys) {
    for (const name of names) {
      const read = await messageStarted(key, name) as { options: object };
      programs.set(`${key}/${name}/addresses`, kernelPort.decodeProgram(read as never));
      programs.set(`${key}/${name}/description`, kernelPort.decodeProgram({ ...read, options: { ...read.options, messageNames: "description" } } as never));
    }
  }
  for (let seed = 1; seed <= 16; seed += 1) {
    const next = seeded(seed);
    // Every record in one of two shards, so a shard holds records of several keys and names.
    const memory = new MemoryPopulation(binding.populationPort, kernelPort.hostView, 1_000,
      heldChains(new Map<string, PopulationChain<Program, State>>()), frame, undefined, undefined, (kind, id) => keys.keyShardOf(kind, id, 2));
    let whole: CompactRegistry = emptyCompactRegistry;
    let ordinal = 0;
    for (let step = 0; step < 24; step += 1) {
      const program = programs.get(`${processKeys[next(processKeys.length)]!}/${names[next(names.length)]!}/${next(3) === 0 ? "description" : "addresses"}`)!;
      ordinal += 1;
      const candidate = deploymentSummary(program);
      const expected = registerSummary(whole, ordinal, candidate);
      const answer = memory.deploy(`r${String(step)}`, `d${String(step)}`, program, step);
      if (!expected.ok) {
        assert.deepEqual(answer, { refused: expected.error }, `seed ${String(seed)} step ${String(step)}`);
        continue;
      }
      assert.deepEqual(answer, { deploymentId: ordinal, versions: expected.value.versions, deployedAtMs: step }, `seed ${String(seed)} step ${String(step)}`);
      whole = compactRegistryWith(whole, { ...candidate, deploymentId: ordinal, versions: expected.value.versions, deployedAtMs: step });
    }
    assert.ok(memory.ingress.deployments > memory.ingress.currentIds.length, `seed ${String(seed)} superseded a deployment`);
    assert.deepEqual(memory.ingress.currentIds, whole.current.map((entry) => entry.deploymentId), "the ingress holds the current deployments");
    // The records are the whole registry's, no more: each name lists exactly the keys whose current entry subscribes it,
    // and a name no key subscribes any longer lists none.
    const held = memory.keyShards.map(keys.keyShardRecords);
    const listed = held.flatMap((shard) => shard.names.filter((record) => record.keys.length > 0)
      .map((record) => [record.name, [...record.keys].sort()] as const));
    const subscribed = names.map((name) => [name, whole.current.filter((entry) => entry.messageStartNames.includes(name)).map((entry) => entry.key).sort()] as const)
      .filter(([, held]) => held.length > 0).sort(([left], [right]) => byCodeUnit(left, right));
    assert.deepEqual(listed.sort(([left], [right]) => byCodeUnit(left, right)), subscribed, `seed ${String(seed)} name records`);
    assert.deepEqual(held.flatMap((shard) => shard.keys).sort((left, right) => byCodeUnit(left.key, right.key)),
      whole.counts.map(([key, count]) => {
        const current = whole.current.find((entry) => entry.key === key);
        return { key, count, current: current === undefined ? null : { deploymentId: current.deploymentId, messageStartNames: current.messageStartNames } };
      }).sort((left, right) => byCodeUnit(left.key, right.key)), `seed ${String(seed)} key records`);
  }
});

test("a key shard's records change only as writes say, and writing them again changes nothing", () => {
  const orders = { key: "Orders", count: 1, current: { deploymentId: 1, messageStartNames: ["order"] } };
  const first = { ordinal: 1, records: { keys: [orders], names: [{ name: "order", keys: ["Orders"] }] }, requests: [] };
  const written = afterWrite(keys.emptyKeyShard, first);
  assert.deepEqual(afterWrite(written, first), written);
  assert.ok(written.bytes >= JSON.stringify({ keys: written.keys, names: written.names }).length - JSON.stringify({ keys: [], names: [] }).length);
  const released = afterWrite(written, { ordinal: 2, records: { keys: [], names: [{ name: "order", keys: [] }] }, requests: [] });
  assert.deepEqual(keys.keyShardRead(released, { keys: [], names: ["order"] }), { keys: [], names: [{ name: "order", keys: [] }] },
    "a name no key subscribes stays, listing none");
  assert.deepEqual(keys.keyShardRead(written, { keys: ["Orders", "Invoices"], names: ["order"] }),
    { keys: [orders], names: [{ name: "order", keys: ["Orders"] }] });
  const wide = { key: "k".repeat(keys.keyShardCapacity.bytes), count: 1, current: null };
  assert.equal(keys.keyShardRoom(keys.emptyKeyShard, { ordinal: 1, records: { keys: [wide], names: [] }, requests: [] }), keys.registryKeysFullCode);
  assert.equal(keys.keyShardRoom(keys.emptyKeyShard, { ordinal: 1, records: { keys: [orders], names: [] }, requests: [] }), null);
});

// The cold audit's finding 1: the ingress measured the room for one evaluation of a deployment and applied another's
// writes, and the shard took any write. The shard now refuses a write past its room itself, whoever sends it.
test("a key shard refuses a write past its room with its code and keeps its records", () => {
  const orders = { key: "Orders", count: 1, current: null };
  const [held] = keys.keyShardWrite(keys.emptyKeyShard, { ordinal: 1, records: { keys: [orders], names: [] }, requests: [] });
  const wide = { key: "k".repeat(keys.keyShardCapacity.bytes), count: 1, current: null };
  assert.deepEqual(keys.keyShardWrite(held, { ordinal: 2, records: { keys: [wide], names: [] }, requests: [] }),
    [held, keys.registryKeysFullCode]);
  const fill = { key: "f".repeat(keys.keyShardCapacity.bytes - held.bytes - 50), count: 1, current: null };
  const [full, refused] = keys.keyShardWrite(held, { ordinal: 2, records: { keys: [fill], names: [] }, requests: [] });
  assert.equal(refused, null);
  assert.ok(full.bytes <= keys.keyShardCapacity.bytes, "a write within the room is taken");
});

// Temporal refuses a payload past `limit.blobSize.error`, 2 MB by default, as INVALID_ARGUMENT, which fails the write for
// good after its deployment became visible (`population-ingress.ts`).
test("the widest write a key shard takes is a twelfth of what Temporal takes as one payload", () => {
  const written = (width: number): KeyWrites =>
    ({ ordinal: 4_096, records: { keys: [{ key: "k".repeat(width), count: 1, current: null }], names: [] }, requests: [] });
  const beside = afterWrite(keys.emptyKeyShard, written(0)).bytes;
  const widest = written(keys.keyShardCapacity.bytes - beside);
  assert.equal(keys.keyShardRoom(keys.emptyKeyShard, widest), null);
  assert.equal(keys.keyShardRoom(keys.emptyKeyShard, written(keys.keyShardCapacity.bytes - beside + 1)), keys.registryKeysFullCode);
  assert.ok(12 * Buffer.byteLength(JSON.stringify(widest)) < 2 * 1_024 * 1_024);
});

test("a key shard records a request's answer once, in the shard its identifier spreads to", () => {
  const record = (id: string, digest = "d") => ({ deploymentRequestId: id, digest, answer: { refused: "x" } });
  const at = (id: string) => ({ ordinal: 1, records: keys.noRecords, requests: [record(id)] });
  const written = afterWrite(keys.emptyKeyShard, at("r1"));
  assert.deepEqual(keys.keyShardRequest(written, "r1"), record("r1"));
  assert.equal(keys.keyShardRequest(written, "r2"), null);
  assert.equal(afterWrite(written, { ...at("r1"), requests: [record("r1", "other")] }).requests.length, 1, "a request answers once");
  assert.deepEqual(afterWrite(written, at("r1")), written);
  assert.equal(written.bytes, Buffer.byteLength(JSON.stringify(record("r1"))) + 1);
  const wide = { ordinal: 1, records: keys.noRecords, requests: [record("r".repeat(keys.keyShardCapacity.bytes))] };
  assert.equal(keys.keyShardRoom(keys.emptyKeyShard, wide), keys.registryKeysFullCode);
  const spread = keys.writesByShard({ ordinal: 1, records: { keys: [{ key: "Orders", count: 1, current: null }], names: [] }, requests: [record("r1")] },
    (kind) => (kind === "request" ? 3 : 1));
  assert.deepEqual(spread.map(([shard, part]) => [shard, part.records.keys.length, part.requests.length]), [[1, 1, 0], [3, 0, 1]]);
});

// An Activity's Update may land after a later deployment's write, as a retried attempt whose first try the server took
// late: the older write must change nothing, or it would restore a superseded current entry or list a key again.
test("a late repeat of an older deployment's write leaves the newer records the shard holds", () => {
  const first = { ordinal: 1, records: {
    keys: [{ key: "Orders", count: 1, current: { deploymentId: 1, messageStartNames: ["order"] } }],
    names: [{ name: "order", keys: ["Orders"] }],
  }, requests: [] };
  const second = { ordinal: 2, records: {
    keys: [{ key: "Orders", count: 2, current: { deploymentId: 2, messageStartNames: ["purchase"] } }],
    names: [{ name: "order", keys: [] }, { name: "purchase", keys: ["Orders"] }],
  }, requests: [] };
  const newer = afterWrite(afterWrite(keys.emptyKeyShard, first), second);
  assert.deepEqual(afterWrite(newer, first), newer);
  assert.deepEqual(keys.keyShardRead(newer, { keys: ["Orders"], names: ["order", "purchase"] }), second.records);
});

test("a new version leaves the names its key's current deployment subscribed and joins the ones it subscribes", () => {
  const read = {
    keys: [{ key: "Orders", count: 1, current: { deploymentId: 1, messageStartNames: ["order"] } }],
    names: [{ name: "order", keys: ["Orders"] }],
  };
  const after = [{ key: "Orders", count: 2, current: { deploymentId: 2, messageStartNames: ["purchase"] } }];
  assert.deepEqual(keys.registryWrites(read, after, "Orders"),
    { keys: after, names: [{ name: "order", keys: [] }, { name: "purchase", keys: ["Orders"] }] });
  assert.deepEqual(keys.registryWrites({ keys: after, names: [{ name: "purchase", keys: ["Orders"] }] }, after, "Orders"),
    { keys: [], names: [] }, "an unchanged registry writes nothing");
});

test("the read rounds ask each key and name once, the keys a name lists and the names a key's current entry subscribes", () => {
  const reads = keys.registrationReads({ keys: ["Shipments"], names: ["order"] });
  assert.deepEqual(reads.next().value, { keys: ["Shipments"], names: ["order"] });
  const second = reads.next({
    keys: [{ key: "Shipments", count: 1, current: { deploymentId: 3, messageStartNames: ["shipment"] } }],
    names: [{ name: "order", keys: ["Orders"] }],
  });
  assert.deepEqual(second.value, { keys: ["Orders"], names: ["shipment"] });
  const done = reads.next({ keys: [{ key: "Orders", count: 1, current: { deploymentId: 1, messageStartNames: ["order"] } }], names: [] });
  assert.equal(done.done, true);
});

test("the key spread is the same for the same identifier and fills every shard", () => {
  assert.equal(keys.keyShardOf("key", "Orders"), keys.keyShardOf("key", "Orders"));
  assert.notEqual(keys.keyShardOf("key", "Orders"), keys.keyShardOf("request", "Orders"), "a record's kind spreads it too");
  const counts = Array.from({ length: keys.keyShardCapacity.shards }, () => 0);
  const identifiers = 64 * keys.keyShardCapacity.shards;
  for (let index = 0; index < identifiers; index += 1) counts[keys.keyShardOf("key", `P${String(index).padStart(254, "0")}`)]! += 1;
  // 64 to a shard on average, a Poisson spread's standard deviation 8: every shard lies within 5 of them.
  assert.ok(counts.every((count) => count > 24 && count < 104), JSON.stringify(counts));
});
