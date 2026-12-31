/**
 * The ingress opens each shard before anybody writes there, and stands while one it opened is lost
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)): the compiled Workflows, Activities
 * and clients run on the stand-in for Temporal, whose operator ends or removes a shard's Workflow.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { TemporalStandIn } from "./temporal-stand-in.ts";
import { boundarySequence } from "./fixtures/boundary-sequence.ts";
import { hosted, withInstance } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { PopulationStandsError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { keyShardWorkflowId, registryShardWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { keyShardOf } = await load("population-keys") as typeof import("../src/population-keys.ts");

const code = "host.population.shardLost";
const notTaken = (error: unknown): boolean => error instanceof NotTakenError && error.code === code;
const stands = (error: unknown): boolean => error instanceof PopulationStandsError && error.code === code;
const kindOf = (answer: unknown): unknown => (answer as { readonly resolution?: { readonly kind: string } }).resolution?.kind;

const registryShardId = registryShardWorkflowId("P", 0);
const requestShardId = (request: string): string => keyShardWorkflowId("P", keyShardOf("request", request));
const ofType = (temporal: TemporalStandIn, type: string): string[] => [...temporal.executions].filter(([, [first]]) => first!.type === type).map(([workflowId]) => workflowId);
/** The key shard with the records of `first`'s process, which its next version reads and replaces. */
const processShardId = (temporal: TemporalStandIn): string => {
  const [shard, ...others] = ofType(temporal, "runKeyShard").filter((workflowId) => workflowId !== requestShardId("first"));
  assert.ok(shard !== undefined && others.length === 0);
  return shard;
};
const made = (temporal: TemporalStandIn, activity: string): number => temporal.history.filter((label) => new RegExp(`^${activity} of .* begins`, "u").test(label)).length;

/** How a shard is lost, each with what brings it back. */
const losses = {
  removed: (temporal: TemporalStandIn, workflowId: string) => temporal.remove(workflowId),
  terminated: (temporal: TemporalStandIn, workflowId: string) => {
    temporal.terminate(workflowId);
    return () => { temporal.reset(workflowId); };
  },
} as const;

type Carried = Readonly<Record<string, unknown>>;
type Host = Awaited<ReturnType<typeof withInstance>>;

/** The ingress stands: it takes nothing, and an hour adds nothing to its history. */
async function standsStill({ temporal, run, settled, publishing, deploying }: Host): Promise<void> {
  await assert.rejects(settled(publishing("refused")), notTaken);
  await assert.rejects(settled(deploying("refused")), notTaken);
  const [events, bytes, until] = [run().info.historyLength, run().info.historySize, temporal.now + 60 * 60_000];
  await temporal.settle(() => temporal.now >= until);
  assert.deepEqual([run().status, run().info.historyLength - events, run().info.historySize - bytes], ["RUNNING", 0, 0]);
}

for (const [how, lose] of Object.entries(losses)) {
  test(`a deployment that meets a ${how} key shard is refused before anything of it is taken, and taken once the shard is back`, async () => {
    const host = await withInstance();
    const { temporal, settled, deploying, publishing, took } = host;
    const back = lose(temporal, processShardId(temporal));
    await assert.rejects(settled(deploying("second")), notTaken);
    await standsStill(host);
    assert.equal(ofType(temporal, "runDeployment").length, 1);
    back();
    await temporal.settle();
    const answer = await settled(deploying("second"), true);
    assert.equal("deploymentId" in answer && answer.deploymentId, 2);
    assert.equal(kindOf(await settled(publishing("m1"), true)), "committed");
    assert.equal(took(), 1);
  });

  test(`a registration that meets a ${how} registry shard is made once the shard is back`, async () => {
    const host = await withInstance();
    const { temporal, settled, starting, publishing } = host;
    const back = lose(temporal, registryShardId);
    const started = starting("Two");
    await temporal.settle(() => false, { patient: false });
    await standsStill(host);
    back();
    assert.equal((await settled(started, true)).outcome, "committed");
    assert.equal(kindOf(await settled(publishing("m1"), true)), "ambiguous", "the registry holds both instances");
  });

  test(`a deployment whose key shard is ${how} once it had room for the records is finished when the shard is back`, async () => {
    const host = await withInstance();
    const { temporal, settled, deploying, before } = host;
    let back = (): void => undefined;
    before("writeShardRecords", () => { back = lose(temporal, processShardId(temporal)); });
    const second = deploying("second");
    await temporal.settle(() => false, { patient: false });
    assert.ok(!second.settled);
    await standsStill(host);
    back();
    const answer = await settled(second, true);
    assert.equal("deploymentId" in answer && answer.deploymentId, 2);
    assert.equal(ofType(temporal, "runDeployment").length, 2);
  });
}

for (const [how, lose] of Object.entries(losses)) {
  test(`a Message sent while the registry shard is ${how} reaches its instance once the shard is back`, async () => {
    const host = await withInstance();
    const { temporal, settled, publishing, population, calling, took } = host;
    const back = lose(temporal, registryShardId);
    await assert.rejects(settled(publishing("m1")), stands);
    await standsStill(host);
    assert.deepEqual(await settled(calling(() => population.result("m1"))), { kind: "pending", standing: code });
    assert.equal(took(), 0);
    back();
    await temporal.settle();
    const result = await settled(calling(() => population.result("m1")));
    assert.equal(result.kind === "settled" && kindOf(result.answer), "committed");
    assert.equal(took(), 1);
    assert.equal(kindOf(await settled(publishing("m2"), true)), "committed");
    assert.equal(took(), 2);
  });
}

test("a Message delivered before the registry shard ended is answered once what its instance waits for since is registered", async () => {
  const host = await hosted();
  const { temporal, settled, deploying, starting, publishing, population, calling, took, before } = host;
  const moving = await boundarySequence("message", true, ["H1", ["M"]]);
  assert.ok("deploymentId" in await settled(deploying("first", moving), true));
  assert.equal((await settled(starting("One", moving), true)).outcome, "committed");
  before("registerAtShard", () => { temporal.terminate(registryShardId); });
  await assert.rejects(settled(publishing("m1")), stands);
  assert.equal(took(), 1);
  await standsStill(host);
  temporal.reset(registryShardId);
  await temporal.settle();
  const result = await settled(calling(() => population.result("m1")));
  assert.equal(result.kind === "settled" && kindOf(result.answer), "committed");
  assert.equal(took(), 1);
  assert.equal(kindOf(await settled(publishing("m2"), true)), "noMatch", "the registry no longer names the instance");
});

test("a shard that is gone before it was opened is begun again, and only then written", async () => {
  const { temporal, settled, deploying, before } = await hosted();
  before("openShard", () => { temporal.remove(ofType(temporal, "runKeyShard")[0]!); });
  const answer = await settled(deploying("first"), true);
  assert.equal("deploymentId" in answer && answer.deploymentId, 1);
  assert.equal(ofType(temporal, "runKeyShard").length, 2);
  assert.deepEqual([made(temporal, "startShard"), made(temporal, "openShard")], [3, 3]);
});

test("a closed shard in the place of a lost one, as a late start leaves it, is not taken for it", async () => {
  const host = await withInstance();
  const { temporal, settled, starting } = host;
  const back = temporal.remove(registryShardId);
  temporal.begin("runRegistryShard", { workflowId: registryShardId, taskQueue: "q", args: [{ population: "P", shard: 0, carried: null }] }, null);
  const started = starting("Two");
  await temporal.settle(() => false, { patient: false });
  await standsStill(host);
  back();
  assert.equal((await settled(started, true)).outcome, "committed");
});

test("a request's record is absent without its shard's bit, and lost with it", async () => {
  const { temporal, settled, calling, population } = await withInstance();
  assert.equal(await settled(calling(() => population.deployment("never sent"))), null);
  const back = temporal.remove(requestShardId("first"));
  await assert.rejects(settled(calling(() => population.deployment("first"))), notTaken);
  back();
  assert.notEqual(await settled(calling(() => population.deployment("first"))), null);
});

test("the next Run of an ingress knows which shards are open", async () => {
  const { temporal, settled, deploying, publishing, starting, run, took } = await withInstance();
  const opened = made(temporal, "startShard");
  run().info.continueAsNewSuggested = true;
  assert.equal(kindOf(await settled(publishing("m1"), true)), "committed");
  await temporal.settle();
  assert.equal(run().ordinal, 2);
  assert.equal(kindOf(await settled(publishing("m2"), true)), "committed");
  assert.equal(took(), 2);
  assert.equal((await settled(starting("Two"), true)).outcome, "committed");
  assert.ok("deploymentId" in await settled(deploying("second"), true));
  // The registry's one shard and the process's stay; the second request's record opened its own.
  assert.equal(made(temporal, "startShard") - opened, 1);
});

const older = {
  "no word on its shards": [({ shards, ...carried }: Carried): Carried => { assert.ok(shards !== undefined); return carried; },
    /the carried state does not tell which shards are open/u],
  "no word on its cut and failed Signals": [({ notices, ...carried }: Carried): Carried => { assert.ok(notices !== undefined); return carried; },
    /the carried state does not tell which Signals were cut or failed/u],
  "a Timer ledger that lists single dates": [(carried: Carried): Carried => ({ ...carried, timers: [[1, 0, 3_600_000, [10_800_000]]] }),
    /the carried state holds Timer start entries of an earlier build/u],
} as const satisfies Readonly<Record<string, readonly [(carried: Carried) => Carried, RegExp]>>;

for (const [what, [olderForm, failure]] of Object.entries(older)) test(`an ingress that carries ${what} begins no shard and changes nothing`, async () => {
  const { temporal, settled, publishing, run } = await withInstance();
  run().info.continueAsNewSuggested = true;
  assert.equal(kindOf(await settled(publishing("m1"), true)), "committed");
  await temporal.settle();
  const args = run().args as { readonly carried: Carried };
  const carried = olderForm(args.carried);
  const before = temporal.executions.size;
  const ingress = temporal.begin("runPopulationIngress", { workflowId: "an older ingress", taskQueue: "q", args: [{ ...args, population: "Q", carried }] }, null);
  await temporal.settle();
  assert.match(String(ingress.taskFailure), failure);
  assert.deepEqual([ingress.status, ingress.scheduled, temporal.executions.size], ["RUNNING", [], before + 1]);
});

test("a shard is closed until it is opened by its own first Run", async () => {
  const { temporal, settled, calling } = await hosted();
  const shard = temporal.begin("runKeyShard", { workflowId: "a shard", taskQueue: "q", args: [{ population: "P", shard: 0, carried: null }] }, null);
  const handle = temporal.client().workflow.getHandle("a shard");
  const update = (name: string, given: unknown) => settled(calling(() => handle.executeUpdate(name, { args: [given] })));
  const ask = (name: string, given?: unknown) => settled(calling(() => handle.query(name, given)));
  const writes = { ordinal: 1, records: { keys: [], names: [] }, requests: [] };
  const reads: readonly (readonly [string, unknown])[] = [["keyShardRead", { keys: [], names: [] }], ["keyShardRoom", writes], ["keyShardRequest", "first"]];
  for (const [name, given] of reads) assert.equal(await ask(name, given), null, name);
  await assert.rejects(update("keyShardWrite", writes));
  await assert.rejects(update("openShard", "another Run"));
  assert.equal(await ask("shardOpened"), false);
  await update("openShard", shard.info.runId);
  await update("openShard", shard.info.runId);
  assert.equal(await ask("shardOpened"), true);
  for (const [name, given] of reads) assert.notEqual(await ask(name, given), null, name);
  assert.equal(await update("keyShardWrite", writes), null);
});

test("each shard has a bit of its own, and the bits never grow", async () => {
  const { isOpen, noShards, withOpen } = await load("population-shards") as typeof import("../src/population-shards.ts");
  assert.deepEqual([noShards.registry.length, noShards.keys.length], [Math.ceil(256 / 6), Math.ceil(1_024 / 6)]);
  let open = noShards;
  const chosen = [0, 5, 6, 255, 1_023];
  for (const shard of chosen) open = withOpen(withOpen(open, { kind: "keys", shard }), { kind: "keys", shard });
  assert.deepEqual(Array.from({ length: 1_024 }, (_, shard) => shard).filter((shard) => isOpen(open.keys, shard)), chosen);
  assert.equal(open.registry, noShards.registry);
  assert.equal(JSON.stringify(open).length, JSON.stringify(noShards).length);
  assert.throws(() => isOpen(open.keys, 1_032), TypeError);
});
