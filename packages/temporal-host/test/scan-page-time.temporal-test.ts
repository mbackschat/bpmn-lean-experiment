/**
 * Measurement of the branch `test/scan-page-time`, which never lands: how long one page of a population scan takes when
 * the Worker keeps none of the Workflows it asks. Every line it prints begins with `SCAN-PAGE-TIME`. It fails only when a
 * page asked something else than it should have, never because one was slow.
 *
 * The page is the product's own `scanPopulation`, run here outside a Worker so that no attempt's time cuts it off; a
 * Worker with room for 50 Workflows answers its Queries, so each of a page's 256 and more Workflows is replayed.
 *
 * - `shards`: a lookup no registration matches, so a page asks the 256 registry shards and nothing else;
 * - `both`: a lookup 256 instances spread over the shards match, which is a page at its bound;
 * - `chains`: the same 256 instances, registered in one shard, so a page asks them all at once and one shard;
 * - `long`: single lookups of a few shards whose Run is near its Continue-As-New.
 *
 * A population holds at most 8,192 registrations, 32 to a shard on average, so a shard's history, not its state, grows
 * with the population's age: every shard here holds 32 chains that register again and again, one Update each time.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { availableParallelism, totalmem } from "node:os";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import { PopulationClient, ProcessClient, Scheduling, processInstanceWorkflowId, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";
import { Client } from "@temporalio/client";
import { MockActivityEnvironment, type TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import type { ScanRequest } from "../src/population-contract.ts";

const built = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { createPopulationActivities } = await built("population-activities") as typeof import("../src/population-activities.ts");
const { addressKey, keyedLookup, registrationUpdateId, registryShardOf, registryShardWorkflowId } =
  await built("population-address") as typeof import("../src/population-address.ts");
const { registryCapacity } = await built("population-registry") as typeof import("../src/population-registry.ts");
const { registryLookupQuery, registryRegisterUpdate, registryShardWorkflowType } = {
  ...await built("protocol") as typeof import("../src/protocol.ts"), ...await built("population-contract") as typeof import("../src/population-contract.ts"),
};

const taskQueue = "bpmn-lean-scan-page-time";
const population = `pages-${randomUUID()}`;
/** Holds the same instances in one shard. */
const oneShard = `${population}-one`;
/** Holds the few shards near their Continue-As-New. */
const longLived = `${population}-long`;
const { shards } = registryCapacity;
const chains = 256;
const livePerShard = 32;
const longShards = 8;
/** Five events an Update and a suggestion to continue as new at 4,096 events leave room for about 800. */
const longUpdates = 700;
/** From the test's start: no page begins later, so the job ends within its 15 minutes. */
const stopMs = 8.5 * 60_000;
const config: HostConfig = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };

const channel = (operation: string, message: string) =>
  ({ kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: operation, messageId: message });
const correlated = channel("Operation_ConfirmSettlement", "Message_SettlementConfirmed");
const changing = channel("Operation_ChangeReference", "Message_ReferenceChanged");
const text = (value: string) => ({ kind: "string", value });

const put = (what: string, value: object): void => { console.log(`SCAN-PAGE-TIME ${JSON.stringify({ what, ...value })}`); };
const round = (value: number): number => Math.round(value * 10) / 10;
const sum = (values: readonly number[]): number => values.reduce((total, value) => total + value, 0);
function spread(values: readonly number[]) {
  if (values.length === 0) return null;
  const sorted = [...values].sort((left, right) => left - right);
  const at = (share: number): number => round(sorted[Math.ceil(share * sorted.length) - 1]!);
  return { n: sorted.length, mean: round(sum(sorted) / sorted.length), p50: at(0.5), p95: at(0.95), max: at(1) };
}

/** Runs `each` for every item, at most `lanes` at a time. */
async function inLanes<T>(items: readonly T[], lanes: number, each: (item: T) => Promise<void>): Promise<void> {
  const left = items.values();
  await Promise.all(Array.from({ length: lanes }, async () => { for (const item of left) await each(item); }));
}

let environment: TestWorkflowEnvironment;
let program: JsonValue;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: taskQueue, downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  const profile = JSON.parse(await readFile(new URL("../../../profiles/bpmn-2.0.2/profile.json", import.meta.url), "utf8")) as
    Readonly<{ bpmn?: Readonly<{ relationships?: readonly string[] }> }>;
  const read = await readKernelProgram({ bytes: await readFile(new URL("fixtures/settlement-loop.bpmn", import.meta.url)), overlay: null,
    profile: "bpmn-2.0.2", limits: { maxBytes: 1_048_576, parserDeadlineMs: 5_000 } }, kernelProfileOptions(profile.bpmn?.relationships ?? []));
  if (read.kind === "refused") throw new Error(`the kernel reader refused the model: ${read.code}`);
  program = JSON.parse(JSON.stringify(read.program)) as JsonValue;
});

after(async () => { await environment.teardown(); });

/** A registry shard and the Updates it took here. */
interface Shard {
  readonly population: string;
  readonly shard: number;
  readonly chains: readonly string[];
  updates: number;
}

/** The first `count` shards of `of`, each with chains the spread assigns to it. */
function shardsOf(of: string, count: number): readonly Shard[] {
  const named = Array.from({ length: count }, (): string[] => []);
  for (let ordinal = 0; named.some((held) => held.length < livePerShard); ordinal += 1) {
    const workflowId = processInstanceWorkflowId(of, `registered-${String(ordinal)}`);
    const held = named[registryShardOf(workflowId, shards)];
    if (held !== undefined && held.length < livePerShard) held.push(workflowId);
  }
  return named.map((held, shard) => ({ population: of, shard, chains: held, updates: 0 }));
}

async function startShard({ population: of, shard }: Pick<Shard, "population" | "shard">): Promise<void> {
  await environment.client.workflow.start(registryShardWorkflowType, { workflowId: registryShardWorkflowId(of, shard), taskQueue,
    workflowIdConflictPolicy: "USE_EXISTING", args: [{ population: of, shard, carried: null }] });
}

async function register(of: Pick<Shard, "population" | "shard">, workflowId: string, revision: number, address: JsonValue): Promise<void> {
  const registration = { workflowId, processInstanceId: workflowId, deploymentId: 1, revision, addresses: [addressKey({ message: { channel: address } })] };
  const { refused } = await environment.client.workflow.getHandle(registryShardWorkflowId(of.population, of.shard)).executeUpdate(registryRegisterUpdate,
    { args: [{ registration, admitsNew: true, keyRoom: 1_024 }], updateId: registrationUpdateId(registration) });
  assert.equal(refused, null);
}

/** One more Update of the shard: its chains in turn, each at its next revision, waiting for a Message nobody here publishes. */
async function grow(shard: Shard): Promise<void> {
  const { updates, chains: held } = shard;
  await register(shard, held[updates % held.length]!, Math.floor(updates / held.length) + 1, changing);
  shard.updates += 1;
}

const history = async (workflowId: string) => {
  const { historyLength, historySize } = await environment.client.workflow.getHandle(workflowId).describe();
  return { events: historyLength, bytes: historySize ?? null };
};
const shardHistories = async (of: readonly Shard[]) => ({
  updates: { least: Math.min(...of.map(({ updates }) => updates)), most: Math.max(...of.map(({ updates }) => updates)) },
  ofOne: await history(registryShardWorkflowId(of[0]!.population, of[0]!.shard)),
});

test("a scan page's time without a cache", { timeout: 10.5 * 60_000 }, async () => {
  const began = Date.now();
  put("machine", { node: process.version, cpus: availableParallelism(), memoryMiB: Math.round(totalmem() / 1_048_576) });
  const instances = Array.from({ length: chains }, (_, at) => ({ id: `i-${String(at)}`, inputs: 0 }));
  type Instance = (typeof instances)[number];
  const processes = new ProcessClient(environment.client, taskQueue);
  const ingress = new PopulationClient(environment.client, taskQueue, population, config);
  const addressOf = ({ id }: Instance): string => processInstanceWorkflowId(population, id);
  /** One more input of the instance, which writes the value its variable has, so its registration stays as it is. */
  const give = async (instance: Instance): Promise<void> => {
    const activation = instance.inputs + 1;
    const { outcome, code } = await processes.deliver(addressOf(instance), { kind: "deliver", commandId: `input-${String(activation)}`,
      occurrence: { processInstanceId: instance.id, elementId: "MessageCatch_ReferenceChanged", activation },
      trigger: { kind: "message", channel: changing }, correlation: [], payload: text(instance.id) });
    assert.equal(outcome, "committed", code ?? undefined);
    instance.inputs = activation;
  };

  // The scan the ingress orders for a publication, taken from a real one.
  const scans: ScanRequest["action"][] = [];
  const activities = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const withWorker = async (maxCachedWorkflows: number, run: () => Promise<void>): Promise<void> => {
    const worker = await Worker.create({ connection: environment.nativeConnection, taskQueue, workflowBundle: await loadWorkflowBundle(), maxCachedWorkflows,
      activities: { ...activities, scanPopulation: (request: ScanRequest) => { scans.push(request.action); return activities.scanPopulation(request); } } });
    await worker.runUntil(run);
  };

  // Every Query the measured pages ask, timed.
  let asked: { readonly shard: boolean; readonly ms: number }[] = [];
  const timing = new Client({ connection: environment.connection, interceptors: { workflow: [{ query: async (input, next) => {
    const from = performance.now();
    try {
      return await next(input);
    } finally {
      asked.push({ shard: input.queryType === registryLookupQuery.name, ms: performance.now() - from });
    }
  } }] } });
  const summaries: object[] = [];
  /** Up to three pages of `action`: a third only within `boxMs`, and none but the first past `stopMs`. */
  const pages = async (stage: number, of: string, request: Omit<ScanRequest, "from">, expected: Readonly<{ shards: number; chains: number }>, boxMs: number) => {
    const name = { stage, of };
    if (Date.now() - began > stopMs) { put("skipped", name); return; }
    const taken: { readonly ms: number; readonly shardsMs: number; readonly chainsMs: number; readonly slowestShardMs: number; readonly msPerShard: number }[] = [];
    for (const from = Date.now(); taken.length === 0 || (Date.now() - began < stopMs && (taken.length < 2 || (taken.length < 3 && Date.now() - from < boxMs)));) {
      asked = [];
      const sent = performance.now();
      await new MockActivityEnvironment(undefined, { client: timing }).run(createPopulationActivities().scanPopulation, { ...request, from: null });
      const ms = performance.now() - sent;
      const lookups = asked.filter(({ shard }) => shard).map((question) => question.ms);
      const questions = asked.filter(({ shard }) => !shard).map((question) => question.ms);
      // A page asks one shard after another and a shard's chains only after its answer, so the lookups' times add up.
      taken.push({ ms: round(ms), shardsMs: round(sum(lookups)), chainsMs: round(ms - sum(lookups)), slowestShardMs: round(Math.max(...lookups)),
        msPerShard: round(sum(lookups) / lookups.length) });
      put("page", { ...name, ordinal: taken.length, ...taken.at(-1)!, perShard: spread(lookups), perChain: spread(questions) });
      assert.deepEqual({ chains: questions.length, shards: lookups.length >= expected.shards }, { chains: expected.chains, shards: true });
    }
    const most = (part: keyof (typeof taken)[number]) => Math.max(...taken.map((page) => page[part]));
    const mean = (part: keyof (typeof taken)[number]) => round(sum(taken.map((page) => page[part])) / taken.length);
    summaries.push({ ...name, pages: taken.length, meanMs: mean("ms"), slowestMs: most("ms"), slowestLookupMs: most("slowestShardMs"),
      ...(expected.shards === 1 ? {} : { meanMsPerShard: mean("msPerShard") }),
      ...(expected.chains === 0 ? {} : { meanMsPerChain: round(mean("chainsMs") / expected.chains) }) });
  };

  const spreadShards = shardsOf(population, shards);
  const longOnes = shardsOf(longLived, longShards);
  /** Grows everything side by side to its target, or as far as `boxMs` allows, the 256 shards evenly. */
  const setUp = async (stage: number, updates: number, long: number, inputs: number, boxMs: number): Promise<void> => {
    const from = Date.now();
    const goesOn = (): boolean => Date.now() - from < boxMs;
    const before = sum([...spreadShards, ...longOnes].map((shard) => shard.updates)) + sum(instances.map((instance) => instance.inputs));
    await Promise.all([
      (async () => {
        while (goesOn() && spreadShards[0]!.updates < updates) {
          await inLanes(spreadShards, 24, async (shard) => { for (let step = 0; step < 4; step += 1) await grow(shard); });
        }
      })(),
      inLanes(longOnes, longShards, async (shard) => { while (goesOn() && shard.updates < long) await grow(shard); }),
      inLanes(instances, 8, async (instance) => { while (goesOn() && instance.inputs < inputs) await give(instance); }),
    ]);
    const all = sum([...spreadShards, ...longOnes].map((shard) => shard.updates)) + sum(instances.map((instance) => instance.inputs)) - before;
    put("setup", { stage, seconds: round((Date.now() - from) / 1_000), updates: all, perSecond: round(all / (Date.now() - from) * 1_000) });
  };
  /** What a page finds at `stage`; each Workflow takes one more input first, so the measured Worker is the one the server asks. */
  const settle = async (stage: number): Promise<void> => {
    const from = Date.now();
    await inLanes(spreadShards, 128, grow);
    await inLanes(longOnes, longShards, grow);
    await inLanes(instances, 128, give);
    const inputs = instances.map((instance) => instance.inputs);
    put("histories", { stage, seconds: round((Date.now() - from) / 1_000), livePerShard, shards: await shardHistories(spreadShards),
      long: await shardHistories(longOnes),
      chains: { inputs: { least: Math.min(...inputs), most: Math.max(...inputs) }, ofOne: await history(addressOf(instances[0]!)) } });
  };
  let scan!: Extract<ScanRequest["action"], { readonly kind: "scanMessage" }>;
  const measure = async (stage: number): Promise<void> => {
    const nobody = { ...scan, lookup: { ...scan.lookup, channel: channel("Operation_ConfirmSettlement", "Message_NobodyWaitsFor") } } as typeof scan;
    await pages(stage, "shards", { population, action: nobody }, { shards, chains: 0 }, 30_000);
    await pages(stage, "chains", { population: oneShard, action: scan }, { shards: 1, chains }, 20_000);
    // The page ends at its last chain, whose shard need not be the last.
    await pages(stage, "both", { population, action: scan }, { shards: shards / 2, chains }, 20_000);
  };

  try {
    await withWorker(2_000, async () => {
      const deployed = await ingress.registerDeployment({ deploymentRequestId: "pages", digest: "pages", program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, 1);
      const from = Date.now();
      // The ingress takes ten Updates at a time, and each start registers there.
      await inLanes(instances, 8, async (instance) => {
        const { outcome, code } = await processes.start({ workflowId: addressOf(instance), program, config, population: { population, deploymentId: 1 },
          start: { kind: "start", commandId: "start", instanceId: instance.id, variables: [{ name: "Property_SettlementReference", value: text(instance.id) }] } });
        assert.equal(outcome, "committed", code ?? undefined);
      });
      put("instances", { started: chains, seconds: round((Date.now() - from) / 1_000) });
      await inLanes([...spreadShards, ...longOnes, { population: oneShard, shard: 0 }], 32, startShard);
      await inLanes(instances, 16, (instance) => register({ population: oneShard, shard: 0 }, addressOf(instance), 1, correlated));
      const answer = await ingress.command("publish", { commandId: "nobody", address: { channel: correlated, definition: { deploymentId: 1 } },
        criteria: [{ target: { kind: "processVariable", name: "CorrelationKey_SettlementReference" }, expected: text("nobody") }],
        variables: [], mode: "executionsOnly" });
      assert.equal("refused" in answer ? answer.refused : (answer.resolution as Readonly<{ kind: string }>).kind, "noMatch");
      const found = scans.find((action) => action.kind === "scanMessage");
      if (found?.kind !== "scanMessage") throw new Error("the publication ordered no Message scan");
      assert.equal(keyedLookup(found.lookup).kind, "message");
      scan = found;
      await setUp(1, livePerShard, longUpdates, 9, 45_000);
    });
    await withWorker(50, async () => {
      await settle(1);
      await measure(1);
    });
    if (Date.now() - began > stopMs) { put("skipped", { stage: 2 }); return; }
    await withWorker(2_000, () => setUp(2, 4 * livePerShard, longUpdates, 29, 100_000));
    await withWorker(50, async () => {
      await settle(2);
      const lookup = keyedLookup(scan.lookup);
      const timed = async (of: readonly Shard[], lanes: number): Promise<readonly number[]> => {
        const times: number[] = [];
        await inLanes(of, lanes, async (shard) => {
          const from = performance.now();
          await environment.client.workflow.getHandle(registryShardWorkflowId(shard.population, shard.shard)).query(registryLookupQuery, lookup, null);
          times.push(performance.now() - from);
        });
        return times;
      };
      // The 256 lookups between two rounds of the long ones leave none of these in the Worker's memory.
      const long: number[] = [];
      for (const ordinal of [1, 2]) {
        const from = performance.now();
        const times = await timed(spreadShards, 24);
        put("sideBySide", { stage: 2, ordinal, lanes: 24, ms: round(performance.now() - from), perShard: spread(times) });
        long.push(...await timed(longOnes, 1));
      }
      put("long", { stage: 2, perShard: spread(long), pageOfSuchShardsMs: round(sum(long) / long.length * shards) });
      await measure(2);
    });
  } finally {
    for (const summary of summaries) put("summary", summary);
    put("end", { seconds: round((Date.now() - began) / 1_000) });
  }
});
