/**
 * A population scan crosses from the scan Activity to the ingress in pages: an unpaged answer listing every chain a
 * lookup finds passes Temporal's 2 MB payload limit for one Activity result at a few thousand chains with long
 * identities, and the Activity then fails on every attempt.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CancelledFailure } from "@temporalio/activity";
import { WorkflowNotFoundError, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import { defaultBounds } from "@bpmn-lean/kernel";

import type { ClosingAnswer, ClosingPosition, ClosingRequest, ThrownSignal } from "../src/population-closing.ts";
import { queryClient } from "./fixtures/query-service.ts";

const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const registry = await import(new URL("../dist/population-registry.js", import.meta.url).href) as
  typeof import("../src/population-registry.ts");
const address = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const scan = await import(new URL("../dist/population-scan.js", import.meta.url).href) as typeof import("../src/population-scan.ts");
const { canonicalBytes, chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const history = await import(new URL("../dist/population-history.js", import.meta.url).href) as
  typeof import("../src/population-history.ts");
const { compareStrings } = await import("@bpmn-lean/kernel");
const { populationCapacity } = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const { registrationCapacityCode } = await import(new URL("../dist/population-registration.js", import.meta.url).href) as
  typeof import("../src/population-registration.ts");

/** Temporal's limit on one payload, an Activity's result among them (`limit.blobSize.error`, 2 MB). */
const payloadLimit = 2 * 1024 * 1024;
const population = "P";
const signal = { name: "S" };

/** A chain's Workflow ID, its instance identity at the kernel's bound, and its one Signal receiver naming that identity. */
const chainId = (index: number) => address.processInstanceWorkflowId(population, `chain-${String(index)}`);
const identity = (index: number) => `${String(index)}-`.padEnd(defaultBounds.instanceIdentityBytes, "i");
const receiver = (index: number) => ({ processInstanceId: identity(index), elementId: "e".repeat(255), activation: 1 });

/**
 * A client over registry shards holding every chain, each chain answering one Signal receiver, and `deployments`
 * deployment Workflows that start nothing on the Signal, but those `starting` names, which start one instance each.
 * The chains `silent` names reach no receiver, Temporal holds the deployments `lost` names no more, and `asked` lists the
 * chains and deployments a scan's question reached.
 */
function populationClient(chains: number, deployments: number, starting: ReadonlySet<number> = new Set(),
  { silent = () => false, lost = () => false, asked = [] }: { readonly silent?: (index: number) => boolean;
    readonly lost?: (deploymentId: number) => boolean; readonly asked?: string[] } = {}): Client {
  const shards = Array.from({ length: registry.registryCapacity.shards }, () => registry.emptyShard);
  for (let index = 0; index < chains; index += 1) {
    const workflowId = chainId(index);
    const shard = address.registryShardOf(workflowId, registry.registryCapacity.shards);
    const [state, registered] = registry.shardRegister({ population, shard }, shards[shard]!, address.keyedRegistration({
      workflowId, processInstanceId: identity(index), deploymentId: 1, revision: 1,
      addresses: [{ signal }],
    }), true, registrationCapacityCode, populationCapacity.addressKeys);
    assert.equal(registered.verdict.kind, "current");
    shards[shard] = state;
  }
  const byShard = new Map(shards.map((state, shard) => [address.registryShardWorkflowId(population, shard), state] as const));
  const byDeployment = new Map(Array.from({ length: deployments }, (_, index) => [address.deploymentWorkflowId(population, index + 1), index + 1] as const));
  const chainIndex = new Map(Array.from({ length: chains }, (_, index) => [chainId(index), index] as const));
  return queryClient(async (workflowId, name, args) => {
    const shard = byShard.get(workflowId);
    if (shard !== undefined && name === "registryLookup") {
      return registry.shardLookup(shard, args[0] as import("../src/population-registry.ts").KeyedLookup, args[1] as string | null);
    }
    if (shard !== undefined && name === "registryIdentityLookup") {
      return registry.shardIdentityLookup(shard, args[0] as import("../src/population-registry.ts").KeyedLookup,
        args[1] as import("../src/population-registry.ts").IdentityAfter | null, args[2] as number);
    }
    const index = chainIndex.get(workflowId);
    if (index !== undefined && name === "signalReceivers") {
      asked.push(workflowId);
      return { instanceId: identity(index), receivers: scan.packReceivers(silent(index) ? [] : [receiver(index)]), refusesVariables: false };
    }
    const deploymentId = byDeployment.get(workflowId) ?? 0;
    if (byDeployment.has(workflowId) && lost(deploymentId)) {
      if (name !== "summary") asked.push(workflowId);
      throw new WorkflowNotFoundError("workflow not found", workflowId, undefined);
    }
    if (byDeployment.has(workflowId) && name === "startReceivers") {
      asked.push(workflowId);
      return { receivers: starting.has(deploymentId) ? [{ deploymentId, startEvent: "S" }] : [], refusesVariables: false };
    }
    if (byDeployment.has(workflowId) && name === "summary") return { deploymentId };
    throw new Error(`unexpected Query ${name} of ${workflowId}`);
  });
}

test("a Signal scan of every registered chain at the widest identities answers pages within the page bound, which join to every chain once", async () => {
  const chains = populationCapacity.registrations;
  const deployments = populationCapacity.deployments;
  const client = populationClient(chains, deployments);
  const action = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: Array.from({ length: deployments }, (_, index) => index + 1),
    address: signal, variables: [], emitter: null } as const;
  const run = createPopulationActivities().scanPopulation;
  const pages: import("../src/population-scan.ts").ScanPage[] = [];
  for (let from: import("../src/population-scan.ts").ScanCursor | null = null, first = true; first || from !== null; first = false) {
    const page: import("../src/population-scan.ts").ScanPage = await new MockActivityEnvironment(undefined, { client }).run(run, { population, action, from });
    pages.push(page);
    from = page.next;
    assert.ok(pages.length <= 100, "the pages end");
  }
  assert.ok(scan.scanPageBytes + scan.scanPageEnvelopeBytes < payloadLimit);
  for (const page of pages) assert.ok(canonicalBytes(page) <= scan.scanPageBytes + scan.scanPageEnvelopeBytes, `a page of ${String(canonicalBytes(page))} B`);
  const joined = scan.joinScanAnswers(pages.map((page) => scan.unpackScanAnswer(page.answer)));
  assert.equal(joined.kind, "signalScan");
  if (joined.kind !== "signalScan") return;
  // Compared as one text each: the deep-equality budget refuses lists this long (ENGINEERING-POLICY.md).
  assert.equal(joined.chains.map((entry) => entry.workflowId).sort().join("\n"),
    Array.from({ length: chains }, (_, index) => chainId(index)).sort().join("\n"), "every chain once");
  assert.equal(joined.starts.map((start) => start.deploymentId).join(","), action.deployments.join(","), "every deployment once, in the order named");
});

// Entries alone would bound no page's time: a chain that reaches nothing adds none, and small answers fill no page.
for (const kind of ["scanSignal", "scanSnapshot"] as const) {
  test(`${kind}: a page ends once it asked its count of Workflows, whatever they answer, and the pages join to every receiver once`, async () => {
    const [chains, deployments] = [600, 300];
    const asked: string[] = [];
    // Of the chains only the one of greatest identity answers, so a page of others holds no entry at all.
    const last = Array.from({ length: chains }, (_, index) => index).sort((left, right) => compareStrings(identity(left), identity(right))).at(-1)!;
    const client = populationClient(chains, deployments, new Set([deployments]), { silent: (index) => index !== last, asked });
    const action = { lookup: { kind: "signal", address: signal }, deployments: Array.from({ length: deployments }, (_, index) => index + 1),
      address: signal, variables: [], emitter: null } as const;
    const activities = createPopulationActivities();
    const counts: number[] = [];
    const entries: number[] = [];
    const joined = await scan.scanPages<unknown>(async (from) => {
      const before = asked.length;
      const environment = new MockActivityEnvironment(undefined, { client });
      const page = await (kind === "scanSignal"
        ? environment.run(activities.scanPopulation, { population, action: { ...action, kind }, from: from as import("../src/population-scan.ts").ScanCursor | null })
        : environment.run(activities.scanSnapshot, { population, action: { ...action, kind, reach: 9 }, from: from as import("../src/population-snapshot.ts").SnapshotCursor | null, want: 10 }));
      counts.push(asked.length - before);
      entries.push(scan.scanReceivers(scan.unpackScanAnswer(page.answer)));
      assert.ok(counts.length <= 100, "the pages end");
      return page;
    }, null, () => true);
    assert.deepEqual([Math.max(...counts), counts.length], [scan.scanPageWorkflows, Math.ceil((chains + deployments) / scan.scanPageWorkflows)], counts.join(" "));
    assert.ok(entries.includes(0), `a page of chains that reach nothing holds no entry: ${entries.join(" ")}`);
    assert.equal(new Set(asked).size, chains + deployments, "every chain and deployment is asked");
    assert.equal(asked.length, chains + deployments, "and once");
    assert.ok(joined?.answer.kind === "signalScan");
    if (joined?.answer.kind !== "signalScan") return;
    assert.deepEqual(joined.answer.chains.map((chain) => chain.workflowId), [chainId(last)]);
    assert.deepEqual(joined.answer.starts.filter((start) => start.receivers.length > 0).map((start) => start.deploymentId), [deployments]);
  });
}

// A lost deployment adds no entry, so only the count ends a page of them.
for (const kind of ["scanSignal", "scanSnapshot", "scanMessageStarts", "scanConditionalStarts"] as const) {
  test(`${kind}: a page ends once it asked its count of deployments, though every one is lost, and the pages count each once`, async () => {
    const { deployments } = populationCapacity;
    const asked: string[] = [];
    const client = populationClient(0, deployments, new Set(), { lost: () => true, asked });
    const action = { kind, lookup: { kind: "signal", address: signal }, deployments: Array.from({ length: deployments }, (_, index) => index + 1),
      address: signal, variables: [], emitter: null, message: {}, reach: 0 };
    const activities = createPopulationActivities();
    const counts: number[] = [];
    const joined = await scan.scanPages<never>(async (from) => {
      const before = asked.length;
      const environment = new MockActivityEnvironment(undefined, { client });
      const page = await (kind === "scanSnapshot" ? environment.run(activities.scanSnapshot, { population, action, from, want: 1 } as never)
        : environment.run(activities.scanPopulation, { population, action, from } as never));
      counts.push(asked.length - before);
      return page as never;
    }, null, () => true);
    assert.deepEqual([Math.max(...counts), counts.length], [scan.scanPageWorkflows, deployments / scan.scanPageWorkflows], counts.join(" "));
    assert.equal(new Set(asked).size, deployments, "every deployment is asked");
    assert.deepEqual((joined?.answer as { readonly lost?: unknown }).lost, { count: deployments, first: 1 });
  });
}

/** The mocked Activity that closes a cascade; `begun` holds the details of the attempt before it, `beats` those it reports. */
async function closeCascade(client: Client, request: ClosingRequest, begun?: ClosingPosition, beats: ClosingPosition[] = []): Promise<ClosingAnswer> {
  const environment = new MockActivityEnvironment(begun === undefined ? undefined : { heartbeatDetails: begun }, { client });
  environment.on("heartbeat", (position: ClosingPosition) => { beats.push(position); });
  return environment.run(createPopulationActivities().firstReceiver, request) as Promise<ClosingAnswer>;
}

// However many pages of silent Workflows come before the first receiver, the read that closes a cascade records its
// request and its answer once, and its attempts pass over no page again that an earlier one read.
test("the read that closes a cascade records one request and one answer, and an attempt goes on where the last one stood", async () => {
  const { registrations: chains, deployments } = populationCapacity;
  // The Signal's variables at the widest argument a chain carries, which holds what it threw.
  const action = { kind: "scanSnapshot", lookup: { kind: "signal", address: signal }, deployments: Array.from({ length: deployments }, (_, index) => index + 1),
    address: signal, variables: ["v".repeat(chainCapacity.continuationBytes)], emitter: null, reach: 0 } as const;
  const asked: string[] = [];
  const client = populationClient(chains, deployments, new Set([deployments]),
    { silent: () => true, lost: (deploymentId) => deploymentId < deployments, asked });
  const beats: ClosingPosition[] = [];
  let [read, bytes] = [0, 0];
  const answer = await history.budgetedScan(population, action, { room: () => false, mayRoll: () => false, ahead: () => [action] }, {
    page: () => assert.fail("a snapshot reads no scan page"),
    snapshot: () => assert.fail("no page fits the budget"),
    closing: async (request) => {
      read += 1;
      const answered = await closeCascade(client, request, undefined, beats);
      bytes += canonicalBytes(request) + canonicalBytes(answered);
      asked.length = 0;
      const [half, again] = [Math.floor(beats.length / 2), await closeCascade(client, request, beats[Math.floor(beats.length / 2)])];
      assert.deepEqual(again, answered, "the attempt that goes on answers the same");
      assert.equal(asked.length, chains + deployments - (half + 1) * scan.scanPageWorkflows, "and asks nobody again");
      return answered;
    },
  });
  assert.ok(answer?.kind === "closed");
  if (answer?.kind !== "closed") return;
  assert.deepEqual([read, answer.passed, answer.first?.starts.map((start) => start.deploymentId), answer.lost], [1, 0, [deployments], { count: deployments - 1, first: 1 }]);
  assert.equal(beats.length, (chains + deployments) / scan.scanPageWorkflows - 1, "each page but the last is reported");
  assert.ok(bytes < chainCapacity.continuationBytes + scan.scanPageBytes, `${String(bytes)} B`);
});

test("the read that closes a cascade passes over the Signals that reach nobody, and ends with its cancellation", async () => {
  const named = (name: string): ThrownSignal => ({ lookup: { kind: "signal", address: { tag: "Named", name } as never }, address: signal, variables: [], emitter: null });
  const client = populationClient(3, 2, new Set([2]), { silent: (index) => index !== 1 });
  const nobody = named("nobody");
  const [silent, one] = [{ population, deployments: [1], signals: [nobody, nobody, nobody] }, { population, deployments: [1], signals: [nobody, nobody, { ...nobody, lookup: { kind: "signal", address: signal } } as ThrownSignal, nobody] }];
  assert.deepEqual(await closeCascade(client, silent), { passed: 3, first: null, lost: null });
  const answer = await closeCascade(client, one);
  assert.deepEqual([answer.passed, answer.first?.chains.map((chain) => chain.instanceId)], [2, [identity(1)]]);
  const beats: ClosingPosition[] = [];
  const environment = new MockActivityEnvironment(undefined, { client });
  environment.on("heartbeat", (position: ClosingPosition) => {
    beats.push(position);
    environment.cancel();
  });
  await assert.rejects(environment.run(createPopulationActivities().firstReceiver, silent), CancelledFailure);
  await new Promise((resolve) => setTimeout(resolve, 50));
  assert.equal(beats.length, 1, "it asks for no Signal more");
});

// The next attempt asks the same Workflows from the page's beginning, so what a cut-off one still asks only delays it.
for (const [name, chains, deployments] of [["chains", 200, 0], ["deployments", 0, 200]] as const) {
  for (const kind of ["scanSignal", "scanSnapshot"] as const) {
    test(`${kind}: an attempt cut off while it asks ${name} asks nothing after the questions under way`, async () => {
      const asked: string[] = [];
      const served = populationClient(chains, deployments, new Set(), { asked });
      let queries = 0;
      const environment = new MockActivityEnvironment(undefined, { client: queryClient((workflowId, query, args) => {
        queries += 1;
        if (asked.length > 0) environment.cancel();
        return served.workflow.getHandle(workflowId).query({ name: query } as never, ...args as []);
      }) });
      // One Workflow is asked at a time, so that the cut falls between two questions.
      const { pageEntries } = registry.registryCapacity;
      Object.assign(registry.registryCapacity, { pageEntries: 1 });
      try {
        const action = { lookup: { kind: "signal", address: signal }, deployments: Array.from({ length: deployments }, (_, index) => index + 1),
          address: signal, variables: [], emitter: null } as const;
        const activities = createPopulationActivities();
        await assert.rejects(async () => kind === "scanSignal"
          ? environment.run(activities.scanPopulation, { population, action: { ...action, kind }, from: null })
          : environment.run(activities.scanSnapshot, { population, action: { ...action, kind, reach: 1_000 }, from: null, want: 1_001 }), CancelledFailure);
        const atCut = queries;
        for (let turn = 0; turn < 2_000; turn += 1) await new Promise((resolve) => setImmediate(resolve));
        assert.ok(queries - atCut <= 16, `${String(queries - atCut)} Queries after the cut, ${String(atCut)} before it`);
        assert.ok(asked.length < 40, `${String(asked.length)} Workflows asked`);
      } finally {
        Object.assign(registry.registryCapacity, { pageEntries });
      }
    });
  }
}

// CIB-LIM-0158: a page that ends by its count is recorded with its request and cursor like a full one. Where every page
// does, a chain's entry averages below a page's bytes over its count, so the widest such scan is this one.
test("a scan of every registration and deployment whose pages end by their count fits a fresh Run's history", () => {
  const cursor = { shard: registry.registryCapacity.shards, after: "\u0001".repeat(1_000), deployment: populationCapacity.deployments };
  const request = canonicalBytes({ population: "p".repeat(255), from: cursor,
    action: { kind: "scanMessage", lookup: "k".repeat(1_024), publication: "x".repeat(chainCapacity.stimulusBytes) } });
  const named = canonicalBytes(Array.from({ length: populationCapacity.deployments }, (_, index) => index + 1));
  const pages = Math.ceil((populationCapacity.registrations + populationCapacity.deployments) / scan.scanPageWorkflows);
  const entries = populationCapacity.registrations * (scan.scanPageBytes / scan.scanPageWorkflows);
  const recorded = chainCapacity.continuationBytes + entries + pages * (request + named + scan.scanPageEnvelopeBytes);
  assert.ok(history.historyRoom(history.historyBudget.bytes, { bytes: recorded, events: pages * history.historyBudget.pageEvents },
    history.scanPageCost(request) + named, history.historyBudget.pageEvents), `${String(recorded)} B in ${String(pages)} pages`);
});

// Finding 8 of the cold audit: every page a scan reads is an Activity result in the ingress's Event History, which
// Temporal ends at 50 MiB (`limit.historySize.error`), and a scan read every chain before its answer was refused past
// the cap. A capped scan stops once its receivers pass the cap, so it records at most the cap's receivers and one page.
test("a capped Signal scan stops once its receivers pass the cap, recording at most that many receivers and one page", async () => {
  const chains = populationCapacity.registrations;
  const client = populationClient(chains, 0);
  const action = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: [], address: signal,
    variables: [], emitter: null } as const;
  const run = createPopulationActivities().scanPopulation;
  const read = (from: import("../src/population-scan.ts").ScanCursor | null): Promise<import("../src/population-scan.ts").ScanPage> =>
    new MockActivityEnvironment(undefined, { client }).run(run, { population, action, from });
  const capped = await scan.scanPages(read, populationCapacity.receivers, () => true);
  assert.ok(capped !== null);
  const { answer, recordedBytes } = capped;
  assert.ok(scan.scanReceivers(answer) > populationCapacity.receivers, "the answer passes the cap");
  const entry = canonicalBytes({ workflowId: chainId(0), instanceId: identity(0), receivers: scan.packReceivers([receiver(0)]), refusesVariables: false }) + 1;
  const bound = (populationCapacity.receivers + 1) * entry + scan.scanPageBytes + 3 * scan.scanPageEnvelopeBytes;
  assert.ok(recordedBytes <= bound, `${String(recordedBytes)} B recorded, at most ${String(bound)}`);
  const whole = await scan.scanPages(read, null, () => true);
  assert.ok(whole !== null);
  assert.equal(scan.scanReceivers(whole.answer), chains, "uncapped, the scan reads every chain");
  assert.ok(whole.recordedBytes > 4 * recordedBytes, `${String(whole.recordedBytes)} B uncapped`);
});

// CIB-LIM-0158: a scan reads a page only while the Run's history leaves room for it under the budget, counting the
// page's request and its widest result, since an Activity result past the budget cannot be taken back.
test("a scan reads a page only while the Run's history leaves room for it, and answers nothing once it does not", async () => {
  const client = populationClient(3_000, 0);
  const action = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: [], address: signal,
    variables: [], emitter: null } as const;
  const run = createPopulationActivities().scanPopulation;
  const budgeted = async (budget: number) => {
    const usage = { bytes: 0, events: 0 };
    const read = async (from: import("../src/population-scan.ts").ScanCursor | null): Promise<import("../src/population-scan.ts").ScanPage> => {
      const page: import("../src/population-scan.ts").ScanPage = await new MockActivityEnvironment(undefined, { client }).run(run, { population, action, from });
      usage.bytes += canonicalBytes({ population, action, from }) + canonicalBytes(page);
      usage.events += history.historyBudget.pageEvents;
      return page;
    };
    const room = (from: import("../src/population-scan.ts").ScanCursor | null) =>
      history.historyRoom(budget, usage, history.scanPageCost({ population, action, from }), history.historyBudget.pageEvents);
    return { answer: await scan.scanPages(read, null, room), usage };
  };
  const whole = await budgeted(history.historyBudget.bytes);
  assert.ok(whole.answer !== null && scan.scanReceivers(whole.answer.answer) === 3_000, "within the budget the scan reads every chain");
  assert.ok(whole.usage.bytes > 3 * scan.scanPageBytes, `the whole scan recorded ${String(whole.usage.bytes)} B`);
  const cut = await budgeted(3 * scan.scanPageBytes);
  assert.equal(cut.answer, null, "past the budget the scan answers nothing");
  assert.ok(cut.usage.bytes <= 3 * scan.scanPageBytes, `${String(cut.usage.bytes)} B recorded, within the budget`);
  assert.ok(cut.usage.bytes > scan.scanPageBytes, "it read the pages the budget left room for");
});

/**
 * Scripted scan Activities answering `pages` pages of one chain each, a scan's or a snapshot's, with a Run whose
 * history is `start` bytes before the scan and grows by a whole page each page, under `budget`; `mayRoll` says whether
 * rolling over gives the scan more room. `wants` lists what each snapshot page was asked for.
 */
function scriptedScan(pages: number, budget: number, start: number, mayRoll: boolean) {
  const read = { pages: 0, wants: [] as number[], closed: [] as number[] };
  let used = start;
  const chain = (index: number) => ({ workflowId: chainId(index), instanceId: identity(index), receivers: scan.packReceivers([receiver(index)]),
    refusesVariables: false });
  const answer = (index: number) => ({ kind: "signalScan", chains: [chain(index)], starts: [] }) as const;
  const readers: import("../src/population-history.ts").ScanReaders = {
    page: async (_action, from) => {
      const index = from?.shard ?? 0;
      read.pages += 1;
      used += scan.scanPageBytes;
      return { answer: answer(index), next: index + 1 < pages ? { shard: index + 1, after: null, deployment: 0 } : null };
    },
    snapshot: async (_action, from, want) => {
      const index = from?.kind === "chains" ? from.shard : 0;
      read.pages += 1;
      read.wants.push(want);
      used += scan.scanPageBytes;
      return { answer: answer(index), next: index + 1 < pages && want > 1 ? { kind: "chains", instanceId: identity(index), shard: index + 1, workflowId: chainId(index) } : null };
    },
    closing: async ({ signals }) => {
      read.closed.push(signals.length);
      return { passed: 0, first: answer(0), lost: null };
    },
  };
  const run = { room: (bytes: number) => used + bytes <= budget, mayRoll: () => mayRoll, ahead: () => [snapshotAction(0)] };
  return { read, readers, run };
}

const broadcastAction = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: [], address: signal, variables: [], emitter: null } as const;
const snapshotAction = (reach: number) => ({ kind: "scanSnapshot", lookup: { kind: "signal", address: signal }, deployments: [], address: signal,
  variables: [], emitter: null, reach } as const);
const messageAction = { kind: "scanMessage", lookup: { kind: "signal", address: signal }, publication: {} } as const;

// CIB-LIM-0158, owner decision 2026-12-10: roll over first, refuse or stop last. A scan rolls over before it starts
// once its Run acted and has less room than a capped scan's widest answer, and again once its next page would pass the
// budget; only where rolling over gives no more room does the budget answer it.
test("a broadcast's scan rolls over before it starts when its Run acted and has less room than a capped scan's widest answer", async () => {
  const { headroom, budget } = { headroom: history.historyBudget.scanHeadroomBytes, budget: history.historyBudget.bytes };
  const rolled = scriptedScan(2, budget, budget - headroom + 1, true);
  assert.equal(await history.budgetedScan(population, broadcastAction, rolled.run, rolled.readers), null);
  assert.equal(rolled.read.pages, 0, "it reads no page in the Run it leaves");
  const fresh = scriptedScan(2, budget, budget - headroom + 1, false);
  const answered = await history.budgetedScan(population, broadcastAction, fresh.run, fresh.readers);
  assert.equal(answered?.kind === "signalScan" && answered.chains.length, 2, "a Run that cannot roll over scans with the room it has");
});

test("a publication's scan past the budget rolls over where it can, and is answered by the budget, uncommitted, where it cannot", async () => {
  const budget = 3 * scan.scanPageBytes;
  const rolling = scriptedScan(4, budget, 0, true);
  assert.equal(await history.budgetedScan(population, messageAction, rolling.run, rolling.readers), null);
  const last = scriptedScan(4, budget, 0, false);
  assert.deepEqual(await history.budgetedScan(population, messageAction, last.run, last.readers), { kind: "historyBudget" });
  assert.ok(last.read.pages < 4 && last.read.closed.length === 0, "it stops before the page that would pass the budget, and closes no cascade");
  const whole = scriptedScan(2, budget, 0, false);
  assert.equal((await history.budgetedScan(population, messageAction, whole.run, whole.readers))?.kind, "signalScan",
    "within the budget the scan answers whole");
});

test("a cascade's snapshot asks for one receiver past its reach, and past the budget closes the cascade with one read", async () => {
  const reached = scriptedScan(3, history.historyBudget.bytes, 0, false);
  const answered = await history.budgetedScan(population, snapshotAction(2), reached.run, reached.readers);
  assert.equal(answered?.kind === "signalScan" && answered.chains.length, 3);
  assert.deepEqual(reached.read.wants, [3, 2, 1], "each page asks for the receivers the pages before it left of the reach and one more");
  const budget = 3 * scan.scanPageBytes;
  const stopped = scriptedScan(400, budget, 0, false);
  const answer = await history.budgetedScan(population, snapshotAction(399), stopped.run, stopped.readers);
  assert.equal(answer?.kind, "closed");
  assert.deepEqual(answer?.kind === "closed" ? answer.first?.chains.map((chain) => chain.instanceId) : null, [identity(0)]);
  assert.deepEqual([stopped.read.closed, stopped.read.pages < 4], [[1], true], "no page past the budget, and one read of the Signals ahead");
});

// Progress: the ingress asks a scan's Run to roll over only once it acted (`mayRoll`), so a fresh Run, which cannot,
// always gets an answer and acts before it may roll over again; no Run rolls over before every item.
test("a scan in a Run that cannot roll over is always answered, whatever room its history leaves", async () => {
  const budget = 3 * scan.scanPageBytes;
  for (const start of [0, scan.scanPageBytes, budget - 1, budget, 2 * budget, history.historyBudget.bytes]) {
    for (const action of [broadcastAction, messageAction, snapshotAction(0), snapshotAction(5)]) {
      const fresh = scriptedScan(4, budget, start, false);
      assert.notEqual(await history.budgetedScan(population, action, fresh.run, fresh.readers), null, `${action.kind} from ${String(start)} B`);
    }
  }
});

test("the history budget admits exactly what fits its bytes and its events", () => {
  const { bytes, events } = history.historyBudget;
  assert.ok(history.historyRoom(bytes, { bytes: bytes - 10, events: 0 }, 10, 0));
  assert.equal(history.historyRoom(bytes, { bytes: bytes - 10, events: 0 }, 11, 0), false);
  assert.ok(history.historyRoom(bytes, { bytes: 0, events: events - 6 }, 0, 6));
  assert.equal(history.historyRoom(bytes, { bytes: 0, events: events - 5 }, 0, 6), false);
  assert.equal(history.historyBound(1_000), 1_000);
  assert.equal(history.historyBound(bytes + 1), bytes, "the test-only override only lowers the budget");
  assert.equal(history.loweredHistory(bytes), null);
});

// The snapshot Activity reads the shards' identity-ordered lookups merged, so a cascade's snapshot records the
// receivers of its reach, in the kernel's order, however many chains its Signal matches.
test("a snapshot page answers the chains of least identity up to the receivers it wants, and starts only past every chain", async () => {
  const chains = populationCapacity.registrations;
  const run = createPopulationActivities().scanSnapshot;
  const action = { kind: "scanSnapshot", lookup: { kind: "signal", address: signal }, deployments: [3, 2, 1], address: signal,
    variables: [], emitter: null, reach: 0 } as const;
  // Each page asks for the receivers the pages before it left, as the ingress does (`budgetedScan`).
  const read = (client: Client, want: number) => {
    let held = 0;
    return async (from: import("../src/population-snapshot.ts").SnapshotCursor | null) => {
      const page = await new MockActivityEnvironment(undefined, { client }).run(run, { population, action, from, want: want - held }) as
        import("../src/population-snapshot.ts").SnapshotPage;
      held += scan.scanReceivers(scan.unpackScanAnswer(page.answer));
      return page;
    };
  };
  const client = populationClient(chains, 3, new Set([2, 3]));
  const identities = Array.from({ length: chains }, (_, index) => identity(index)).sort(compareStrings);
  const first = await scan.scanPages(read(client, 1), null, () => true);
  assert.deepEqual(first?.answer.kind === "signalScan" ? first.answer.chains.map((chain) => chain.instanceId) : null, [identities[0]]);
  const want = populationCapacity.receivers + 1;
  const reach = await scan.scanPages(read(client, want), null, () => true);
  assert.ok(reach !== null && reach.answer.kind === "signalScan");
  if (reach === null || reach.answer.kind !== "signalScan") return;
  const answered = reach.answer.chains.map((chain) => chain.instanceId);
  const differs = answered.findIndex((id, index) => id !== identities[index]);
  assert.deepEqual([answered.length, differs, answered[differs]?.slice(0, 8), identities[differs]?.slice(0, 8)], [want, -1, undefined, undefined],
    "the chains of least identity, in the kernel's order");
  const entry = canonicalBytes({ workflowId: chainId(0), instanceId: identity(0), receivers: scan.packReceivers([receiver(0)]), refusesVariables: false }) + 1;
  assert.ok(reach.recordedBytes <= want * entry + 3 * scan.scanPageEnvelopeBytes + 3 * canonicalBytes(identity(0)), `${String(reach.recordedBytes)} B`);
  const startsOnly = await scan.scanPages(read(populationClient(0, 3, new Set([2, 3])), 1), null, () => true);
  assert.deepEqual(startsOnly?.answer.kind === "signalScan" ? startsOnly.answer.starts.map((start) => start.deploymentId) : null, [2],
    "without a chain, the deployment of least ordinal whose starts the Signal reaches");
});

// A chain's receivers each name its instance identity and their element; in the cheapest wait measured about 414 open
// waits fit the 256 KiB state row (633 bytes each, 2026-12-09, a measurement, not a bound), an identity of 1,024 control characters
// takes 6 bytes each in canonical JSON, and each element identifier 255 bytes. Listed whole that is about 2.7 MB, past
// Temporal's 2 MB payload limit; packed, the identity travels once.
test("a chain's widest Signal answer travels within one page, its identity once, and unpacks to its receivers", () => {
  const waits = 414;
  const wideIdentity = "\u0001".repeat(defaultBounds.instanceIdentityBytes);
  const receivers = Array.from({ length: waits }, (_, index) =>
    ({ processInstanceId: wideIdentity, elementId: `E${String(index).padStart(254, "0")}`, activation: index + 1 }));
  assert.ok(canonicalBytes(receivers) > payloadLimit, `whole, ${String(canonicalBytes(receivers))} B`);
  const packed = scan.packReceivers(receivers);
  assert.ok(canonicalBytes(packed) <= 140 * 1_024, `packed, ${String(canonicalBytes(packed))} B`);
  const answer = { kind: "signalScan", chains: [{ workflowId: "W", instanceId: wideIdentity, receivers: packed, refusesVariables: false }], starts: [] } as const;
  const restored = scan.unpackScanAnswer(answer);
  assert.equal(restored.kind === "signalScan" && JSON.stringify(restored.chains[0]?.receivers), JSON.stringify(receivers));
});

// A Message receiver adds its channel's Message, Interface and Operation identifiers, each within the element identifier
// bound (CIB-LIM-0142); every one distinct, which the program row would not allow, the chain's widest answer still
// packs within one page. A Message chain's entry names no identity beside its receivers, so one receiver's entry stays
// narrower than a Signal chain's, and the capped scan's widest answer (`historyBudget.scanHeadroomBytes`) is unchanged.
test("a chain's widest Message answer, every channel identifier at its bound, travels within one page", () => {
  const wideIdentity = "\u0001".repeat(defaultBounds.instanceIdentityBytes);
  const bounded = (prefix: string, index: number) => `${prefix}${String(index).padStart(254, "0")}`;
  const ref = (index: number) => ({ processInstanceId: wideIdentity, element: bounded("E", index), activation: Number.MAX_SAFE_INTEGER });
  const channel = (index: number) => ({ messageId: bounded("M", index), interfaceRef: bounded("I", index), operationRef: bounded("O", index) });
  const receivers = Array.from({ length: 414 }, (_, index) => [ref(index), channel(index)]);
  const packed = scan.packReceivers(receivers);
  assert.ok(canonicalBytes(packed) <= scan.scanPageBytes, `packed, ${String(canonicalBytes(packed))} B`);
  const entry = (chain: unknown) => canonicalBytes(chain) + 1;
  const signalEntry = entry({ workflowId: chainId(0), instanceId: wideIdentity, receivers: scan.packReceivers([ref(0)]), refusesVariables: false });
  const messageEntry = entry({ workflowId: chainId(0), scan: { kind: "receivers", receivers: scan.packReceivers([[ref(0), channel(0)]]) } });
  assert.ok(messageEntry < signalEntry, `a Message receiver's entry ${String(messageEntry)} B, a Signal receiver's ${String(signalEntry)} B`);
  // Each page's cursor is recorded twice, in its answer's envelope and in the next page's request, its Workflow ID a digest.
  const cursor = 256 + canonicalBytes({ kind: "chains", instanceId: wideIdentity, shard: registry.registryCapacity.shards, workflowId: chainId(0) });
  const pages = history.scanHeadroomEvents() / history.historyBudget.pageEvents;
  assert.ok(populationCapacity.receivers * signalEntry + scan.scanPageBytes + 2 * pages * cursor <= history.historyBudget.scanHeadroomBytes,
    "a capped scan's widest answer, the page passing the cap and their cursors stay within the headroom");
});

test("a page counts each entry with the comma before it, so entries filling the bound exactly leave the last for the next page", () => {
  // Two strings of half the bound each: their canonical bytes sum to it exactly, the page's list one comma more.
  const half = "x".repeat(scan.scanPageBytes / 2 - 2);
  assert.equal(canonicalBytes(half) * 2, scan.scanPageBytes);
  const fill = new scan.PageFill();
  assert.ok(fill.take(half));
  assert.equal(fill.take(half), false);
});
