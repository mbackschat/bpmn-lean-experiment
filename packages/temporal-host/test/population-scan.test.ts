/**
 * A population scan crosses from the scan Activity to the ingress in pages: an unpaged answer listing every chain a
 * lookup finds passes Temporal's 2 MB payload limit for one Activity result at a few thousand chains with long
 * identities, and the Activity then fails on every attempt.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import { defaultBounds } from "@bpmn-lean/kernel";

const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const registry = await import(new URL("../dist/population-registry.js", import.meta.url).href) as
  typeof import("../src/population-registry.ts");
const address = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const scan = await import(new URL("../dist/population-scan.js", import.meta.url).href) as typeof import("../src/population-scan.ts");
const { canonicalBytes } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const history = await import(new URL("../dist/population-history.js", import.meta.url).href) as
  typeof import("../src/population-history.ts");
const { compareStrings } = await import("@bpmn-lean/kernel");
const { populationCapacity, registrationCapacityCode } = await import(new URL("../dist/population.js", import.meta.url).href) as
  typeof import("../src/population.ts");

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
 */
function populationClient(chains: number, deployments: number, starting: ReadonlySet<number> = new Set()): Client {
  const shards = Array.from({ length: registry.registryCapacity.shards }, () => registry.emptyShard);
  for (let index = 0; index < chains; index += 1) {
    const workflowId = chainId(index);
    const shard = address.registryShardOf(workflowId, registry.registryCapacity.shards);
    const [state, registered] = registry.shardRegister({ population, shard }, shards[shard]!, address.keyedRegistration({
      workflowId, processInstanceId: identity(index), deploymentId: 1, revision: 1,
      addresses: [{ signal }],
    }), true, registrationCapacityCode, populationCapacity.addressKeys);
    assert.equal(registered.refused, null);
    shards[shard] = state;
  }
  const byShard = new Map(shards.map((state, shard) => [address.registryShardWorkflowId(population, shard), state] as const));
  const byDeployment = new Map(Array.from({ length: deployments }, (_, index) => [address.deploymentWorkflowId(population, index + 1), index + 1] as const));
  const chainIndex = new Map(Array.from({ length: chains }, (_, index) => [chainId(index), index] as const));
  const workflow = {
    getHandle: (workflowId: string) => ({
      query: async (query: { readonly name: string }, ...args: unknown[]): Promise<unknown> => {
        const shard = byShard.get(workflowId);
        if (shard !== undefined && query.name === "registryLookup") {
          return registry.shardLookup(shard, args[0] as import("../src/population-registry.ts").KeyedLookup, args[1] as number);
        }
        const index = chainIndex.get(workflowId);
        if (index !== undefined && query.name === "signalReceivers") {
          return { instanceId: identity(index), receivers: scan.packReceivers([receiver(index)]), refusesVariables: false };
        }
        const deploymentId = byDeployment.get(workflowId) ?? 0;
        if (byDeployment.has(workflowId) && query.name === "startReceivers") {
          return { receivers: starting.has(deploymentId) ? [{ deploymentId, startEvent: "S" }] : [], refusesVariables: false };
        }
        if (byDeployment.has(workflowId) && query.name === "summary") return { deploymentId };
        throw new Error(`unexpected Query ${query.name} of ${workflowId}`);
      },
    }),
  };
  return { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow } as unknown as Client;
}

test("a Signal scan of every registered chain at the widest identities answers pages within the page bound, which join to every chain once", async () => {
  const chains = populationCapacity.registrations;
  const deployments = populationCapacity.deployments;
  const client = populationClient(chains, deployments);
  const action = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: Array.from({ length: deployments }, (_, index) => index + 1),
    address: signal, variables: [], emitter: null, capped: false } as const;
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

// Finding 8 of the cold audit: every page a scan reads is an Activity result in the ingress's Event History, which
// Temporal ends at 50 MiB (`limit.historySize.error`), and a scan read every chain before its answer was refused past
// the cap. A capped scan stops once its receivers pass the cap, so it records at most the cap's receivers and one page.
test("a capped Signal scan stops once its receivers pass the cap, recording at most that many receivers and one page", async () => {
  const chains = populationCapacity.registrations;
  const client = populationClient(chains, 0);
  const action = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: [], address: signal,
    variables: [], emitter: null, capped: true } as const;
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
    variables: [], emitter: null, capped: false } as const;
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
 * Scripted scan Activities answering `pages` pages of one chain each, and one least page of `least`, with a Run whose
 * history is `start` bytes before the scan and grows by a whole page each page, under `budget`; `mayRoll` says whether
 * rolling over gives the scan more room.
 */
function scriptedScan(pages: number, budget: number, start: number, mayRoll: boolean) {
  const read = { pages: 0, least: 0 };
  let used = start;
  const chain = (index: number) => ({ workflowId: chainId(index), instanceId: identity(index), receivers: scan.packReceivers([receiver(index)]),
    refusesVariables: false });
  const page = (index: number, next: boolean): import("../src/population-scan.ts").ScanPage =>
    ({ answer: { kind: "signalScan", chains: [chain(index)], starts: [] }, next: next ? { shard: index + 1, sequence: 0, deployment: 0 } : null });
  const readers: import("../src/population-history.ts").ScanReaders = {
    page: async (from) => {
      const index = from?.shard ?? 0;
      read.pages += 1;
      used += scan.scanPageBytes;
      return page(index, index + 1 < pages);
    },
    least: async () => {
      read.least += 1;
      return page(7, false);
    },
  };
  const run = { room: (bytes: number) => used + bytes <= budget, mayRoll: () => mayRoll };
  return { read, readers, run };
}

const scanAction = (capped: boolean) => ({ kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: [], address: signal,
  variables: [], emitter: null, capped } as const);
const messageAction = { kind: "scanMessage", lookup: { kind: "signal", address: signal }, publication: {} } as const;

// CIB-LIM-0158, owner decision 2026-12-10: roll over first, refuse or stop last. A scan rolls over before it starts
// once its Run acted and has less room than a capped scan's widest answer, and again once its next page would pass the
// budget; only where rolling over gives no more room does the budget answer it.
test("a broadcast's scan rolls over before it starts when its Run acted and has less room than a capped scan's widest answer", async () => {
  const { headroom, budget } = { headroom: history.historyBudget.scanHeadroomBytes, budget: history.historyBudget.bytes };
  const rolled = scriptedScan(2, budget, budget - headroom + 1, true);
  assert.equal(await history.budgetedScan(population, scanAction(true), rolled.run, rolled.readers), null);
  assert.deepEqual(rolled.read, { pages: 0, least: 0 }, "it reads no page in the Run it leaves");
  const fresh = scriptedScan(2, budget, budget - headroom + 1, false);
  const answered = await history.budgetedScan(population, scanAction(true), fresh.run, fresh.readers);
  assert.equal(answered?.kind === "signalScan" && answered.chains.length, 2, "a Run that cannot roll over scans with the room it has");
});

test("a publication's scan past the budget rolls over where it can, and is answered by the budget, uncommitted, where it cannot", async () => {
  const budget = 3 * scan.scanPageBytes;
  const rolling = scriptedScan(4, budget, 0, true);
  assert.equal(await history.budgetedScan(population, messageAction, rolling.run, rolling.readers), null);
  const last = scriptedScan(4, budget, 0, false);
  assert.deepEqual(await history.budgetedScan(population, messageAction, last.run, last.readers), { kind: "historyBudget", least: null });
  assert.ok(last.read.pages < 4 && last.read.least === 0, "it stops before the page that would pass the budget, and reads no least answer");
  const whole = scriptedScan(2, budget, 0, false);
  assert.equal((await history.budgetedScan(population, messageAction, whole.run, whole.readers))?.kind, "signalScan",
    "within the budget the scan answers whole");
});

test("a cascade snapshot past the budget, where no rollover gives it more room, answers its least chain for the stop", async () => {
  const budget = 3 * scan.scanPageBytes;
  const stopped = scriptedScan(4, budget, 0, false);
  const answer = await history.budgetedScan(population, scanAction(false), stopped.run, stopped.readers);
  assert.equal(answer?.kind, "historyBudget");
  assert.deepEqual(answer?.kind === "historyBudget" ? answer.least?.chains.map((chain) => chain.instanceId) : null, [identity(7)]);
  assert.equal(stopped.read.least, 1);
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

// The cascade a snapshot past the budget stops reaches the snapshot's first receiver in the kernel's order, least
// instance identity first (`linearizeReceivers`); the least scan finds it while recording one chain a page.
test("a least scan answers the chain of least instance identity, one chain a page, and the least deployment only without one", async () => {
  const chains = populationCapacity.registrations;
  const action = { kind: "scanSignal", lookup: { kind: "signal", address: signal }, deployments: [3, 2, 1], address: signal,
    variables: [], emitter: null, capped: false } as const;
  const least = createPopulationActivities().scanLeastSignal;
  const read = (client: Client) => (from: import("../src/population-scan.ts").ScanCursor | null): Promise<import("../src/population-scan.ts").ScanPage> =>
    new MockActivityEnvironment(undefined, { client }).run(least, { population, action, from });
  const pages: import("../src/population-scan.ts").ScanPage[] = [];
  const scanned = await scan.scanPages(async (from) => {
    const page = await read(populationClient(chains, 3, new Set([2, 3])))(from);
    pages.push(page);
    return page;
  }, null, () => true);
  assert.ok(scanned !== null && scanned.answer.kind === "signalScan");
  if (scanned === null || scanned.answer.kind !== "signalScan") return;
  assert.ok(pages.length <= 5 && pages.every((page) => page.answer.kind === "signalScan" && page.answer.chains.length <= 1), `${String(pages.length)} pages`);
  const identities = Array.from({ length: chains }, (_, index) => identity(index)).sort(compareStrings);
  const found = scanned.answer.chains.map((chain) => chain.instanceId ?? "").sort(compareStrings);
  assert.equal(found[0], identities[0], "the least identity of every chain is among the pages' chains");
  assert.ok(scanned.recordedBytes <= pages.length * (canonicalBytes(pages[0]) + scan.scanPageEnvelopeBytes), `${String(scanned.recordedBytes)} B`);
  const startsOnly = await scan.scanPages(read(populationClient(0, 3, new Set([2, 3]))), null, () => true);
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

test("a page counts each entry with the comma before it, so entries filling the bound exactly leave the last for the next page", () => {
  // Two strings of half the bound each: their canonical bytes sum to it exactly, the page's list one comma more.
  const half = "x".repeat(scan.scanPageBytes / 2 - 2);
  assert.equal(canonicalBytes(half) * 2, scan.scanPageBytes);
  const fill = new scan.PageFill();
  assert.ok(fill.take(half));
  assert.equal(fill.take(half), false);
});
