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
 * deployment Workflows that start nothing on the Signal.
 */
function populationClient(chains: number, deployments: number): Client {
  const shards = Array.from({ length: registry.registryCapacity.shards }, () => registry.emptyShard);
  for (let index = 0; index < chains; index += 1) {
    const workflowId = chainId(index);
    const shard = address.registryShardOf(workflowId, registry.registryCapacity.shards);
    const [state, registered] = registry.shardRegister({ population, shard }, shards[shard]!, address.keyedRegistration({
      workflowId, processInstanceId: identity(index), deploymentId: 1, revision: 1,
      addresses: [{ occurrence: { processInstanceId: identity(index), elementId: "Catch", activation: 1 }, signal }],
    }), true, registrationCapacityCode);
    assert.equal(registered.refused, null);
    shards[shard] = state;
  }
  const byShard = new Map(shards.map((state, shard) => [address.registryShardWorkflowId(population, shard), state] as const));
  const byDeployment = new Set(Array.from({ length: deployments }, (_, index) => address.deploymentWorkflowId(population, index + 1)));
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
          return { instanceId: identity(index), receivers: [receiver(index)], refusesVariables: false };
        }
        if (byDeployment.has(workflowId) && query.name === "startReceivers") return { receivers: [], refusesVariables: false };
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
  const joined = scan.joinScanAnswers(pages.map((page) => page.answer));
  assert.equal(joined.kind, "signalScan");
  if (joined.kind !== "signalScan") return;
  // Compared as one text each: the deep-equality budget refuses lists this long (ENGINEERING-POLICY.md).
  assert.equal(joined.chains.map((entry) => entry.workflowId).sort().join("\n"),
    Array.from({ length: chains }, (_, index) => chainId(index)).sort().join("\n"), "every chain once");
  assert.equal(joined.starts.map((start) => start.deploymentId).join(","), action.deployments.join(","), "every deployment once, in the order named");
});

test("a page counts each entry with the comma before it, so entries filling the bound exactly leave the last for the next page", () => {
  // Two strings of half the bound each: their canonical bytes sum to it exactly, the page's list one comma more.
  const half = "x".repeat(scan.scanPageBytes / 2 - 2);
  assert.equal(canonicalBytes(half) * 2, scan.scanPageBytes);
  const fill = new scan.PageFill();
  assert.ok(fill.take(half));
  assert.equal(fill.take(half), false);
});
