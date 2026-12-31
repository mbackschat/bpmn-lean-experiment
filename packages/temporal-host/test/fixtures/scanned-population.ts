/** A population whose registry shards, chains and deployments answer a scan's Queries in process. */
import assert from "node:assert/strict";

import { WorkflowNotFoundError, type Client } from "@temporalio/client";

import { defaultBounds } from "@bpmn-lean/kernel";

import { queryClient } from "./query-service.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const registry = await load("population-registry") as typeof import("../../src/population-registry.ts");
const address = await load("population-address") as typeof import("../../src/population-address.ts");
const scan = await load("population-scan") as typeof import("../../src/population-scan.ts");
const { isLost, noShards } = await load("population-shards") as typeof import("../../src/population-shards.ts");
const { populationCapacity } = await load("population") as typeof import("../../src/population.ts");
const { registrationCapacityCode } = await load("population-registration") as typeof import("../../src/population-registration.ts");

export const population = "P";
export const signal = { name: "S" };
/** The bits of registry shards that are all open. */
export const openShards = noShards.registry.replace(/./gu, "_");

/** What a read of shards that are all there and of instances that all answer brought. */
export function answered<T extends object>(answer: import("../../src/population-shards.ts").AtShard<T> | import("../../src/population-contract.ts").ReceiverUnanswered): T {
  return isLost(answer) || "unanswered" in answer ? assert.fail(JSON.stringify(answer)) : answer as T;
}

/** A chain's Workflow ID, its instance identity at the kernel's bound, and its one Signal receiver naming that identity. */
export const chainId = (index: number) => address.processInstanceWorkflowId(population, `chain-${String(index)}`);
export const identity = (index: number) => `${String(index)}-`.padEnd(defaultBounds.instanceIdentityBytes, "i");
export const receiver = (index: number) => ({ processInstanceId: identity(index), elementId: "e".repeat(255), activation: 1 });

/**
 * A client over registry shards holding every chain `registered` names, each chain answering one Signal receiver, and `deployments`
 * deployment Workflows that start nothing on the Signal, but those `starting` names, which start one instance each.
 * The chains `silent` names reach no receiver, Temporal holds the deployments `lost` names no more, and `asked` lists the
 * chains and deployments a scan's question reached.
 */
export function populationClient(chains: number, deployments: number, starting: ReadonlySet<number> = new Set(),
  { registered: holds = () => true, silent = () => false, lost = () => false, asked = [] }: { readonly registered?: (index: number) => boolean; readonly silent?: (index: number) => boolean;
    readonly lost?: (deploymentId: number) => boolean; readonly asked?: string[] } = {}): Client {
  const shards = Array.from({ length: registry.registryCapacity.shards }, () => registry.emptyShard);
  for (let index = 0; index < chains; index += 1) {
    if (!holds(index)) continue;
    const workflowId = chainId(index);
    const shard = registry.registryShardOf(workflowId, registry.registryCapacity.shards);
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
      return registry.shardLookup(shard, args[0] as import("../../src/population-registry.ts").KeyedLookup, args[1] as string | null);
    }
    if (shard !== undefined && name === "registryIdentityLookup") {
      return registry.shardIdentityLookup(shard, args[0] as import("../../src/population-registry.ts").KeyedLookup,
        args[1] as import("../../src/population-registry.ts").IdentityAfter | null, args[2] as number);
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
    if (byDeployment.has(workflowId) && (name === "messageStartCandidates" || name === "conditionalStarts")) return [{ deploymentId }];
    if (byDeployment.has(workflowId) && name === "summary") return { deploymentId };
    throw new Error(`unexpected Query ${name} of ${workflowId}`);
  });
}

/** The part of a scan's Run that holds its pages' room, for a Run that takes nothing beside the scan. */
export const nothingBeside: Pick<import("../../src/population-history.ts").ScanRun, "holding" | "silent"> =
  { holding: (_bytes, _events, read) => read(), silent: () => ({ silent: [] }) };
