/**
 * The Temporal addresses of a population ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * the ingress, each deployment and each instance a population start makes are named by digests, so no population name,
 * deployment or instance identity shapes a host address, and every Update ID the population derives is a digest of its
 * identity too. Temporal refuses an identifier longer than `limit.maxIDLength` (default 1,000) as INVALID_ARGUMENT, and a
 * caller's identifier may reach the stimulus bound, so no derived address embeds one. It hashes with Node's crypto, so
 * only clients and Activities import it, never Workflow code.
 */
import { createHash } from "node:crypto";

import { canonicalJson } from "./canonical-json.js";
import type { ChainRegistration, EmitReference, PopulationCommandRequest } from "./population-contract.js";
import type { JsonValue } from "./port.js";

const sha256 = (text: string): string => createHash("sha256").update(text).digest("hex");

export function populationIngressWorkflowId(population: string): string {
  return `bpmn-population-sha256:${sha256(canonicalJson(["populationIngress", population]))}`;
}

export function deploymentWorkflowId(population: string, deploymentId: number): string {
  return `bpmn-deployment-sha256:${sha256(canonicalJson(["populationDeployment", population, deploymentId]))}`;
}

/**
 * The Workflow ID of the chain hosting the semantic process instance `instanceId` of `population`, whoever starts it: an
 * engine client under the caller's identifier, or the population ingress under a kernel-derived one. Instance
 * identities are unique only within a population (two populations' kernels derive `timer:…` or `start:…` alike), so
 * the address carries the population; within it a population start and a direct start of one identity are one chain.
 */
export function processInstanceWorkflowId(population: string, instanceId: string): string {
  return `bpmn-process-sha256:${sha256(canonicalJson(["semanticProcessInstance", population, instanceId]))}`;
}

/**
 * The Workflow ID base of the Schedule action that fires one Timer-start occurrence: bound to the occurrence, so every
 * Schedule of it names the same firing Workflow. Temporal appends the action's time to it.
 */
export function timerFiringWorkflowId(population: string, deploymentId: number, startEvent: string, dueMs: number): string {
  return `bpmn-timer-firing-sha256:${sha256(canonicalJson(["timerStartFiring", population, deploymentId, startEvent, dueMs]))}`;
}

/** The digest of a population command's content, which a repeat must equal (population contract §7). */
export function populationCommandDigest(kind: string, command: JsonValue): string {
  return sha256(canonicalJson([kind, command]));
}

/**
 * A command's Update ID. Temporal answers a repeated Update ID with the first result whatever the new arguments are, so
 * the ID carries the content digest: a repeat with other content is a separate Update, answered by the ledger.
 */
export function populationCommandUpdateId(request: PopulationCommandRequest): string {
  return `population-sha256:${sha256(canonicalJson([request.commandId, request.digest]))}`;
}

/**
 * A receiver delivery's Update ID, of its `deliveryId`: the chain's delivery ledger keys the delivery by that identifier
 * itself, so a delivery retried after the chain rolled over applies once.
 */
export function deliveryUpdateId(deliveryId: string): string {
  return `delivery-sha256:${sha256(deliveryId)}`;
}

/**
 * An emit offer's Update ID. Temporal answers a repeated Update ID with its first result within a Run, so an offer made
 * after Run `handedBack` handed the emit back carries that Run in its ID: were that Run still continuing as new, it would
 * otherwise answer its own stale deferral instead of rejecting the offer to the next Run.
 */
export function emitUpdateId(reference: EmitReference, handedBack: string | null): string {
  return `emit:${sha256(canonicalJson([reference.workflowId, reference.commandId, handedBack]))}`;
}

/**
 * A chain registration's Update ID, the same at the ingress and at its shard. Temporal answers a repeated Update ID
 * with its first execution within a Run, so an Activity's retry waits on its first attempt's Update instead of
 * applying the registration a second time, which could land after the chain's next registration: after a removal it
 * put the chain back. A Run that ended finished every Update it took, so a retry in the next Run applies the same
 * registration again, unchanged.
 */
export function registrationUpdateId(registration: ChainRegistration): string {
  return `register:${sha256(canonicalJson([registration.workflowId, registration.revision, registration.addresses]))}`;
}

/**
 * The registry shard a chain's registration or a deployment request's record lives in, spread by the digest of its
 * key, the chain's Workflow ID or the request identifier, so no address gathers its chains in one shard (HD2).
 */
export function registryShardOf(key: string, shards: number): number {
  return Number.parseInt(sha256(canonicalJson(["registryShard", key])).slice(0, 8), 16) % shards;
}

export function keyShardWorkflowId(population: string, shard: number): string {
  return `bpmn-keys-sha256:${sha256(canonicalJson(["populationKeys", population, shard]))}`;
}

export function registryShardWorkflowId(population: string, shard: number): string {
  return `bpmn-registry-sha256:${sha256(canonicalJson(["populationRegistry", population, shard]))}`;
}
