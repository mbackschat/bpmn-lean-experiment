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
import { inputIdPrefix } from "./input-ledger.js";
import type { ChainRegistration, EmitReference, PopulationCommandRequest } from "./population-contract.js";
import type { AddressKey, KeyedLookup, KeyedRegistration, RegistryLookup, WaitAddress } from "./population-registry.js";
import type { JsonValue, Route } from "./port.js";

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

/** The Workflow ID of the driver of a deployment's Timer start (`timer-driving.ts`): one Timer start has one driver. */
export function timerDriverWorkflowId(population: string, deploymentId: number, startEvent: string): string {
  return `bpmn-timer-driver-sha256:${sha256(canonicalJson(["timerDriver", population, deploymentId, startEvent]))}`;
}

/**
 * The Update ID of a caller's input to an instance, `stimulus` sent by `route`: the digest of its content, its command
 * identifier included. A sender that uses it says that equal content is one input, however often it is sent, and gets the
 * first answer again (`input-ledger.ts`); an input meant to happen twice needs a command identifier of its own. The release
 * of a held step, which is no input, is named the same way.
 */
export function inputUpdateId(route: `${Route}` | "releaseHold", stimulus: JsonValue): string {
  return `${inputIdPrefix}${sha256(canonicalJson([route, stimulus]))}`;
}

/**
 * The Workflow ID of the record of the command `commandId` of `population` (`population-record.ts`): the identifier alone
 * names it, so every content sent under it finds the one record.
 */
export function commandRecordWorkflowId(population: string, commandId: string): string {
  return `bpmn-command-sha256:${sha256(canonicalJson(["populationCommand", population, commandId]))}`;
}

/**
 * The Workflow ID of the record that the Signals the chain `workflowId` committed at `revision` are settled. The chain's
 * first Run tells one life of an instance identity from the next, whose revisions start anew.
 */
export function settledRecordWorkflowId(workflowId: string, firstRunId: string, revision: number): string {
  return `bpmn-settled-sha256:${sha256(canonicalJson(["settledHandOff", workflowId, firstRunId, revision]))}`;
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
 * The Update ID of a population start, the same at every attempt: a Run holds one instance and so one start's answer, which a
 * repeat is given again, and whoever reads a closed chain finds it by this name (`closed-chain.ts`).
 */
export const startUpdateId = "population-start";

/** The Update ID by which the ingress tells a chain that the Signals of its commit at `revision` are dealt with. */
export function settledUpdateId(revision: number): string {
  return `settled:${String(revision)}`;
}

/** The Update ID by which the ingress tells a chain that its registration at `revision` was refused, which halts it unless a later one was handed over or stands. */
export function refusedUpdateId(revision: number): string {
  return `refused:${String(revision)}`;
}

/**
 * An emit offer's Update ID. Temporal answers a repeated Update ID with its first result within a Run, so an offer made
 * after Run `handedBack` handed the emit back carries that Run in its ID: were that Run still continuing as new, it would
 * otherwise answer its own stale deferral instead of rejecting the offer to the next Run.
 */
export function emitUpdateId(reference: EmitReference, handedBack: string | null): string {
  return `emit:${sha256(canonicalJson([reference.workflowId, reference.revision, handedBack]))}`;
}

/**
 * A chain registration's Update ID, the same at the ingress and at its shard. Temporal answers a repeated Update ID
 * with its first execution within a Run, so an Activity's retry waits on its first attempt's Update instead of
 * applying the registration a second time, which could land after the chain's next registration: after a removal it
 * put the chain back. A Run that ended finished every Update it took, so a retry in the next Run applies the same
 * registration again, unchanged.
 */
export function registrationUpdateId(registration: KeyedRegistration): string {
  return `register:${sha256(canonicalJson([registration.workflowId, registration.revision, registration.addresses]))}`;
}

/** The Update ID under which a chain asks for the verdict on the registration `id` it handed over. */
export function verdictUpdateId(id: string): string {
  return `verdict:${id}`;
}

/**
 * The key a shard holds and matches for a part of an address: the first 128 bits of the SHA-256 of its canonical JSON.
 * Two parts sharing a key only make a lookup name a chain that then reaches nothing, which a scan leaves out, so a
 * shorter key costs no meaning; it halves what a registration holds.
 */
const partKey = (part: JsonValue): string => sha256(canonicalJson(part)).slice(0, 32);

/** A wait's address as the population holds it (`AddressKey`). */
export function addressKey(address: WaitAddress): AddressKey {
  return {
    ...address.message === undefined ? {} : { message: {
      channel: partKey(address.message.channel), ...address.message.name === undefined ? {} : { name: partKey(address.message.name) },
    } },
    ...address.signal === undefined ? {} : { signal: partKey(address.signal) },
  };
}

/**
 * A chain's registration as the ingress and its shard take it: each distinct address's key, in first-seen order. The
 * Activity that forwards the chain's registration makes it, since Workflow code has no `node:crypto`.
 */
export function keyedRegistration(registration: ChainRegistration): KeyedRegistration {
  const keys = new Map<string, AddressKey>();
  for (const address of registration.addresses) {
    const key = addressKey(address);
    keys.set(canonicalJson(key), key);
  }
  return { workflowId: registration.workflowId, processInstanceId: registration.processInstanceId, deploymentId: registration.deploymentId,
    revision: registration.revision, addresses: [...keys.values()] };
}

/** `lookup` as a shard matches it (`KeyedLookup`). */
export function keyedLookup(lookup: RegistryLookup): KeyedLookup {
  switch (lookup.kind) {
    case "signal":
      return { kind: "signal", address: partKey(lookup.address) };
    case "message":
      return { kind: "message", name: lookup.name === null ? null : partKey(lookup.name),
        channel: lookup.channel === null ? null : partKey(lookup.channel), deployments: lookup.deployments };
  }
}

export function keyShardWorkflowId(population: string, shard: number): string {
  return `bpmn-keys-sha256:${sha256(canonicalJson(["populationKeys", population, shard]))}`;
}

export function registryShardWorkflowId(population: string, shard: number): string {
  return `bpmn-registry-sha256:${sha256(canonicalJson(["populationRegistry", population, shard]))}`;
}
