/**
 * A population's registry shards, pure (HD2, [population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * each holds the registrations of the chains its spread assigns it, slimmed to the addresses a lookup reads, and the
 * deployment request records whose identifier the spread assigns it. Chains spread by their Workflow ID's digest, not by
 * address: every chain waiting on one Message or Signal would otherwise land in one shard. So a lookup reads every
 * shard, a page of matching chains at a time, and the ingress counts registrations across them
 * (`populationCapacity.registrations`); a shard's own cap is physical, refused with its own code.
 */
import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity } from "./capacity.js";
import type { ChainRegistration, DeploymentAnswer } from "./population.js";
import type { JsonValue, WaitAddressView } from "./port.js";

/** Host restrictions of one registry shard, each refused with a stable code, never a meaning of the construct. */
export const registryCapacity = {
  shards: 16,
  /** Registrations one shard holds at most, whatever the population's count. */
  registrations: 1_024,
  /** Deployment request records one shard holds at most. */
  requests: 1_024,
  /** Matching chains one lookup page answers at most. */
  pageEntries: 256,
  /**
   * The bytes of a shard's argument its request records may take, so a registration never takes the room the ingress
   * found for a record (`shardRequestRoom`): about 600 records of ordinary identifiers.
   */
  requestBytes: 131_072,
} as const;

/** A registration or deployment request its shard has no room for, though the population's count would take it. */
export const registryShardFullCode = "host.population.registryShardFull";
const ingressContinuationCode = capacityCode(CapacityBound.Continuation);

/** A wait's address without its occurrence, which a lookup never reads. */
export type ShardAddress = Omit<WaitAddressView, "occurrence">;

/** A chain's registration as its shard holds it: its addresses, deduplicated, at its publication `revision`. */
export interface ShardRegistration {
  readonly workflowId: string;
  readonly deploymentId: number;
  readonly revision: number;
  readonly addresses: readonly ShardAddress[];
}

/** The answer a deployment request received, kept so a repeated request answers alike (population contract §2.3). */
export interface DeploymentRequestRecord {
  readonly deploymentRequestId: string;
  readonly digest: string;
  readonly answer: DeploymentAnswer;
}

/**
 * `registrationBytes` and `requestBytes` are what each list's entries add to the shard's carried argument, kept as entries
 * change so none is measured twice; together they keep the argument within the continuation bound (`shardRoom`).
 * `version` counts the changes to `registrations`, so the ingress tells a later count from an earlier one.
 */
export interface RegistryShardState {
  readonly registrations: readonly ShardRegistration[];
  readonly requests: readonly DeploymentRequestRecord[];
  readonly registrationBytes: number;
  readonly requestBytes: number;
  readonly version: number;
}

/** The Continue-As-New argument a shard carries beside its state. */
export interface RegistryShardFrame {
  readonly population: string;
  readonly shard: number;
}

export const emptyShard: RegistryShardState = { registrations: [], requests: [], registrationBytes: 0, requestBytes: 0, version: 0 };

/**
 * What the registrations of a shard of `frame` may add to its argument: the continuation bound less the empty
 * argument's bytes and the request records' share.
 */
export function shardRoom(frame: RegistryShardFrame): number {
  const most = Number.MAX_SAFE_INTEGER;
  return chainCapacity.continuationBytes - registryCapacity.requestBytes -
    canonicalBytes({ ...frame, carried: { ...emptyShard, registrationBytes: most, requestBytes: most, version: most } });
}

/**
 * The shard's registrations once one registration was applied or refused: their count at `version`, which the ingress
 * keeps as the shard's latest (`withRegistered`), so a retried Update or an answer out of order never miscounts.
 */
export interface ShardRegistered {
  readonly count: number;
  readonly version: number;
  readonly refused: string | null;
}

/** The bytes one entry adds to a list of `count` entries, its separating comma included. */
const entryBytes = (entry: unknown, count: number): number => canonicalBytes(entry) + (count > 0 ? 1 : 0);

/**
 * `state` with a chain's registration: a later or equal revision replaces the chain's, no addresses removes it. A new
 * chain is refused with `refusedNew` unless `admitsNew` (the population's count is the ingress's), then with
 * `registryShardFullCode` past the shard's own cap, and any registration the shard could not carry across
 * Continue-As-New with `host.capacity.continuation`.
 */
export function shardRegister(frame: RegistryShardFrame, state: RegistryShardState, registration: ChainRegistration,
  admitsNew: boolean, refusedNew: string): readonly [RegistryShardState, ShardRegistered] {
  const as = (next: RegistryShardState, refused: string | null = null): readonly [RegistryShardState, ShardRegistered] =>
    [next, { count: next.registrations.length, version: next.version, refused }];
  const at = state.registrations.findIndex((entry) => entry.workflowId === registration.workflowId);
  const held = at < 0 ? undefined : state.registrations[at];
  if (held !== undefined && held.revision > registration.revision) return as(state);
  const others = held === undefined ? state.registrations : [...state.registrations.slice(0, at), ...state.registrations.slice(at + 1)];
  const without = held === undefined ? state.registrationBytes : state.registrationBytes - entryBytes(held, others.length);
  if (registration.addresses.length === 0) {
    return held === undefined ? as(state)
      : as({ ...state, registrations: others, registrationBytes: without, version: state.version + 1 });
  }
  if (held === undefined && !admitsNew) return as(state, refusedNew);
  if (held === undefined && state.registrations.length >= registryCapacity.registrations) return as(state, registryShardFullCode);
  const entry = slimRegistration(registration);
  // The same registration again, as a retried Update brings it, changes nothing.
  if (held !== undefined && canonicalJson(held) === canonicalJson(entry)) return as(state);
  const bytes = without + entryBytes(entry, others.length);
  if (bytes > shardRoom(frame)) return as(state, ingressContinuationCode);
  return as({ ...state, registrations: [...others, entry], registrationBytes: bytes, version: state.version + 1 });
}

function slimRegistration(registration: ChainRegistration): ShardRegistration {
  const keyed = new Map<string, ShardAddress>();
  for (const { occurrence: _occurrence, ...address } of registration.addresses) keyed.set(canonicalJson(address), address);
  return { workflowId: registration.workflowId, deploymentId: registration.deploymentId, revision: registration.revision,
    addresses: [...keyed.values()] };
}

/**
 * What a lookup finds chains by: a Signal address, or a Message by its channel or, without one, its name, among the
 * chains of `deployments` (every deployment when `null`).
 */
export type RegistryLookup =
  | { readonly kind: "signal"; readonly address: JsonValue }
  | { readonly kind: "message"; readonly name: string | null; readonly channel: JsonValue; readonly deployments: readonly number[] | null };

/** One page of a lookup: the matching chains from entry `from` on, and the entry the next page starts at, if any. */
export interface LookupPage {
  readonly chains: readonly string[];
  readonly next: number | null;
}

function matcher(lookup: RegistryLookup): (entry: ShardRegistration) => boolean {
  switch (lookup.kind) {
    case "signal": {
      const key = canonicalJson(lookup.address);
      return (entry) => entry.addresses.some((held) => held.signal !== undefined && canonicalJson(held.signal) === key);
    }
    case "message": {
      const channel = lookup.channel === null ? null : canonicalJson(lookup.channel);
      return (entry) => (lookup.deployments === null || lookup.deployments.includes(entry.deploymentId)) &&
        entry.addresses.some((held) => held.message !== undefined &&
          (channel === null ? held.message.name === lookup.name : canonicalJson(held.message.channel) === channel));
    }
  }
}

/** The page of chains `lookup` finds from registration `from` on, at most `registryCapacity.pageEntries`. */
export function shardLookup(state: RegistryShardState, lookup: RegistryLookup, from: number): LookupPage {
  const matches = matcher(lookup);
  const chains: string[] = [];
  for (let index = from; index < state.registrations.length; index += 1) {
    const entry = state.registrations[index]!;
    if (!matches(entry)) continue;
    if (chains.length === registryCapacity.pageEntries) return { chains, next: index };
    chains.push(entry.workflowId);
  }
  return { chains, next: null };
}

/** Every chain `lookup` finds in one shard, page by page as a reader of its Workflow reads them. */
export function shardLookupAll(state: RegistryShardState, lookup: RegistryLookup): readonly string[] {
  const chains: string[] = [];
  for (let from: number | null = 0; from !== null;) {
    const read = shardLookup(state, lookup, from);
    chains.push(...read.chains);
    from = read.next;
  }
  return chains;
}

/** Every chain a shard Workflow's lookup finds, read a page at a time by `page`. */
export async function lookupAll(page: (from: number) => Promise<LookupPage>): Promise<readonly string[]> {
  const chains: string[] = [];
  for (let from: number | null = 0; from !== null;) {
    const read: LookupPage = await page(from);
    chains.push(...read.chains);
    from = read.next;
  }
  return chains;
}

export function shardRequest(state: RegistryShardState, deploymentRequestId: string): DeploymentRequestRecord | null {
  return state.requests.find((record) => record.deploymentRequestId === deploymentRequestId) ?? null;
}

/**
 * The refusal `record` would meet in the shard, `null` when it has room: the ingress asks before its request takes an
 * ordinal, and deployment requests are serialized and registrations never take the records' share, so the room it found
 * is still there when it records.
 */
export function shardRequestRoom(state: RegistryShardState, record: DeploymentRequestRecord): string | null {
  if (state.requests.length >= registryCapacity.requests) return registryShardFullCode;
  return state.requestBytes + entryBytes(record, state.requests.length) > registryCapacity.requestBytes ? ingressContinuationCode : null;
}

/** `state` with `record`; a record of the same request is never replaced, as a request answers once. */
export function shardRecord(state: RegistryShardState, record: DeploymentRequestRecord): RegistryShardState {
  if (shardRequest(state, record.deploymentRequestId) !== null) return state;
  return { ...state, requests: [...state.requests, record], requestBytes: state.requestBytes + entryBytes(record, state.requests.length) };
}
