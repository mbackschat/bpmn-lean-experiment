/**
 * A population's registry shards, pure (HD2, [population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * each holds the registrations of the chains its spread assigns it, slimmed to the keys of the addresses a lookup reads
 * (`AddressKey`), so a registration's bytes never grow with its channel values. Chains spread by their Workflow ID's digest, not by
 * address: every chain waiting on one Message or Signal would otherwise land in one shard. So a lookup reads every
 * shard, a page of matching chains at a time, and the ingress counts registrations across them
 * (`populationCapacity.registrations`); a shard's own cap is physical, refused with its own code.
 */
import { compareStrings } from "@bpmn-lean/kernel";

import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity } from "./capacity.js";
import type { registrationCapacityCode } from "./population-registration.js";
import type { instanceIdentityBoundCode } from "./population.js";
import type { JsonValue, WaitAddressView } from "./port.js";
import { shardOf } from "./shard-spread.js";

/** Host restrictions of one registry shard, each refused with a stable code, never a meaning of the construct. */
export const registryCapacity = {
  /**
   * The registrations hold at most 65,536 address keys of 101 bytes each, a Message's channel and name keys with their
   * comma, beside 8,192 entries of at most 7,241 bytes, a 1,000-byte Workflow ID and the chain's instance identity of
   * 1,024 control characters, 6,160 bytes in canonical JSON, among them: about 65.9 MB, 258 KB to a shard on average,
   * 56% of its room. Chains spread by a hash of their Workflow IDs, which follow from identities callers choose, so the
   * fill holds for identities not chosen to collide; chosen ones meet `registryShardFullCode` or
   * `host.capacity.continuation` in their shard. In the cheapest wait measured a chain held about 414 keys, about 43 KB
   * (2026-12-09, a measurement, not a bound), and 200 spreads of 138 such chains beside 8,054 one-key chains filled the
   * fullest shard to 300 KB of its 448 KiB (scratch simulation, 2026-12-09), where 128 shards reached 374 KB. The
   * identities, which a snapshot reads chains in the order of, narrow that margin at their widest: a shard holds 68
   * chains of 8 keys and identities of 1,024 control characters, which a spread of 8,192 such chains passes in some
   * shard with probability at most 2.3e-6 (the binomial tail over 256 shards), and 40 spreads of 79 chains of 414 keys
   * beside 8,113 of 4 keys, all at such identities, filled the fullest to 412,875 bytes of 458,575 (scratch
   * simulations, 2026-12-10).
   */
  shards: 256,
  /** Registrations one shard holds at most, whatever the population's count. */
  registrations: 1_024,
  /** Matching chains one lookup page answers at most. */
  pageEntries: 256,
} as const;

/** The registry shard a chain's registration lives in, spread by its Workflow ID, so no address gathers its chains in one shard (HD2). */
export const registryShardOf = (workflowId: string, shards: number): number => shardOf(canonicalJson(["registryShard", workflowId]), shards);

/** A registration its shard has no room for, though the population's count would take it. */
export const registryShardFullCode = "host.population.registryShardFull";

/**
 * The halt of a chain whose waits its shard did not take, since it holds a later revision that this chain never registered:
 * an entry an earlier life of its identity left when it ended outside the engine, terminated, cancelled or failed, or one from before a Reset.
 */
export const registrationSupersededCode = "host.population.registrationSuperseded";
/** A registration that would hold more address keys across the population than `populationCapacity.addressKeys`. */
export const addressKeyCapacityCode = "host.population.addressKeyCapacity";
const ingressContinuationCode = capacityCode(CapacityBound.Continuation);

/** Why a registration is not taken, and so all for which the engine halts an instance: whoever explains a halt has a word for each. */
export type RegistrationRefusalCode =
  | typeof registrationCapacityCode
  | typeof addressKeyCapacityCode
  | typeof registryShardFullCode
  | typeof ingressContinuationCode
  | typeof instanceIdentityBoundCode
  | typeof registrationSupersededCode;

/** A wait's address without its occurrence, which a lookup never reads. */
export type WaitAddress = Omit<WaitAddressView, "occurrence">;

/** The distinct addresses of `addresses`, without their occurrences, in first-seen order. */
export function distinctAddresses(addresses: readonly WaitAddress[]): readonly WaitAddress[] {
  const distinct = new Map<string, WaitAddress>();
  for (const { message, signal } of addresses) {
    const address = { ...message === undefined ? {} : { message }, ...signal === undefined ? {} : { signal } };
    distinct.set(canonicalJson(address), address);
  }
  return [...distinct.values()];
}

/**
 * A wait's address as the population holds it, without its occurrence, which a lookup never reads: each part a lookup
 * matches as the first 128 bits of the SHA-256 of its canonical JSON (`addressKey`), never its value. Lookups match parts by canonical
 * equality, so equal keys answer as equal values do; two values sharing a key would only make a lookup name a chain
 * that then reaches nothing, which a scan leaves out. A match never needs the value back: the chain answers it.
 */
export interface AddressKey {
  readonly message?: { readonly channel: string; readonly name?: string };
  readonly signal?: string;
}

/** A chain's registration as the ingress and its shard take it: its addresses' keys, each once. */
export interface KeyedRegistration {
  readonly workflowId: string;
  readonly processInstanceId: string;
  readonly deploymentId: number;
  readonly revision: number;
  readonly addresses: readonly AddressKey[];
}

/** A chain's registration as its shard holds it: its addresses, deduplicated, at its publication `revision`. */
export interface ShardRegistration {
  readonly workflowId: string;
  /** The chain's instance identity, which a snapshot reads chains in the order of (`shardIdentityLookup`). */
  readonly instanceId: string;
  readonly deploymentId: number;
  readonly revision: number;
  readonly addresses: readonly AddressKey[];
}

/**
 * `registrations` holds one entry a chain, in no order a lookup may read: it orders what it finds by keys that name a
 * chain as long as it lives (`shardLookup`, `shardIdentityLookup`). `registrationBytes` is what the registrations add to
 * the shard's carried argument, kept as they change so none is measured twice; it keeps the argument within the
 * continuation bound (`shardRoom`).
 * `version` counts the changes to `registrations`, so the ingress tells a later count from an earlier one.
 */
export interface RegistryShardState {
  readonly registrations: readonly ShardRegistration[];
  readonly registrationBytes: number;
  /** The address keys the registrations hold together. */
  readonly keys: number;
  readonly version: number;
}

/** The Continue-As-New argument a shard carries beside its state. */
export interface RegistryShardFrame {
  readonly population: string;
  readonly shard: number;
}

export const emptyShard: RegistryShardState = { registrations: [], registrationBytes: 0, keys: 0, version: 0 };

/** What the registrations of a shard of `frame` may add to its argument: the continuation bound less the empty argument's bytes. */
export function shardRoom(frame: RegistryShardFrame): number {
  const most = Number.MAX_SAFE_INTEGER;
  return chainCapacity.continuationBytes -
    canonicalBytes({ ...frame, carried: { ...emptyShard, registrationBytes: most, keys: most, version: most } });
}

/**
 * What became of one registration: it is the chain's `current` one, it was `refused` with a code and changed nothing, or
 * a later one of its chain `superseded` it. An earlier registration is never told a later one's verdict.
 */
export type RegistrationVerdict = { readonly kind: "current" } | { readonly kind: "refused"; readonly code: RegistrationRefusalCode } | { readonly kind: "superseded" };

/**
 * The shard's registrations once one registration was applied or refused: their count at `version`, which the ingress
 * keeps as the shard's latest (`withRegistered`), so a retried Update or an answer out of order never miscounts.
 */
export interface ShardRegistered {
  readonly count: number;
  readonly keys: number;
  readonly version: number;
  readonly verdict: RegistrationVerdict;
}

/** The bytes one entry adds to a list of `count` entries, its separating comma included. */
const entryBytes = (entry: unknown, count: number): number => canonicalBytes(entry) + (count > 0 ? 1 : 0);

/**
 * `state` with a chain's registration: a later or equal revision replaces the chain's, no addresses removes it. A new
 * chain is refused with `refusedNew` unless `admitsNew` (the population's count is the ingress's), then with
 * `registryShardFullCode` past the shard's own cap; a registration adding more address keys than `keyRoom`, the
 * population's room the ingress found, with `addressKeyCapacityCode`; and any registration the shard could not carry
 * across Continue-As-New with `host.capacity.continuation`. A removal or a registration holding fewer keys is never refused.
 */
export function shardRegister(frame: RegistryShardFrame, state: RegistryShardState, registration: KeyedRegistration,
  admitsNew: boolean, refusedNew: RegistrationRefusalCode, keyRoom: number): readonly [RegistryShardState, ShardRegistered] {
  const as = (next: RegistryShardState, verdict: RegistrationVerdict = { kind: "current" }): readonly [RegistryShardState, ShardRegistered] =>
    [next, { count: next.registrations.length, keys: next.keys, version: next.version, verdict }];
  const refused = (code: RegistrationRefusalCode): readonly [RegistryShardState, ShardRegistered] => as(state, { kind: "refused", code });
  const at = state.registrations.findIndex((entry) => entry.workflowId === registration.workflowId);
  const held = at < 0 ? undefined : state.registrations[at];
  if (held !== undefined && held.revision > registration.revision) return as(state, { kind: "superseded" });
  const others = held === undefined ? state.registrations : [...state.registrations.slice(0, at), ...state.registrations.slice(at + 1)];
  const without = held === undefined ? state.registrationBytes : state.registrationBytes - entryBytes(held, others.length);
  const heldKeys = held?.addresses.length ?? 0;
  if (registration.addresses.length === 0) {
    return held === undefined ? as(state)
      : as({ ...state, registrations: others, registrationBytes: without, keys: state.keys - heldKeys, version: state.version + 1 });
  }
  if (held === undefined && !admitsNew) return refused(refusedNew);
  if (held === undefined && state.registrations.length >= registryCapacity.registrations) return refused(registryShardFullCode);
  const entry = slimRegistration(registration);
  // The same registration again, as a retried Update brings it, changes nothing.
  if (held !== undefined && canonicalJson(held) === canonicalJson(entry)) return as(state);
  const addedKeys = entry.addresses.length - heldKeys;
  if (addedKeys > 0 && addedKeys > keyRoom) return refused(addressKeyCapacityCode);
  const bytes = without + entryBytes(entry, others.length);
  if (bytes > shardRoom(frame)) return refused(ingressContinuationCode);
  return as({ registrations: [...others, entry], registrationBytes: bytes, keys: state.keys + entry.addresses.length - heldKeys,
    version: state.version + 1 });
}

function slimRegistration(registration: KeyedRegistration): ShardRegistration {
  const keyed = new Map<string, AddressKey>();
  for (const address of registration.addresses) keyed.set(canonicalJson(address), address);
  return { workflowId: registration.workflowId, instanceId: registration.processInstanceId, deploymentId: registration.deploymentId,
    revision: registration.revision, addresses: [...keyed.values()] };
}

/**
 * What a lookup finds chains by: a Signal address, or a Message by its channel or, without one, its name, among the
 * chains of `deployments` (every deployment when `null`).
 */
export type RegistryLookup =
  | { readonly kind: "signal"; readonly address: JsonValue }
  | { readonly kind: "message"; readonly name: string | null; readonly channel: JsonValue; readonly deployments: readonly number[] | null };

/** A lookup as a shard takes it: each part it matches as its key (`AddressKey`, `keyedLookup`). */
export type KeyedLookup =
  | { readonly kind: "signal"; readonly address: string }
  | { readonly kind: "message"; readonly name: string | null; readonly channel: string | null; readonly deployments: readonly number[] | null };

/**
 * One page of a lookup: the Workflow IDs of the matching chains, in their order, and whether others follow the last. The
 * Workflow ID names its chain as long as the chain lives, so one that leaves the shard and returns between two pages
 * stands where it stood, and a reader that goes on past the last Workflow ID it read never reads a chain twice.
 */
export interface LookupPage {
  readonly chains: readonly string[];
  readonly more: boolean;
}

function matcher(lookup: KeyedLookup): (entry: ShardRegistration) => boolean {
  switch (lookup.kind) {
    case "signal":
      return (entry) => entry.addresses.some((held) => held.signal === lookup.address);
    case "message": {
      const { channel, name } = lookup;
      return (entry) => (lookup.deployments === null || lookup.deployments.includes(entry.deploymentId)) &&
        entry.addresses.some((held) => held.message !== undefined &&
          (channel === null ? held.message.name !== undefined && held.message.name === name : held.message.channel === channel));
    }
  }
}

/**
 * The page of chains `lookup` finds past the Workflow ID `after`, at most `registryCapacity.pageEntries`; `null` stands
 * before the first, since a Workflow ID may be empty.
 */
export function shardLookup(state: RegistryShardState, lookup: KeyedLookup, after: string | null): LookupPage {
  const matches = matcher(lookup);
  const found = state.registrations.filter((entry) => matches(entry) && (after === null || compareStrings(entry.workflowId, after) > 0))
    .map((entry) => entry.workflowId).sort(compareStrings);
  return { chains: found.slice(0, registryCapacity.pageEntries), more: found.length > registryCapacity.pageEntries };
}

/**
 * Where an identity-ordered lookup resumes: past the chains before `instanceId`, and past those of the chains of
 * `instanceId` itself, in the order of their Workflow IDs, that `ties` names: none, those up to a Workflow ID, which may
 * be empty, or all. A merge over the shards needs all three, since equal identities follow by shard. The lookup by
 * Workflow ID shares no cursor with it: its key is unique in a shard, so it has no ties to place, and its reader would
 * carry an identity of up to 6 KiB that orders nothing there.
 */
export interface IdentityAfter {
  readonly instanceId: string;
  readonly ties: { readonly kind: "none" } | { readonly kind: "through"; readonly workflowId: string } | { readonly kind: "all" };
}

/** A matching chain in identity order, with what places it there. */
export type IdentityEntry = readonly [workflowId: string, instanceId: string];

/** Whether a chain of the identity a reader stopped at lies past the chains `ties` names. */
function pastTies(ties: IdentityAfter["ties"], workflowId: string): boolean {
  switch (ties.kind) {
    case "none":
      return true;
    case "through":
      return compareStrings(workflowId, ties.workflowId) > 0;
    case "all":
      return false;
  }
}

/**
 * The chains `lookup` finds past `after`, in the kernel's order of instance identities (`compareStrings`, as
 * `linearizeReceivers` orders the chains' lists) and by Workflow ID among equal identities, at most `limit` of them;
 * `more` when others follow. A snapshot merges the shards' answers into that order across the population (`scanSnapshot`).
 */
export function shardIdentityLookup(state: RegistryShardState, lookup: KeyedLookup, after: IdentityAfter | null,
  limit: number): Readonly<{ chains: readonly IdentityEntry[]; more: boolean }> {
  const matches = matcher(lookup);
  const past = (entry: ShardRegistration): boolean => {
    if (after === null) return true;
    const order = compareStrings(entry.instanceId, after.instanceId);
    return order > 0 || (order === 0 && pastTies(after.ties, entry.workflowId));
  };
  const found = state.registrations.filter((entry) => matches(entry) && past(entry))
    .sort((left, right) => compareStrings(left.instanceId, right.instanceId) || compareStrings(left.workflowId, right.workflowId));
  return { chains: found.slice(0, limit).map((entry) => [entry.workflowId, entry.instanceId] as const), more: found.length > limit };
}

/** Every chain `lookup` finds in one shard, page by page as a reader of its Workflow reads them. */
export function shardLookupAll(state: RegistryShardState, lookup: KeyedLookup): readonly string[] {
  const chains: string[] = [];
  for (let more = true; more;) {
    const page = shardLookup(state, lookup, chains.at(-1) ?? null);
    chains.push(...page.chains);
    more = page.more;
  }
  return chains;
}
