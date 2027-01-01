/**
 * What the population ingress decides of a deployment request or a chain registration against the deployments, chains and
 * address keys its state counts ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)): its
 * bounds and refusals, the ordinal and the records a deployment takes, and the counts its registry shards report. The hosts
 * call it beside the driver (`population.ts`), whose state it reads and which imports only types from here, so the driver
 * never registers anything itself.
 */
import { CapacityBound, capacityCode, oversized, utf8Bytes } from "./capacity.js";
import { admittedAtRest, ingressContinuationCode, type IngressFrame } from "./population-carry.js";
import { noRecords, registryWrites, type DeploymentRequestRecord, type NewestVersion, type KeyWrites, type RegistryAsk, type RegistryRecords } from "./population-keys.js";
import type { DeploymentRequest } from "./population-contract.js";
import type { RegistrationRefusalCode, WaitAddress } from "./population-registry.js";
import { withoutDeployments } from "./population-timers.js";
import { instanceIdentityBoundCode, populationCapacity, readingsOf, type IngressState } from "./population.js";
import type { PopulationPort, Wire } from "./port.js";

export const registrationCapacityCode = "host.population.registrationCapacity";
export const deploymentCapacityCode = "host.population.deploymentCapacity";
/** A deployment request whose identifier, digest, a process key or a root Message start name passes its byte bound. */
export const deploymentRequestIdBoundCode = "host.population.deploymentRequestIdBound";
export const deploymentDigestBoundCode = "host.population.deploymentDigestBound";
export const processKeyBoundCode = "host.population.processKeyBound";
export const messageStartNameBoundCode = "host.population.messageStartNameBound";
/** A deployment with more process keys or root Message start names than `populationCapacity` admits (CIB-LIM-0141). */
export const deploymentKeysBoundCode = "host.population.deploymentKeysBound";
export const deploymentMessageStartsBoundCode = "host.population.deploymentMessageStartsBound";
/** A deployment that would make a root Message start name's subscribers pass `populationCapacity.messageStartSubscribers`. */
export const messageStartSubscribersBoundCode = "host.population.messageStartSubscribersBound";
/** A deployment request identifier registered again with another definition digest. */
export const deploymentRequestConflictCode = "host.population.deploymentRequestConflict";

/**
 * The refusals of a deployment request for what it holds and nothing else, which every sending of it meets again. The bounds below
 * name no other code, so one that is added must stand here, where `registrationRefusedForGood` finds it.
 */
const contentCodes = [
  capacityCode(CapacityBound.Program), capacityCode(CapacityBound.Stimulus), deploymentRequestIdBoundCode, deploymentDigestBoundCode,
  processKeyBoundCode, messageStartNameBoundCode, deploymentKeysBoundCode, deploymentMessageStartsBoundCode,
] as const;
type ContentCode = (typeof contentCodes)[number];
export type ModelRefusalCode =
  | typeof deploymentKeysBoundCode | typeof deploymentMessageStartsBoundCode | typeof processKeyBoundCode | typeof messageStartNameBoundCode;
export const deploymentContentCodes: readonly string[] = contentCodes;

/**
 * A deployment to register: its summary, the bytes of its longest identifier and its identity bound, or the refusal of
 * its admission.
 */
export type DeploymentCandidate =
  | { readonly summary: Wire; readonly identifierBytes: number; readonly identityBytes: number }
  | { readonly refused: string };

/** The candidate a program registers as that admission accepted. */
export function deploymentCandidate<P, S, M>(port: PopulationPort<P, S, M>, program: P): Exclude<DeploymentCandidate, { readonly refused: string }> {
  return { summary: port.deploymentSummary(program), identifierBytes: port.identifierBytes(program), identityBytes: port.identityBytes(program) };
}

/** A registered deployment's ordinal, each key's version and its deploy time, the origin of its Timer starts. */
export type DeploymentAnswer =
  | { readonly deploymentId: number; readonly versions: readonly (readonly [string, number])[]; readonly deployedAtMs: number }
  | { readonly refused: string };

/**
 * What a program that carries processes of other deployments was assembled for: the ordinal and the versions stamped on its own
 * processes, and the deployment each process its Calls name was taken from, as the newest of its key. It is right for a registry
 * where all of this still holds and for no other, and nothing in the program or in the kernel would tell.
 */
export interface AssembledFor {
  readonly deploymentId: number;
  readonly versions: readonly (readonly [string, number])[];
  readonly called: readonly (readonly [string, number])[];
}

/** The version a deployment gives each process of its own document. */
export type DeploymentVersions = AssembledFor["versions"];

/**
 * The refusal of a program assembled for a registry that another deployment changed since. The request took no ordinal and has no
 * record, and the same program meets it again: its sender assembles anew from what the population holds now.
 */
export const calledOvertakenCode = "host.population.calledOvertaken";

/** The process keys whose newest versions decide whether a program is still right (`overtaken`). */
export const assembledKeys = ({ versions, called }: AssembledFor): readonly string[] => [...new Set([...versions, ...called].map(([key]) => key))];

/**
 * Whether the registration that comes next, over the `newest` versions of `assembledKeys`, is not the one a program was assembled
 * for. The ordinal alone does not tell: the ingress holds a deployment before its key records are written, so a sender who reads
 * between the two has the right ordinal and an old version.
 */
export function overtaken<M>(state: IngressState<M>, { deploymentId, versions, called }: AssembledFor, newest: readonly NewestVersion[]): boolean {
  const of = (key: string): NewestVersion | undefined => newest.find(([held]) => held === key);
  return state.deployments + 1 !== deploymentId || versions.some(([key, version]) => (of(key)?.[1] ?? 0) + 1 !== version) ||
    called.some(([key, from]) => of(key)?.[2] !== from);
}

/** What one process chain registered: the addresses of its open waits at its publication `revision`. */
export interface ChainRegistration {
  readonly workflowId: string;
  readonly processInstanceId: string;
  readonly deploymentId: number;
  readonly revision: number;
  readonly addresses: readonly WaitAddress[];
}

/**
 * The deployment request `deploymentRequestId` registered as: `state` with its ordinal taken, its answer, the record its
 * registry shard keeps (`null` when it took no ordinal or answered before), the registered summary its deployment
 * Workflow holds and the key and name records it changes (each `null` unless it registered).
 */
/** `writes` are the records the request leaves, its own record among them, `null` when it leaves none. */
export interface DeploymentRegistration<M> {
  readonly state: IngressState<M>;
  readonly answer: DeploymentAnswer;
  readonly summary: Wire | null;
  readonly writes: KeyWrites | null;
}

/**
 * Register a deployment `candidate` (its kernel summary) under the caller's request identifier at `atMs`, over `read`,
 * the key shards' records of what the registration reads (`registryAskNext`): the next deploy ordinal and each key's
 * version, or the kernel's refusal, which also takes its ordinal, as does a candidate that the kernel's admission
 * refused before (population contract §2.3). The request's shard decides it then (`requestAnswered`). A registered deployment
 * supersedes its key's current one, whose consumed Timer start occurrences can never decide a verdict again and leave
 * the ledger.
 */
/** The code of the byte bound that a deployment request's identifier or digest passes, `null` for neither. No record has such a one. */
export function identifierRefusal({ deploymentRequestId, digest }: Pick<DeploymentRequest, "deploymentRequestId" | "digest">): ContentCode | null {
  if (utf8Bytes(deploymentRequestId) > populationCapacity.deploymentRequestIdBytes) return deploymentRequestIdBoundCode;
  return utf8Bytes(digest) > populationCapacity.deploymentDigestBytes ? deploymentDigestBoundCode : null;
}

/**
 * The code of the first bound that the size of a deployment request passes, `null` for none, before its program is read: its
 * client asks before it sends it, and the ingress before it takes it (`oversized`). The label has one bound with what the program
 * was assembled for, which names the processes that stand in the program, each in far fewer bytes than the process takes there.
 */
export function requestRefusal(request: Omit<DeploymentRequest, "config">): ContentCode | null {
  const { program, label, assembledFor } = request;
  return oversized(CapacityBound.Program, program) ?? oversized(CapacityBound.Stimulus, assembledFor === undefined ? label : { label, assembledFor }) ??
    identifierRefusal(request);
}

/** The code of the first byte bound a deployment request passes (`populationCapacity`), `null` for none. */
function boundRefusal<P, S, M>(port: PopulationPort<P, S, M>, deploymentRequestId: string, digest: string,
  candidate: DeploymentCandidate): ContentCode | null {
  const refused = identifierRefusal({ deploymentRequestId, digest });
  if (refused !== null || !("summary" in candidate)) return refused;
  return modelRefusal(port.registryReads(candidate.summary));
}

/**
 * The code of the first bound that the process keys and root Message start names of a deployment pass, each listed once, `null` for
 * none. They stand in the model, so its author can be told before the version is stored.
 */
export function modelRefusal({ keys, names }: RegistryAsk): ModelRefusalCode | null {
  if (keys.length > populationCapacity.deploymentKeys) return deploymentKeysBoundCode;
  if (names.length > populationCapacity.deploymentMessageStarts) return deploymentMessageStartsBoundCode;
  if (keys.some((key) => utf8Bytes(key) > populationCapacity.processKeyBytes)) return processKeyBoundCode;
  if (names.some((name) => utf8Bytes(name) > populationCapacity.messageStartNameBytes)) return messageStartNameBoundCode;
  return null;
}

export function registerDeployment<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>,
  read: RegistryRecords, deploymentRequestId: string, digest: string, candidate: DeploymentCandidate, atMs: number): DeploymentRegistration<M> {
  const proposed = proposedDeployment(port, state, read, deploymentRequestId, digest, candidate, atMs);
  const unchanged = (answer: DeploymentAnswer): DeploymentRegistration<M> => ({ state, answer, summary: null, writes: null });
  if ("refused" in proposed) return unchanged(proposed);
  const fitted = admittedAtRest(frame, proposed.state);
  return fitted === null ? unchanged({ refused: ingressContinuationCode }) : { ...proposed, state: fitted };
}

/**
 * The records a deployment request leaves if the ingress takes it, `null` if its own bounds refuse it. They follow from
 * the deployments the ingress holds, never from its room at rest, which other inputs change while the request waits on
 * the key shards: so the room the shards measure for them (`keyShardRoom`) is the room the writes it applies need,
 * whichever evaluation applies them. Deployments are serialized, so the deployments it holds do not change meanwhile.
 */
export function deploymentWrites<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, read: RegistryRecords,
  deploymentRequestId: string, digest: string, candidate: DeploymentCandidate, atMs: number): KeyWrites | null {
  const proposed = proposedDeployment(port, state, read, deploymentRequestId, digest, candidate, atMs);
  return "refused" in proposed ? null : proposed.writes;
}

function proposedDeployment<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, read: RegistryRecords,
  deploymentRequestId: string, digest: string, candidate: DeploymentCandidate, atMs: number):
  (DeploymentRegistration<M> & { readonly writes: KeyWrites }) | { readonly refused: string } {
  const bound = boundRefusal(port, deploymentRequestId, digest, candidate);
  if (bound !== null) return { refused: bound };
  if (state.deployments >= populationCapacity.deployments) return { refused: deploymentCapacityCode };
  const [next, answer, summary, records] = withDeployment(port, state, read, candidate, atMs);
  if (records.names.some((record) => record.keys.length > populationCapacity.messageStartSubscribers)) {
    return { refused: messageStartSubscribersBoundCode };
  }
  return { state: next, answer, summary, writes: { ordinal: next.deployments, records, requests: [{ deploymentRequestId, digest, answer }] } };
}

/** What the request that `known` records is answered when it comes again with `digest`. */
export function requestAnswer(known: DeploymentRequestRecord, digest: string): DeploymentAnswer {
  return known.digest === digest ? known.answer : { refused: deploymentRequestConflictCode };
}

/**
 * `registration` as the key shards decide it: `known`, the record the request's shard holds, answers again, another
 * digest is a conflict (population contract §2.3); `room`, the refusal a key shard would give the records the request
 * leaves (`keyShardRoom`), refuses it before it takes an ordinal. Either leaves `state` as it was.
 */
export function requestAnswered<M>(state: IngressState<M>, digest: string, registration: DeploymentRegistration<M>,
  known: DeploymentRequestRecord | null, room: string | null): DeploymentRegistration<M> {
  const unchanged = (answer: DeploymentAnswer): DeploymentRegistration<M> => ({ state, answer, summary: null, writes: null });
  if (known !== null) return unchanged(requestAnswer(known, digest));
  return registration.writes !== null && room !== null ? unchanged({ refused: room }) : registration;
}

/**
 * A deployment request evaluated again once its Workflow started under ordinal `started`, since the ingress took other
 * inputs meanwhile. It held back the request's room from them (`holdingRoom`), so it takes the request; one it does not
 * take is refused and still consumes `started`, recording nothing: that Workflow holds this program, and a later
 * request under the ordinal would find it (`USE_EXISTING`). The consumed ordinal grows the state at rest by at most one
 * digit, which the item in flight absorbs as it absorbs its own ordinal's (`restingIngressBytes`).
 */
export function startedDeployment<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>,
  read: RegistryRecords, deploymentRequestId: string, digest: string, candidate: DeploymentCandidate, atMs: number,
  started: number): DeploymentRegistration<M> {
  const registered = registerDeployment(port, frame, state, read, deploymentRequestId, digest, candidate, atMs);
  if (registered.state !== state) return registered;
  const consumed = { ...state, deployments: started, refused: [...state.refused, started] };
  return { state: admittedAtRest(frame, consumed) ?? consumed, answer: { refused: ingressContinuationCode }, summary: null, writes: null };
}

function withDeployment<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, read: RegistryRecords,
  candidate: DeploymentCandidate, atMs: number): readonly [IngressState<M>, DeploymentAnswer, Wire | null, RegistryRecords] {
  const deploymentId = state.deployments + 1;
  const refusedAt = (refusal: string): readonly [IngressState<M>, DeploymentAnswer, null, RegistryRecords] =>
    [{ ...state, deployments: deploymentId, refused: [...state.refused, deploymentId] }, { refused: refusal }, null, noRecords];
  if ("refused" in candidate) return refusedAt(candidate.refused);
  // The part of the compact registry the records hold answers as the whole registry
  // (`Kernel.Laws.Population.Deploy.registerSummary_agrees`).
  const registry = port.projectedRegistry(readingsOf(port, state), read.keys);
  const outcome = port.registerSummary(registry, deploymentId, candidate.summary, atMs);
  if ("refused" in outcome) return refusedAt(outcome.refused);
  const answer = { deploymentId, versions: outcome.versions, deployedAtMs: atMs };
  const superseded = port.currentOf(registry, outcome.key);
  return [{
    ...state,
    deployments: deploymentId,
    currentIds: [...state.currentIds.filter((held) => held !== superseded), deploymentId],
    readings: port.readingsOf(outcome.registry),
    identityBytes: Math.max(state.identityBytes, candidate.identityBytes),
    identifierBytes: Math.max(state.identifierBytes, candidate.identifierBytes),
    timers: superseded === null ? state.timers : withoutDeployments(state.timers, new Set([superseded])),
  }, answer, outcome.summary, registryWrites(read, port.registryRecords(outcome.registry), outcome.key)];
}

/** The deploy ordinals of the registered deployments, in deploy order; a refused request holds an ordinal but no deployment. */
export function registeredDeploymentIds<M>(state: IngressState<M>): readonly number[] {
  return Array.from({ length: state.deployments }, (_, index) => index + 1).filter((deploymentId) => !state.refused.includes(deploymentId));
}

/**
 * The refusal of a chain's registration before its shard is asked: an identity past the population's identity bound
 * (`instanceIdentityBoundCode`). A registration that removes the chain is never refused.
 */
export function registrationRefusal<M>(state: IngressState<M>, registration: { readonly processInstanceId: string; readonly addresses: readonly unknown[] }): RegistrationRefusalCode | null {
  if (registration.addresses.length === 0) return null;
  return utf8Bytes(registration.processInstanceId) > state.identityBytes ? instanceIdentityBoundCode : null;
}

/**
 * Whether a registration that may add a chain is admitted against the population's count, with `pending` registrations
 * still at their shards; a shard refuses only a new chain that is not admitted (`registrationCapacityCode`), so an
 * update or a removal is never refused by the count.
 */
export function admitsNewRegistration<M>(state: IngressState<M>, pending: number): boolean {
  return registeredChains(state) + pending < populationCapacity.registrations;
}

/**
 * The address keys a registration may add, with registrations holding `pendingKeys` keys still at their shards, each
 * counted whole since its shard decides how many it adds; a shard refuses a registration adding more
 * (`addressKeyCapacityCode`), so a removal or a registration holding fewer keys is never refused by the count.
 */
export function addressKeyRoom<M>(state: IngressState<M>, pendingKeys: number): number {
  return populationCapacity.addressKeys - registeredAddressKeys(state) - pendingKeys;
}

/** Registrations at their shards: how many, and the address keys they hold together. */
export interface PendingRegistrations {
  readonly registrations: number;
  readonly keys: number;
}

/**
 * Whether a registration holding `keys` address keys goes to its shard now, beside the `pending` ones at theirs. Alone it
 * always does, and its shard decides by both counts; beside others only while the chain count takes one more and
 * the key room left holds all its keys, so concurrent registrations never pass either count.
 */
export function registrationProceeds<M>(state: IngressState<M>, pending: PendingRegistrations, keys: number): boolean {
  return pending.registrations === 0 ||
    (admitsNewRegistration(state, pending.registrations) && addressKeyRoom(state, pending.keys) >= keys);
}

/** The address keys the registry shards hold. */
export function registeredAddressKeys<M>(state: IngressState<M>): number {
  return state.registered.reduce((sum, shard) => sum + shard.keys, 0);
}

/** A registry shard's count of registrations and of the address keys they hold, at its `version`. */
export interface ShardCount {
  readonly count: number;
  readonly keys: number;
  readonly version: number;
}

/** The chain registrations the registry shards hold. */
export function registeredChains<M>(state: IngressState<M>): number {
  return state.registered.reduce((sum, shard) => sum + shard.count, 0);
}

/** How many the population holds of what it takes only so many of. */
export interface Room {
  readonly held: number;
  readonly limit: number;
}

/**
 * What stops an instance that begins to wait once either is full (CIB-LIM-0143): the instances that wait for a Message or a
 * Signal, and the addresses each of them waits at, together: two instances at one address count two.
 */
export interface WaitingRoom {
  readonly instances: Room;
  readonly addresses: Room;
}

export function waitingRoom<M>(state: IngressState<M>): WaitingRoom {
  return {
    instances: { held: registeredChains(state), limit: populationCapacity.registrations },
    addresses: { held: registeredAddressKeys(state), limit: populationCapacity.addressKeys },
  };
}

/** `state` with shard `shard`'s count, unless the ingress already holds a later one. */
export function withRegistered<M>(state: IngressState<M>, shard: number, outcome: ShardCount): IngressState<M> {
  const held = state.registered[shard];
  if (held !== undefined && held.version >= outcome.version) return state;
  const registered = Array.from({ length: Math.max(state.registered.length, shard + 1) },
    (_, index) => state.registered[index] ?? { count: 0, keys: 0, version: 0 });
  registered[shard] = { count: outcome.count, keys: outcome.keys, version: outcome.version };
  return { ...state, registered };
}
