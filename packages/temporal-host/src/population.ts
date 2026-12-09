/**
 * The population ingress's pure decisions ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * its deployment registry, chain registrations, command ledger and queue, consumed Timer start occurrences, and the
 * driver that runs one command or emitted hand-off at a time as a serialized fan-out.
 *
 * The driver is a state machine over plain JSON, except the in-flight fan-out machine, which stays the binding's value
 * between actions (`IngressState`): `advance` takes the next queued item and runs every step that needs no
 * answer from outside, until it names the one `Action` it needs answered or has nothing to do; `answer` records what the
 * action returned. A Workflow performs each action through Activities, an in-process host directly, and both carry the
 * same state across Continue-As-New. Every match, order, budget, identity and verdict is a call of the kernel's
 * population layer through `PopulationPort`; the driver only routes the receivers it is given to the chains and
 * deployments that hold them.
 */
import { leastRefusal } from "@bpmn-lean/kernel";

import { canonicalJson } from "./canonical-json.js";
import { CapacityBound, canonicalBytes, capacityCode, chainCapacity, utf8Bytes } from "./capacity.js";
import type { HostConfig } from "./host-contract.js";
import { IngressCapacityExceeded, admittedAtRest, answerReserve, fittedAtRest, ingressContinuationCode, type IngressFrame } from "./population-carry.js";
import { entryBytes, fanningOut, recorded, roomFor, spent, stoppable, type AnswerBytes } from "./population-answer.js";
import {
  consumeTimer, emptyTimerLedger, timerConsumed, timerLedgerEntries, withoutDeployments, type NextOccurrence, type TimerLedger,
} from "./population-timers.js";
import type {
  CommandView, JsonValue, MessageScan, OccurrenceId, PopulationPort, WaitAddressView, ReachOutcome, ResolutionParts,
  SelectorView, Wire,
} from "./port.js";

/** Host restrictions of the ingress, each refused with a stable code, never a meaning of the construct. */
export const populationCapacity = {
  receivers: 1_000,
  registrations: 8_192,
  deployments: 4_096,
  ledger: 1_024,
  queue: 256,
  timerOccurrences: 4_096,
} as const;

export const queueFullCode = "host.population.queueFull";
/**
 * A command refused while emitted hand-offs wait for room the next drain frees: unlike `host.capacity.continuation`,
 * which every retry meets again, it ends as the hand-offs are taken (#142).
 */
export const handOffsWaitingCode = "host.population.handOffsWaiting";
/** The refusals before acceptance that a drain ends, so a caller retries them as it retries transport. */
export const drainingCodes: ReadonlySet<string> = new Set([queueFullCode, handOffsWaitingCode]);
export const registrationCapacityCode = "host.population.registrationCapacity";
export const deploymentCapacityCode = "host.population.deploymentCapacity";
export const fanOutCapacityCode = "host.population.fanOutCapacity";
export const timerLedgerCapacityCode = "host.population.timerLedgerCapacity";
/** A deployment request identifier registered again with another definition digest. */
export const deploymentRequestConflictCode = "host.population.deploymentRequestConflict";
/** The code a delivery to a chain that no longer exists fails with. */
export const chainGoneCode = "workflow-closed";
/**
 * A population start's instance identity is already hosted by a chain no population start made (a direct start of that
 * identity): the start is refused, never attached to the other chain or waited on.
 */
export const instanceIdentityInUseCode = "host.population.instanceIdentityInUse";
/**
 * A population start or a chain registration naming an instance identity longer than its deployment's bound (OD14):
 * the fan-out's stop reserve holds an identity of that bound at most (`stopRoom`).
 */
export const instanceIdentityBoundCode = "host.population.instanceIdentityBound";
/** A caller's chain configuration differs from the one its population's ingress runs with. */
export const configurationConflictCode = "host.population.configurationConflict";

/** A registered deployment, or a refused one (`summary` null), which still took its deploy ordinal. */
export interface RegistryEntry {
  readonly deploymentRequestId: string;
  readonly digest: string;
  readonly deploymentId: number;
  readonly answer: DeploymentAnswer;
  readonly key: string | null;
  readonly summary: Wire | null;
  /** The canonical bytes of its program's longest element identifier (`PopulationPort.identifierBytes`), 0 if refused. */
  readonly identifierBytes: number;
  /** Its program's instance identity bound (`PopulationPort.identityBytes`), 0 if refused. */
  readonly identityBytes: number;
}

/**
 * A deployment to register: its summary, the bytes of its longest identifier and its identity bound, or the refusal of
 * its admission.
 */
export type DeploymentCandidate =
  | { readonly summary: Wire; readonly identifierBytes: number; readonly identityBytes: number }
  | { readonly refused: string };

/** The candidate a program admission accepted registers as. */
export function deploymentCandidate<P, S, M>(port: PopulationPort<P, S, M>, program: P): DeploymentCandidate {
  return { summary: port.deploymentSummary(program), identifierBytes: port.identifierBytes(program), identityBytes: port.identityBytes(program) };
}

/** A registered deployment's ordinal, each key's version and its deploy time, the origin of its Timer starts. */
export type DeploymentAnswer =
  | { readonly deploymentId: number; readonly versions: readonly (readonly [string, number])[]; readonly deployedAtMs: number }
  | { readonly refused: string };

/** What one process chain registered: the addresses of its open waits at its publication `revision`. */
export interface ChainRegistration {
  readonly workflowId: string;
  readonly processInstanceId: string;
  readonly deploymentId: number;
  readonly revision: number;
  readonly addresses: readonly WaitAddressView[];
}

/** The Signals one committed input of a chain left, which the ingress reads from the chain when it reaches them. */
export interface EmitReference {
  readonly workflowId: string;
  readonly commandId: string;
  readonly count: number;
  readonly digest: string;
}

/**
 * `ticket` numbers accepted items, so each Update waits for its own answer; it is `null` once no Update waits, for an
 * emit always and for a command whose Update the ingress released when it continued as new.
 */
export type Queued =
  | { readonly kind: "command"; readonly ticket: number | null; readonly commandId: string; readonly commandKind: string; readonly command: JsonValue;
      readonly digest: string }
  | { readonly kind: "emit"; readonly ticket: null; readonly reference: EmitReference };

/**
 * A command's answer: its arrival ordinal, the ingress time it was taken at and its rendered resolution; `chain` is the
 * Workflow ID of the chain a Message delivery reached, which the resolution names only by occurrence.
 */
export interface CommandAnswer {
  readonly commandId: string;
  readonly ordinal: number;
  readonly atMs: number;
  readonly resolution: JsonValue;
  readonly chain: string | null;
}

export type Settled =
  | { readonly kind: "command"; readonly commandId: string; readonly digest: string; readonly answer: CommandAnswer }
  | { readonly kind: "emit"; readonly workflowId: string; readonly commandId: string; readonly entries: JsonValue };

export interface ConsumedTimer {
  readonly deploymentId: number;
  readonly startEvent: string;
  readonly dueMs: number;
}

/** How a finished fan-out answers: a delivery's cascade, a fan-out after its `prefix`, or an emitted hand-off. */
export type Finish =
  | { readonly kind: "committed"; readonly target: Wire; readonly chain: string }
  | { readonly kind: "fanOut"; readonly prefix: readonly Wire[] }
  | { readonly kind: "emit" };

export type Phase<M> =
  | { readonly kind: "intents" }
  | { readonly kind: "settleEmit"; readonly entries: JsonValue }
  | { readonly kind: "messageScan" }
  | { readonly kind: "messageStarts" }
  | { readonly kind: "messageDeliver"; readonly workflowId: string; readonly target: Wire; readonly channel: Wire }
  | { readonly kind: "broadcastScan" }
  | { readonly kind: "conditionsScan"; readonly deployments: readonly number[] }
  | { readonly kind: "rootStart"; readonly deploymentId: number; readonly startEvent: string; readonly instanceId: string;
      readonly request: Wire; readonly consumes: ConsumedTimer | null }
  | { readonly kind: "fanOut"; readonly machine: M; readonly budget: number; readonly finish: Finish; readonly answer: AnswerBytes;
      /** Spent by its answer's bytes: its stop is the host's (`fanOutCapacityCode`) whatever `budget` is. */
      readonly spent: boolean };


/** The item being run: its command decoded, its ordinal, the receivers' chains learned so far and its reach count. */
export interface InFlight<M> {
  readonly item: Queued;
  readonly ordinal: number;
  readonly atMs: number;
  readonly command: Wire | null;
  readonly view: CommandView | null;
  readonly phase: Phase<M>;
  /** The chain of each snapshot receiver not yet reached, by occurrence key; a reached receiver's route is dropped. */
  readonly routes: readonly (readonly [string, string])[];
  readonly reached: number;
}

/**
 * The ingress's state; `M` is the in-flight fan-out machine's form. The driver holds the binding's own value between
 * actions, so no action re-encodes the machine, whose recorded entries grow with every receiver; the ingress encodes it
 * only to continue as new (`carriedState`).
 */
export interface IngressState<M> {
  /** The ordinal of the last command taken, numbering commands in arrival order from 1. */
  readonly ordinal: number;
  /** The ordinal of the last deployment, refused ones included. */
  readonly deployments: number;
  readonly registry: readonly RegistryEntry[];
  /** The kernel's compact registry of the registered deployments (`PopulationPort.registerSummary`), `null` before the first. */
  readonly compact: Wire | null;
  readonly registrations: readonly ChainRegistration[];
  readonly ledger: readonly Settled[];
  readonly queue: readonly Queued[];
  /** The consumed Timer start occurrences of current deployments, as watermarks (`population-timers.ts`). */
  readonly timers: TimerLedger;
  readonly tickets: number;
  /**
   * Answers not yet read by the Update that waits for them, by ticket. Only a waiting Update's item has a ticket, so
   * there are never more than the queue's capacity and the item in flight.
   */
  readonly answers: readonly (readonly [number, JsonValue])[];
  readonly current: InFlight<M> | null;
}

export const emptyIngress: IngressState<never> = {
  ordinal: 0, deployments: 0, registry: [], compact: null, registrations: [], ledger: [], queue: [], timers: emptyTimerLedger, tickets: 0, answers: [], current: null,
};

/** What the driver needs answered: a read from or an input to one chain, a scan, or a start. */
export type Action =
  | { readonly kind: "readIntents"; readonly workflowId: string; readonly commandId: string }
  | { readonly kind: "settleEmit"; readonly workflowId: string; readonly commandId: string }
  | { readonly kind: "scanSignal"; readonly chains: readonly string[]; readonly deployments: readonly number[];
      readonly address: Wire; readonly variables: Wire; readonly emitter: string | null }
  | { readonly kind: "scanMessage"; readonly chains: readonly string[]; readonly publication: Wire }
  | { readonly kind: "scanMessageStarts"; readonly deployments: readonly number[]; readonly message: Wire }
  | { readonly kind: "scanConditionalStarts"; readonly deployments: readonly number[] }
  | { readonly kind: "deliver"; readonly workflowId: string; readonly deliveryId: string; readonly delivery: Wire }
  | { readonly kind: "start"; readonly deploymentId: number; readonly instanceId: string; readonly request: Wire };

/** One chain's answer to a Signal scan; `instanceId` null when the chain no longer exists. */
export interface ChainSignals {
  readonly workflowId: string;
  readonly instanceId: string | null;
  readonly receivers: readonly Wire[];
  readonly refusesVariables: boolean;
}

export interface DeploymentSignals {
  readonly deploymentId: number;
  readonly receivers: readonly Wire[];
  readonly refusesVariables: boolean;
}

/**
 * What reaching one receiver answered: its outcome, or that its chain no longer exists (`gone`), or, for a start, that
 * another chain hosts its instance identity (`identityInUse`).
 */
export type ReachAnswer = ReachOutcome | { readonly kind: "gone" } | { readonly kind: "identityInUse" };

export type Answer =
  | { readonly kind: "intents"; readonly instanceId: string | null; readonly intents: readonly Wire[] }
  | { readonly kind: "settled" }
  | { readonly kind: "signalScan"; readonly chains: readonly ChainSignals[]; readonly starts: readonly DeploymentSignals[] }
  | { readonly kind: "messageScan"; readonly chains: readonly { readonly workflowId: string; readonly scan: MessageScan }[] }
  | { readonly kind: "messageStarts"; readonly starts: readonly { readonly deploymentId: number; readonly candidates: readonly (readonly [string, Wire])[] }[] }
  /** Each deployment's root Conditional starts by public identifier, in the order the action named the deployments. */
  | { readonly kind: "conditionalStarts"; readonly starts: readonly { readonly deploymentId: number; readonly startEvents: readonly string[] }[] }
  | { readonly kind: "reached"; readonly outcome: ReachAnswer };

// Registry and registrations.

function compactOf<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): Wire {
  return state.compact ?? port.emptyRegistry;
}

function registeredEntry<M>(state: IngressState<M>, deploymentId: number): RegistryEntry | undefined {
  return state.registry.find((entry) => entry.deploymentId === deploymentId && entry.summary !== null);
}

/**
 * Register a deployment `candidate` (its kernel summary) under the caller's request identifier at `atMs`: the next deploy
 * ordinal and each key's version, or the kernel's refusal, which also takes its ordinal, as does a candidate admission
 * already refused (population contract §2.3). The same request again answers
 * as before. A registered deployment supersedes its key's earlier deployments, so their consumed Timer start
 * occurrences can never decide a verdict again and leave the ledger.
 */
export function registerDeployment<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>,
  deploymentRequestId: string, digest: string, candidate: DeploymentCandidate,
  atMs: number): readonly [IngressState<M>, DeploymentAnswer] {
  const known = state.registry.find((entry) => entry.deploymentRequestId === deploymentRequestId);
  if (known !== undefined) return [state, known.digest === digest ? known.answer : { refused: deploymentRequestConflictCode }];
  if (state.registry.length >= populationCapacity.deployments) return [state, { refused: deploymentCapacityCode }];
  const [next, answer] = withDeployment(port, state, deploymentRequestId, digest, candidate, atMs);
  const fitted = admittedAtRest(frame, next);
  return fitted === null ? [state, { refused: ingressContinuationCode }] : [fitted, answer];
}

/**
 * A deployment request evaluated again once its Workflow started under ordinal `started`, since the ingress took other
 * inputs meanwhile; `admits` is the rollover's own test (`rollingAdmits`). A request it no longer takes is refused and
 * still consumes `started`: that Workflow holds this program, and a later request under the ordinal would find it
 * (`USE_EXISTING`). The consumed ordinal grows the state at rest by at most one digit, which the item in flight absorbs
 * as it absorbs its own ordinal's (`restingIngressBytes`).
 */
export function startedDeployment<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>,
  deploymentRequestId: string, digest: string, candidate: DeploymentCandidate, atMs: number, started: number,
  admits: (candidate: IngressState<M>) => boolean): readonly [IngressState<M>, DeploymentAnswer] {
  const [next, answer] = registerDeployment(port, frame, state, deploymentRequestId, digest, candidate, atMs);
  if (next !== state && admits(next)) return [next, answer];
  const consumed = { ...state, deployments: started };
  return [admittedAtRest(frame, consumed) ?? consumed, { refused: ingressContinuationCode }];
}

function withDeployment<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, deploymentRequestId: string, digest: string,
  candidate: DeploymentCandidate, atMs: number): readonly [IngressState<M>, DeploymentAnswer] {
  const deploymentId = state.deployments + 1;
  const outcome = "refused" in candidate ? candidate : port.registerSummary(compactOf(port, state), deploymentId, candidate.summary, atMs);
  const base = { deploymentRequestId, digest, deploymentId };
  if ("refused" in outcome) {
    const answer = { refused: outcome.refused };
    return [{ ...state, deployments: deploymentId, registry: [...state.registry, { ...base, answer, key: null, summary: null, identifierBytes: 0, identityBytes: 0 }] }, answer];
  }
  const answer = { deploymentId, versions: outcome.versions, deployedAtMs: atMs };
  const superseded = new Set(state.registry.filter((entry) => entry.key === outcome.key).map((entry) => entry.deploymentId));
  return [{
    ...state,
    deployments: deploymentId,
    registry: [...state.registry, { ...base, answer, key: outcome.key, summary: outcome.summary,
      identifierBytes: "refused" in candidate ? 0 : candidate.identifierBytes, identityBytes: "refused" in candidate ? 0 : candidate.identityBytes }],
    compact: outcome.registry,
    timers: withoutDeployments(state.timers, superseded),
  }, answer];
}

/**
 * `state` with a chain's registration: a later or equal revision replaces the chain's, no addresses removes it, and a
 * chain beyond the capacity is refused with `registrationCapacity`, one the ingress could no longer carry with
 * `host.capacity.continuation`.
 */
export function register<M>(frame: IngressFrame, state: IngressState<M>, registration: ChainRegistration): readonly [IngressState<M>, string | null] {
  const held = state.registrations.find((entry) => entry.workflowId === registration.workflowId);
  if (held !== undefined && held.revision > registration.revision) return [state, null];
  const others = state.registrations.filter((entry) => entry.workflowId !== registration.workflowId);
  if (registration.addresses.length === 0) return [{ ...state, registrations: others }, null];
  if (held === undefined && others.length >= populationCapacity.registrations) return [state, registrationCapacityCode];
  if (utf8Bytes(registration.processInstanceId) > (registeredEntry(state, registration.deploymentId)?.identityBytes ?? 0)) {
    return [state, instanceIdentityBoundCode];
  }
  const next = { ...state, registrations: [...others, registration] };
  // A chain re-registers at every commit; one that does not grow cannot take the ingress past the bound.
  if (held !== undefined && canonicalBytes(registration) <= canonicalBytes(held)) return [next, null];
  const fitted = admittedAtRest(frame, next);
  return fitted === null ? [state, ingressContinuationCode] : [fitted, null];
}

// Queue and ledger.

/** An accepted command's state and the ticket its answer is kept under, or the code it was refused with. */
export type Enqueued<M> = { readonly state: IngressState<M>; readonly ticket: number } | { readonly refused: string };

/**
 * Accept a command for the queue, or refuse it before acceptance: a command beyond the stimulus bound, a full queue,
 * or one the ingress could no longer carry across Continue-As-New. While emitted hand-offs wait (`waiting`, see
 * `enqueueEmit`) every command is refused with `handOffsWaitingCode`: the room that frees is theirs first, in arrival
 * order.
 */
export function enqueueCommand<M>(frame: IngressFrame, state: IngressState<M>, commandId: string, commandKind: string, command: JsonValue,
  digest: string, waiting: readonly EmitReference[]): Enqueued<M> {
  const refusal = commandRefusal(state, command);
  if (refusal !== null) return { refused: refusal };
  if (waiting.length > 0) return { refused: handOffsWaitingCode };
  const ticket = state.tickets + 1;
  const fitted = admittedAtRest(frame,
    { ...state, tickets: ticket, queue: [...state.queue, { kind: "command", ticket, commandId, commandKind, command, digest }] });
  return fitted === null ? { refused: ingressContinuationCode } : { state: fitted, ticket };
}

/** The refusal a command meets before the ingress measures what it would carry: its own size, or a full queue. */
export function commandRefusal<M>(state: IngressState<M>, command: JsonValue): string | null {
  if (canonicalBytes(command) > chainCapacity.stimulusBytes) return capacityCode(CapacityBound.Stimulus);
  if (state.queue.filter((item) => item.kind === "command").length >= populationCapacity.queue) return queueFullCode;
  return null;
}

/** An emit the ingress accepted for its queue, or deferred: its chain keeps it and offers it again when woken. */
export type EmitOffer<M> = { readonly state: IngressState<M> } | { readonly deferred: true };

/**
 * Accept an emit under the same measure as a command (`admittedAtRest`), or defer it: an emit is a committed input's
 * hand-off, so it is never refused, but one the ingress could not carry with room for the answer in flight waits.
 * `waiting` are the hand-offs deferred before it, in arrival order; while any waits, every later emit waits behind it
 * and every later command is refused (`enqueueCommand`), so acceptance keeps arrival order and none takes the room the
 * first one waits for. One already queued, in flight or settled is accepted again without a second hand-off.
 */
export function enqueueEmit<M>(frame: IngressFrame, state: IngressState<M>, reference: EmitReference,
  waiting: readonly EmitReference[]): EmitOffer<M> {
  const current = state.current?.item;
  if (state.queue.some((item) => item.kind === "emit" && sameEmit(item.reference, reference)) ||
      (current !== undefined && current.kind === "emit" && sameEmit(current.reference, reference)) ||
      state.ledger.some((entry) => entry.kind === "emit" && sameEmit(entry, reference))) {
    return { state };
  }
  if (waiting.length > 0) return { deferred: true };
  const fitted = queuedEmit(frame, state, reference);
  return fitted === null ? { deferred: true } : { state: fitted };
}

/** Whether two emits are the hand-off of one committed input. */
export function sameEmit(one: Pick<EmitReference, "workflowId" | "commandId">, other: Pick<EmitReference, "workflowId" | "commandId">): boolean {
  return one.workflowId === other.workflowId && one.commandId === other.commandId;
}

function queuedEmit<M>(frame: IngressFrame, state: IngressState<M>, reference: EmitReference): IngressState<M> | null {
  return admittedAtRest(frame, { ...state, tickets: state.tickets + 1, queue: [...state.queue, { kind: "emit", ticket: null, reference }] });
}

/**
 * The waiting hand-offs the ingress can hold now, accepted in arrival order until the first that does not fit, which
 * holds back the rest: the ingress with them queued, those `taken`, and those still `waiting`.
 */
export function admitWaiting<M>(frame: IngressFrame, state: IngressState<M>, waiting: readonly EmitReference[]):
  { readonly state: IngressState<M>; readonly taken: readonly EmitReference[]; readonly waiting: readonly EmitReference[] } {
  let admitted = state;
  let count = 0;
  for (const reference of waiting) {
    const fitted = queuedEmit(frame, admitted, reference);
    if (fitted === null) break;
    admitted = fitted;
    count += 1;
  }
  return { state: admitted, taken: waiting.slice(0, count), waiting: waiting.slice(count) };
}

/** The answer a registered or refused deployment request received, `null` for a request never registered. */
export function deploymentOf<M>(state: IngressState<M>, deploymentRequestId: string): DeploymentAnswer | null {
  return state.registry.find((entry) => entry.deploymentRequestId === deploymentRequestId)?.answer ?? null;
}

/** The deploy ordinals of the registered deployments, in deploy order; a refused request holds an ordinal but no deployment. */
export function registeredDeploymentIds<M>(state: IngressState<M>): readonly number[] {
  return state.registry.flatMap((entry) => entry.summary === null ? [] : [entry.deploymentId]);
}

/**
 * The refusal of a caller whose chain configuration differs from the one the ingress was started with: the chains the
 * ingress starts never run under a configuration their caller did not give.
 */
export function configurationConflict(held: HostConfig, requested: HostConfig): string | null {
  return canonicalJson(held) === canonicalJson(requested) ? null : configurationConflictCode;
}

/** The answer of `ticket` once settled, and the state without it. */
export function takeAnswer<M>(state: IngressState<M>, ticket: number): readonly [IngressState<M>, JsonValue] | null {
  const found = state.answers.find(([held]) => held === ticket);
  if (found === undefined) return null;
  return [{ ...state, answers: state.answers.filter(([held]) => held !== ticket) }, found[1]];
}

/** The recorded answer of a command, `pending` while it is queued or in flight, `unknown` otherwise. */
export function populationResult<M>(state: IngressState<M>, commandId: string): JsonValue {
  const settled = state.ledger.find((entry) => entry.kind === "command" && entry.commandId === commandId);
  if (settled !== undefined && settled.kind === "command") return { kind: "settled", answer: settled.answer as unknown as JsonValue };
  const waiting = [...state.queue, ...(state.current === null ? [] : [state.current.item])];
  return waiting.some((item) => item.kind === "command" && item.commandId === commandId) ? { kind: "pending" } : { kind: "unknown" };
}

/** Settle the item in flight; a command's Update waits for `answer` under its ticket, an emit's never does. */
function settle<M>(state: IngressState<M>, entry: Settled, ticket: number | null, answer: JsonValue): IngressState<M> {
  const answers = ticket === null ? state.answers : [...state.answers, [ticket, answer] as const];
  return { ...state, current: null, ledger: [...state.ledger, entry].slice(-populationCapacity.ledger), answers };
}

// The driver.

/** The failure a start receiver records when its start did not commit: the kernel's, or the host's refusal. */
function startFailure<P, S, M>(port: PopulationPort<P, S, M>, outcome: Exclude<ReachAnswer, { readonly kind: "committed" | "passed" }>): Wire {
  switch (outcome.kind) {
    case "failed": return outcome.failure;
    case "gone":
    case "skipped": return port.hostRefusal(chainGoneCode);
    case "identityInUse": return port.hostRefusal(instanceIdentityInUseCode);
  }
}

/** The failure a population start of `instanceId` records when the identity is past its deployment's bound, else null. */
function identityFailure<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, deploymentId: number, instanceId: string): Wire | null {
  return utf8Bytes(instanceId) > (registeredEntry(state, deploymentId)?.identityBytes ?? 0)
    ? port.capacityFailure(instanceIdentityBoundCode) : null;
}

function inFlight<M>(state: IngressState<M>): InFlight<M> {
  if (state.current === null) throw new TypeError("no population item is in flight");
  return state.current;
}

function withPhase<M>(state: IngressState<M>, phase: Phase<M>, extra: Partial<Pick<InFlight<M>, "routes" | "reached">> = {}): IngressState<M> {
  return { ...state, current: { ...inFlight(state), ...extra, phase } };
}

/** An occurrence's key, its role only when it names one, so an instance's key keeps its bytes. */
function occurrenceKey(occurrence: OccurrenceId): string {
  return canonicalJson([
    occurrence.processInstanceId, occurrence.elementId, occurrence.activation, ...(occurrence.role === undefined ? [] : [occurrence.role]),
  ]);
}

/** Settle the command in flight with `parts`; `chain` is the chain a Message delivery reached. */
function resolve<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, parts: ResolutionParts, chain: string | null = null): IngressState<M> {
  const current = inFlight(state);
  if (current.item.kind !== "command" || current.view === null) throw new TypeError("only a command resolves");
  const answer: CommandAnswer = {
    commandId: current.view.commandId, ordinal: current.ordinal, atMs: current.atMs, resolution: port.renderResolution(parts), chain,
  };
  return settle(state, { kind: "command", commandId: answer.commandId, digest: current.item.digest, answer }, current.item.ticket,
    answer as unknown as JsonValue);
}

function rejected<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, code: string): IngressState<M> {
  return resolve(port, state, { kind: "rejected", code });
}

/** The deployments a selector names: one, none (`definition-not-deployed`) or, without one, every current deployment. */
function scope<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, selector: SelectorView | null): readonly number[] | null {
  const current = port.currentDeployments(compactOf(port, state));
  if (selector === null) return current;
  if ("deploymentId" in selector) return registeredEntry(state, selector.deploymentId) === undefined ? null : [selector.deploymentId];
  const named = current.filter((deploymentId) => registeredEntry(state, deploymentId)?.key === selector.processKey);
  return named.length === 0 ? null : named;
}

/** Take the next queued item at `atMs`: a command takes the next ordinal, and a repeated one answers from the ledger. */
function take<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>, atMs: number): IngressState<M> {
  const [item, ...queue] = state.queue;
  if (item === undefined) return state;
  const base = { ...state, queue };
  if (item.kind === "emit") {
    return { ...base, current: { item, ordinal: 0, atMs, command: null, view: null, phase: { kind: "intents" }, routes: [], reached: 0 } };
  }
  const { view, command } = port.decodeCommand(item.commandKind, item.command);
  const ordinal = state.ordinal + 1;
  const started = { ...base, ordinal, current: { item, ordinal, atMs, command, view, phase: { kind: "messageScan" } as Phase<M>, routes: [], reached: 0 } };
  const recorded = state.ledger.find((entry) => entry.kind === "command" && entry.commandId === view.commandId);
  if (recorded !== undefined && recorded.kind === "command") {
    // A repeated command answers its recorded resolution and changes nothing (population contract §7).
    if (recorded.digest !== item.digest) return rejected(port, started, "command-content-mismatch");
    const answer = { ...recorded.answer, ordinal, atMs };
    return settle(started, { kind: "command", commandId: view.commandId, digest: item.digest, answer }, item.ticket, answer as unknown as JsonValue);
  }
  switch (view.kind) {
    case "publish": {
      const refusal = port.publicationRefusal(compactOf(port, state), command);
      if (refusal !== null) return resolve(port, started, refusal);
      if (scope(port, state, view.definition) === null) return rejected(port, started, "definition-not-deployed");
      return withPhase(started, view.executions ? { kind: "messageScan" } : { kind: "messageStarts" });
    }
    case "broadcast":
      return withPhase(started, { kind: "broadcastScan" });
    case "evaluateConditions": {
      const deployments = scope(port, state, view.definition);
      if (deployments === null) return rejected(port, started, "definition-not-deployed");
      return withPhase(started, { kind: "conditionsScan", deployments });
    }
    case "timerStart": {
      const consumed = timerConsumed(state.timers, view.deploymentId, view.startEvent, view.dueMs);
      const refusal = port.timerStartCheck(compactOf(port, state), registeredEntry(state, view.deploymentId)?.summary ?? null,
        view.startEvent, view.dueMs, atMs, consumed);
      if (refusal !== null) return rejected(port, started, refusal);
      const consumes = { deploymentId: view.deploymentId, startEvent: view.startEvent, dueMs: view.dueMs };
      const timers = consumedLedger(port, state, consumes);
      if (timerLedgerEntries(timers) > populationCapacity.timerOccurrences) return rejected(port, started, timerLedgerCapacityCode);
      if (admittedAtRest(frame, { ...started, timers }) === null) {
        return rejected(port, started, ingressContinuationCode);
      }
      const instanceId = port.timerInstanceId(view.deploymentId, view.startEvent, view.dueMs);
      const refusedIdentity = identityFailure(port, state, view.deploymentId, instanceId);
      if (refusedIdentity !== null) {
        return resolve(port, started, { kind: "fanOut", entries: [port.failedEntry(port.startReceiver(view.deploymentId, view.startEvent), refusedIdentity)] });
      }
      return withPhase(started, {
        kind: "rootStart", deploymentId: view.deploymentId, startEvent: view.startEvent, instanceId,
        request: port.timerStartRequest(instanceId, view.startEvent),
        consumes,
      });
    }
  }
}

/** The Timer start ledger once `occurrence` is consumed, its start's due instants read from its deployment's summary. */
function consumedLedger<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, occurrence: ConsumedTimer): TimerLedger {
  const summary = registeredEntry(state, occurrence.deploymentId)?.summary ?? null;
  const next: NextOccurrence = (afterMs) => summary === null ? null : port.nextTimerOccurrence(summary, occurrence.startEvent, afterMs);
  return consumeTimer(state.timers, occurrence.deploymentId, occurrence.startEvent, occurrence.dueMs, next);
}

function signalChains<M>(state: IngressState<M>, address: JsonValue): string[] {
  const key = canonicalJson(address);
  return state.registrations.filter((entry) => entry.addresses.some((held) => held.signal !== undefined && canonicalJson(held.signal) === key))
    .map((entry) => entry.workflowId);
}

function messageChains<M>(state: IngressState<M>, view: Extract<CommandView, { kind: "publish" }>, deployments: readonly number[] | null): string[] {
  const channel = view.channel === null ? null : canonicalJson(view.channel);
  return state.registrations.filter((entry) => (deployments === null || deployments.includes(entry.deploymentId)) &&
    entry.addresses.some((held) => held.message !== undefined &&
      (channel === null ? held.message.name === view.name : canonicalJson(held.message.channel) === channel)))
    .map((entry) => entry.workflowId);
}

function deliveryId<M>(current: InFlight<M>): string {
  const item = current.item;
  const owner = item.kind === "command" ? ["command", current.view?.commandId ?? ""] : ["emit", item.reference.workflowId, item.reference.commandId];
  return canonicalJson(["populationDelivery", ...owner, current.reached]);
}

function commandIdOfFlight<M>(current: InFlight<M>): string {
  return current.item.kind === "emit" ? current.item.reference.commandId : current.view?.commandId ?? "";
}

/** The action a fan-out needs next, or the finished item; `limit` is the most its answer may grow the ingress. */
function fanOutAction<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, limit: number): readonly [IngressState<M>, Action | null] {
  const current = inFlight(state);
  const phase = current.phase;
  if (phase.kind !== "fanOut") throw new TypeError("not fanning out");
  const next = port.fanOutNext(phase.machine);
  switch (next.kind) {
    case "done": {
      const entries = port.hostCapacityEntries(next.entries, next.stopped, phase.spent ? 0 : phase.budget);
      const finish = phase.finish;
      switch (finish.kind) {
        case "committed": return [resolve(port, state, { kind: "committed", target: finish.target, cascade: entries }, finish.chain), null];
        case "fanOut": return [resolve(port, state, { kind: "fanOut", entries: [...finish.prefix, ...entries] }), null];
        case "emit": {
          const rendered = port.renderEntries(entries);
          return [withPhase(state, { kind: "settleEmit", entries: rendered }), null];
        }
      }
      throw new TypeError("unknown fan-out finish");
    }
    case "snapshot":
      return [state, {
        kind: "scanSignal", chains: signalChains(state, next.address), deployments: port.currentDeployments(compactOf(port, state)),
        address: port.emissionAddress(next.emission), variables: port.emissionVariables(next.emission), emitter: next.emitter,
      }];
    case "reach": {
      const view = next.view;
      if (view.kind === "occurrence") {
        const workflowId = current.routes.find(([key]) => key === occurrenceKey(view.occurrence))?.[1];
        if (workflowId === undefined) {
          const target = port.skippedEntry(port.receiverTarget(next.receiver));
          if (!roomFor(port, state, phase, entryBytes(port, target), limit)) return [withPhase(state, spent(port, phase)), null];
          return [withPhase(state, recorded(port, phase, target, [], "")), null];
        }
        if (next.emission === null) throw new TypeError("an occurrence is reached only by a Signal");
        // Reached only with room for the entry it commits with; one that fails commits nothing (`answered`).
        const delivered = port.deliveredEntry(port.receiverTarget(next.receiver));
        if (!roomFor(port, state, phase, entryBytes(port, delivered), limit)) return [withPhase(state, spent(port, phase)), null];
        return [state, { kind: "deliver", workflowId, deliveryId: deliveryId(current),
          delivery: port.signalDelivery(next.emission, port.receiverTarget(next.receiver)) }];
      }
      const instanceId = next.emission === null
        ? port.startedInstanceId(commandIdOfFlight(current), view.deploymentId, view.startEvent)
        : port.emissionStartedId(next.emission, commandIdOfFlight(current), view.deploymentId, view.startEvent);
      const summary = registeredEntry(state, view.deploymentId)?.summary;
      if (summary === undefined || summary === null) throw new TypeError(`deployment ${String(view.deploymentId)} is not registered`);
      // A start past the identity bound is never made: its failure is recorded as the start's would be.
      const refusedIdentity = identityFailure(port, state, view.deploymentId, instanceId);
      const entry = refusedIdentity === null
        ? port.startedEntry(summary, instanceId, view.startEvent) : port.failedEntry(next.receiver, refusedIdentity);
      if (!roomFor(port, state, phase, entryBytes(port, entry), limit)) return [withPhase(state, spent(port, phase)), null];
      if (refusedIdentity !== null) return [withPhase(state, recorded(port, phase, entry, [], "")), null];
      if (next.emission === null) {
        if (current.command === null) throw new TypeError("a start the command names needs its command");
        return [state, { kind: "start", deploymentId: view.deploymentId, instanceId, request: port.conditionStart(current.command, instanceId, view.startEvent) }];
      }
      return [state, { kind: "start", deploymentId: view.deploymentId, instanceId, request: port.signalStart(next.emission, instanceId, view.startEvent) }];
    }
  }
}

/**
 * Run every step that needs no answer, taking queued items at `atMs`; the action the item in flight needs next, if any.
 * Each item that settles is fitted on its own (`settledFit`).
 */
export function advance<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, initial: IngressState<M>,
  atMs: number): readonly [IngressState<M>, Action | null] {
  let state = initial;
  for (;;) {
    if (state.current === null) {
      if (state.queue.length === 0) return [state, null];
      state = settledFit(frame, state, take(port, frame, state, atMs));
      continue;
    }
    const current = state.current;
    const phase = current.phase;
    const view = current.view;
    switch (phase.kind) {
      case "intents": {
        if (current.item.kind !== "emit") throw new TypeError("only an emit reads intents");
        return [state, { kind: "readIntents", workflowId: current.item.reference.workflowId, commandId: current.item.reference.commandId }];
      }
      case "settleEmit": {
        if (current.item.kind !== "emit") throw new TypeError("only an emit settles");
        return [state, { kind: "settleEmit", workflowId: current.item.reference.workflowId, commandId: current.item.reference.commandId }];
      }
      case "messageScan": {
        if (view?.kind !== "publish" || current.command === null) throw new TypeError("not a publication");
        return [state, { kind: "scanMessage", chains: messageChains(state, view, scopeOf(port, state, view)), publication: port.publication(current.command) }];
      }
      case "messageStarts": {
        if (view?.kind !== "publish" || current.command === null) throw new TypeError("not a publication");
        return [state, { kind: "scanMessageStarts", deployments: scope(port, state, view.definition) ?? [], message: port.messageAddress(current.command) }];
      }
      case "messageDeliver":
        if (current.command === null) throw new TypeError("not a publication");
        return [state, { kind: "deliver", workflowId: phase.workflowId, deliveryId: deliveryId(current),
          delivery: port.messageDelivery(current.command, phase.target, phase.channel) }];
      case "broadcastScan": {
        if (view?.kind !== "broadcast" || current.command === null) throw new TypeError("not a broadcast");
        return [state, { kind: "scanSignal", chains: signalChains(state, view.address), deployments: port.currentDeployments(compactOf(port, state)),
          address: port.emissionAddress(port.broadcastEmission(current.command)),
          variables: port.emissionVariables(port.broadcastEmission(current.command)), emitter: null }];
      }
      case "conditionsScan":
        return [state, { kind: "scanConditionalStarts", deployments: phase.deployments }];
      case "rootStart":
        return [state, { kind: "start", deploymentId: phase.deploymentId, instanceId: phase.instanceId, request: phase.request }];
      case "fanOut": {
        const [next, action] = fanOutAction(port, state, answerReserve(frame));
        if (action !== null) return [next, action];
        state = settledFit(frame, state, next);
        continue;
      }
    }
  }
}

/**
 * `after` once the one item settled since `before` grew the ledger, which then yields its oldest entries to the
 * continuation bound, the new entry kept; measured once an item, so a driver step measures nothing else. It cannot fail
 * for a state built from admitted inputs: every admission, emitted hand-offs included (`enqueueEmit`), keeps the resting
 * ingress, its item in flight counted as queued, within the bound less the answer reserve, and the fan-out stops an
 * answer within that reserve, so the settled entry fits once the older ledger entries yield. Fitting each item on its own
 * keeps that true when one driver step settles several, as a run of repeated commands does. It stays the guard of that
 * invariant: an ingress still beyond the bound with only the new answer left fails closed (`IngressCapacityExceeded`)
 * rather than run on.
 */
function settledFit<M>(frame: IngressFrame, before: IngressState<M>, after: IngressState<M>): IngressState<M> {
  if (after.ledger === before.ledger) return after;
  const earlier = new Set(before.ledger);
  const fitted = fittedAtRest(frame, after, after.ledger.filter((entry) => !earlier.has(entry)).length);
  if (fitted === null) throw new IngressCapacityExceeded();
  return fitted;
}

function scopeOf<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, view: Extract<CommandView, { kind: "publish" }>): readonly number[] | null {
  return view.definition === null ? null : scope(port, state, view.definition);
}

/** The receivers a Signal scan found, each chain's own routed to it, linearized by the kernel. */
function signalSnapshot<P, S, M>(port: PopulationPort<P, S, M>, current: InFlight<M>, answer: Extract<Answer, { kind: "signalScan" }>):
  readonly [readonly Wire[], readonly (readonly [string, string])[]] {
  const live = answer.chains.flatMap((chain) => chain.instanceId === null ? [] : [{ ...chain, instanceId: chain.instanceId }]);
  const routes = live.flatMap((chain) => chain.receivers.map((ref) => {
    const view = port.receiverView(port.occurrenceReceiver(ref));
    if (view.kind !== "occurrence") throw new TypeError("a chain answered a start");
    return [occurrenceKey(view.occurrence), chain.workflowId] as const;
  }));
  const snapshot = port.linearize(live.map((chain) => [chain.instanceId, chain.receivers] as const),
    answer.starts.map((start) => [start.deploymentId, start.receivers] as const));
  return [snapshot, [...current.routes, ...routes]];
}

/**
 * Record `answer` to the action the item in flight needed; `receivers` is the most receivers one command may reach, the
 * host's capacity (`populationCapacity.receivers`) on Temporal. Fits the item it settles as `advance` does.
 */
export function answer<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>, given: Answer,
  receivers: number): IngressState<M> {
  return settledFit(frame, state, answered(port, state, given, receivers, answerReserve(frame)));
}

function answered<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, given: Answer, receivers: number,
  limit: number): IngressState<M> {
  const current = inFlight(state);
  const phase = current.phase;
  const view = current.view;
  const capacity = receivers;
  switch (phase.kind) {
    case "intents": {
      if (given.kind !== "intents" || current.item.kind !== "emit") break;
      const machine = port.cascadeBegin(current.item.reference.commandId, given.instanceId ?? "", given.instanceId === null ? [] : given.intents, capacity);
      return withPhase(state, fanningOut(port, current, machine, capacity, { kind: "emit" }));
    }
    case "settleEmit": {
      if (given.kind !== "settled" || current.item.kind !== "emit") break;
      const { workflowId, commandId } = current.item.reference;
      return settle(state, { kind: "emit", workflowId, commandId, entries: phase.entries }, null, phase.entries);
    }
    case "messageScan": {
      if (given.kind !== "messageScan" || view?.kind !== "publish") break;
      // A reached wait's refusal is the command's, whatever the other chains reach, and the least code wins whatever the
      // registrations' order (`Population.publish`, `leastRefusal`).
      const refused = leastRefusal(
        given.chains.flatMap((chain) => chain.scan.kind === "refused" ? [chain.scan.refusal] : []), (refusal) => refusal.code);
      if (refused !== null) return resolve(port, state, refused);
      const matches = given.chains.flatMap((chain) => chain.scan.kind === "receivers"
        ? chain.scan.receivers.map(([target, channel]) => ({ workflowId: chain.workflowId, target, channel })) : []);
      if (matches.length > 1) return resolve(port, state, { kind: "ambiguous" });
      const [only] = matches;
      if (only !== undefined) return withPhase(state, { kind: "messageDeliver", ...only });
      return view.starts ? withPhase(state, { kind: "messageStarts" }) : resolve(port, state, { kind: "noMatch" });
    }
    case "messageStarts": {
      if (given.kind !== "messageStarts" || current.command === null) break;
      const candidates = given.starts.flatMap((start) => start.candidates.map(([startEvent, channel]) => ({ deploymentId: start.deploymentId, startEvent, channel })));
      if (candidates.length > 1) return resolve(port, state, { kind: "ambiguous" });
      const [only] = candidates;
      if (only === undefined) return resolve(port, state, { kind: "noMatch" });
      const summary = registeredEntry(state, only.deploymentId)?.summary;
      if (summary === undefined || summary === null) throw new TypeError(`deployment ${String(only.deploymentId)} is not registered`);
      const refusal = port.startRefusal(summary, current.command);
      if (refusal !== null) return resolve(port, state, refusal);
      const instanceId = port.startedInstanceId(commandIdOfFlight(current), only.deploymentId, only.startEvent);
      const refusedIdentity = identityFailure(port, state, only.deploymentId, instanceId);
      if (refusedIdentity !== null) {
        return resolve(port, state, { kind: "fanOut", entries: [port.failedEntry(port.startReceiver(only.deploymentId, only.startEvent), refusedIdentity)] });
      }
      return withPhase(state, { kind: "rootStart", deploymentId: only.deploymentId, startEvent: only.startEvent, instanceId,
        request: port.messageStart(current.command, instanceId, only.startEvent, only.channel), consumes: null });
    }
    case "messageDeliver": {
      if (given.kind !== "reached") break;
      const outcome = given.outcome;
      const reached = current.reached + 1;
      switch (outcome.kind) {
        case "committed":
          return withPhase(state, fanningOut(port, current, port.cascadeBegin(commandIdOfFlight(current), outcome.instanceId, outcome.intents, capacity),
            capacity, { kind: "committed", target: phase.target, chain: phase.workflowId }), { reached });
        case "failed":
          return resolve(port, state, { kind: "failed", target: phase.target, failure: outcome.failure }, phase.workflowId);
        case "skipped":
        case "gone":
          return resolve(port, state, { kind: "failed", target: phase.target, failure: port.hostRefusal(chainGoneCode) }, phase.workflowId);
        case "passed":
        case "identityInUse":
          break;
      }
      break;
    }
    case "broadcastScan": {
      if (given.kind !== "signalScan" || view?.kind !== "broadcast" || current.command === null) break;
      const reachedRefusing = [...given.chains.filter((chain) => chain.instanceId !== null), ...given.starts]
        .some((reached) => reached.receivers.length > 0 && reached.refusesVariables);
      if (view.hasVariables && reachedRefusing) return rejected(port, state, "broadcast-variables-not-admitted");
      const [snapshot, routes] = signalSnapshot(port, current, given);
      const machine = port.broadcastBegin(current.command, snapshot, capacity);
      if (machine === null) return rejected(port, state, "discovery-order-mismatch");
      if (snapshot.length > capacity) return rejected(port, state, fanOutCapacityCode);
      const fanning = fanningOut(port, current, machine, capacity, { kind: "fanOut", prefix: [] });
      if (!stoppable(port, state, fanning, limit)) return rejected(port, state, fanOutCapacityCode);
      return withPhase(state, fanning, { routes });
    }
    case "conditionsScan": {
      if (given.kind !== "conditionalStarts" || current.command === null) break;
      const starts = given.starts.flatMap((deployment) =>
        deployment.startEvents.map((startEvent) => port.startReceiver(deployment.deploymentId, startEvent)));
      if (starts.length === 0) return rejected(port, state, "no-conditional-start");
      const machine = port.conditionsBegin(current.command, starts, capacity);
      if (machine === null) return rejected(port, state, "discovery-order-mismatch");
      if (starts.length > capacity) return rejected(port, state, fanOutCapacityCode);
      const fanning = fanningOut(port, current, machine, capacity, { kind: "fanOut", prefix: [] });
      if (!stoppable(port, state, fanning, limit)) return rejected(port, state, fanOutCapacityCode);
      return withPhase(state, fanning);
    }
    case "rootStart": {
      if (given.kind !== "reached") break;
      const summary = registeredEntry(state, phase.deploymentId)?.summary;
      if (summary === undefined || summary === null) throw new TypeError(`deployment ${String(phase.deploymentId)} is not registered`);
      const receiver = port.startReceiver(phase.deploymentId, phase.startEvent);
      const outcome = given.outcome;
      if (outcome.kind !== "committed") {
        if (outcome.kind === "passed") throw new TypeError("only a Conditional start passes");
        const failure = startFailure(port, outcome);
        return resolve(port, state, { kind: "fanOut", entries: [port.failedEntry(receiver, failure)] });
      }
      const entry = port.startedEntry(summary, phase.instanceId, phase.startEvent);
      const timers = phase.consumes === null ? state.timers : consumedLedger(port, state, phase.consumes);
      // The started entry is a receiver the bound counts (`Kernel.Population.Signals.cascadeCommitted`).
      const budget = capacity - 1;
      return withPhase({ ...state, timers }, fanningOut(port, current, port.cascadeBegin(commandIdOfFlight(current), outcome.instanceId,
        outcome.intents, budget), budget, { kind: "fanOut", prefix: [entry] }), { reached: current.reached + 1 });
    }
    case "fanOut": {
      const next = port.fanOutNext(phase.machine);
      if (next.kind === "snapshot" && given.kind === "signalScan") {
        const [snapshot, routes] = signalSnapshot(port, current, given);
        return withPhase(state, { ...phase, machine: port.fanOutSnapshot(phase.machine, snapshot) }, { routes });
      }
      if (next.kind !== "reach" || given.kind !== "reached") break;
      const outcome = given.outcome;
      const reached = current.reached + 1;
      // A receiver that committed was reached only with room for its entry (`fanOutAction`); one that did not commits
      // nothing, so when its entry leaves no room the fan-out stops at it instead.
      const unless = (entry: Wire): Phase<M> | null => roomFor(port, state, phase, entryBytes(port, entry), limit) ? null : spent(port, phase);
      const record = (entry: Wire, intents: readonly Wire[], emitter: string): IngressState<M> =>
        withPhase(state, recorded(port, phase, entry, intents, emitter), { reached });
      const uncommitted = (entry: Wire, extra: Partial<Pick<InFlight<M>, "routes">> = {}): IngressState<M> =>
        withPhase(state, unless(entry) ?? recorded(port, phase, entry, [], ""), { reached, ...extra });
      if (next.view.kind === "occurrence") {
        const target = port.receiverTarget(next.receiver);
        const key = occurrenceKey(next.view.occurrence);
        const at = current.routes.findIndex(([held]) => held === key);
        const routes = at < 0 ? current.routes : [...current.routes.slice(0, at), ...current.routes.slice(at + 1)];
        switch (outcome.kind) {
          case "committed":
            return withPhase(state, recorded(port, phase, port.deliveredEntry(target), outcome.intents, outcome.instanceId), { reached, routes });
          case "failed": return uncommitted(port.failedEntry(next.receiver, outcome.failure), { routes });
          case "skipped":
          case "gone": return uncommitted(port.skippedEntry(target), { routes });
          case "passed":
          case "identityInUse": break;
        }
        break;
      }
      if (outcome.kind === "passed") return withPhase(state, { ...phase, machine: port.fanOutPass(phase.machine) }, { reached });
      const summary = registeredEntry(state, next.view.deploymentId)?.summary;
      if (summary === undefined || summary === null) throw new TypeError(`deployment ${String(next.view.deploymentId)} is not registered`);
      const instanceId = next.emission === null
        ? port.startedInstanceId(commandIdOfFlight(current), next.view.deploymentId, next.view.startEvent)
        : port.emissionStartedId(next.emission, commandIdOfFlight(current), next.view.deploymentId, next.view.startEvent);
      if (outcome.kind === "committed") {
        return record(port.startedEntry(summary, instanceId, next.view.startEvent), outcome.intents, outcome.instanceId);
      }
      return uncommitted(port.failedEntry(next.receiver, startFailure(port, outcome)));
    }
  }
  throw new TypeError(`answer ${given.kind} does not fit the ${phase.kind} step`);
}
