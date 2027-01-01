/**
 * The population ingress's pure decisions ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * its deployment ordinals and the compact registry's readings, whose key and name records the key shards hold
 * (`population-keys.ts`), the count of chain registrations its registry shards hold (`population-registry.ts`), its
 * command ledger and queue, consumed Timer start occurrences, and the driver that runs one command or emitted hand-off
 * at a time as a serialized fan-out. Every deployment's summary lives in its
 * deployment Workflow and a request's answer in a registry shard, so the ingress grows with neither.
 *
 * The driver is a state machine over plain JSON, except the in-flight fan-out machine, which stays the binding's value
 * between actions (`IngressState`): `advance` takes the next queued item and runs every step that needs no
 * answer from outside, until it names the one `Action` it needs answered or has nothing to do; `answer` records what the
 * action returned. A Workflow performs each action through Activities, an in-process host directly, and both carry the
 * same state across Continue-As-New. Every match, order, budget, identity and verdict is a call of the kernel's
 * population layer through `PopulationPort`; the driver only routes the receivers it is given to the chains and
 * deployments that hold them. What the ingress takes of a deployment request or a chain registration is decided in
 * `population-registration.ts`.
 */
import { leastScanRefusal } from "@bpmn-lean/kernel";

import { canonicalJson } from "./canonical-json.js";
import { soughtMessage, type SoughtMessage, type ToldMessage } from "./unanswered-messages.js";
import { CapacityBound, oversized, utf8Bytes } from "./capacity.js";
import type { HostConfig } from "./host-contract.js";
import { IngressCapacityExceeded, admittedAtRest, answerRoom, committedEntry, fittedAtRest, ingressContinuationCode, startIdentity, type IngressFrame } from "./population-carry.js";
import { deploymentLostCode, lacksDeployment, lostDeploymentsOf, lostTimerRefusal, type AskedDeployments, type LostDeployments } from "./population-lost.js";
import { entryBytes, fanningOut, recorded, roomFor, snapshotTaken, spent, stoppable, type AnswerBytes } from "./population-answer.js";
import type { ClosingAnswer, ThrownSignal } from "./population-closing.js";
import type { RegistryAsk, RegistryRecords } from "./population-keys.js";
import type { OwedEmit } from "./population-contract.js";
import { firstHeld, firstSettled, heldCommand, lookedUpRecord, repeated, type CommandRecord, type SettledCommand, type Unrecorded } from "./population-record.js";
import type { ShardCount } from "./population-registration.js";
import { noShards, shardLostCode, type OpenShards } from "./population-shards.js";
import { receiverUnansweredCode, type AskedInstances } from "./population-silent.js";
import type { RegistryLookup } from "./population-registry.js";
import { scanReceivers, unpackScanAnswer } from "./population-scan.js";
import { noNotices, withCutSignals, withFailedSignal, type SignalNotices } from "./signal-notices.js";
import {
  OccurrenceStanding, consumeTimer, emptyTimerLedger, occurrenceStanding, timerGapsPerStart, timerLedgerEntries, type NextOccurrence, type TimerLedger,
} from "./population-timers.js";
import type {
  CommandView, FanOutStep, JsonValue, MessageScan, OccurrenceId, PopulationPort, ReachOutcome, ResolutionParts,
  KeyRecord, SelectorView, Wire,
} from "./port.js";

/** Host restrictions of the ingress, each refused with a stable code, never a meaning of the construct. */
export const populationCapacity = {
  receivers: 1_000,
  registrations: 8_192,
  /**
   * The address keys the registrations hold together, eight a chain at the registration count: a chain holds a key per
   * distinct address of its open waits, which its state row bounds, about 414 in the cheapest wait measured (633 bytes of
   * its 256 KiB state, 2026-12-09; a measurement that explains this figure, not a bound), so this, not the chain count,
   * bounds what the registry shards hold (`registryCapacity.shards`).
   */
  addressKeys: 65_536,
  deployments: 4_096,
  ledger: 1_024,
  queue: 256,
  /**
   * The commands whose Update waits for its answer at once; every further one answers `pending` as soon as it is queued,
   * and its client reads the answer from `populationResult`. Temporal holds at most ten unfinished Updates in one
   * Workflow execution and refuses the next, and a waiting command ends only with the fan-outs before it, each of which
   * may wait for a chain's registration at this ingress; so waiting commands leave six of the ten to the Updates that
   * wait on no fan-out. Four, a choice and not a measurement, spares the few callers of an ordinary population the poll.
   */
  commandsWaiting: 4,
  /**
   * The most deployments whose programs are judged at once, each holding one of the ingress's places for as long as its
   * check takes. A further one is turned away as by a Run that is ending, and its client asks again for over 40 s
   * (`nextRunAttempts`), then tells its caller. Two are admitted at once at most (`admission-service.ts`).
   */
  deploymentsJudged: 2,
  /**
   * How long an answer no Update returned stays readable by a Query at least, though the ledger yields it and the Run ends
   * (`unreadUntil`), at most 5 s and the Query's own time lying between two of its client's reads (`PopulationClient`).
   */
  answerUnreadMs: 30_000,
  /** The entries of the Timer start ledger: one per start that fired, and one per range of dates behind an open gap (`population-timers.ts`). */
  timerOccurrences: 4_096,
  timerGapsPerStart,
  /**
   * The UTF-8 bytes of a deployment request's identifier and digest, of each process key and of each root Message start
   * name a deployment holds at most: the registry and key shards' records grow with them. A key and a name are as wide as
   * CIB's columns (`ACT_RE_PROCDEF.KEY_` and `ACT_RU_EVENT_SUBSCR.EVENT_NAME_`, varchar(255)), measured in bytes; an
   * identifier as wide as CIB's deployment name (`ACT_RE_DEPLOYMENT.NAME_`); a digest is a SHA-256 in hex, as the engine
   * forms it.
   */
  deploymentRequestIdBytes: 255,
  deploymentDigestBytes: 64,
  processKeyBytes: 255,
  messageStartNameBytes: 255,
  /**
   * The distinct process keys (its root and every other process of its definitions) and root Message start names one
   * deployment holds at most, each the least power of two at or above twice the most one model of the corpus, the
   * retained scenarios and the external sources the corpus reads holds, and at least 4: 5 keys and 2 names among 3,849
   * definitions (measured 2026-12-09, CIB-LIM-0141). They size the key shards (`keyShardCapacity.shards`).
   */
  deploymentKeys: 16,
  deploymentMessageStarts: 4,
  /**
   * The keys whose current deployment subscribes one root Message start name at most. Where names address (the cibseven
   * profiles, CIB-LIM-0028) a second key's subscription is refused anyway, so a name lists one key; where they do not, this
   * bounds a name record (CIB-LIM-0141).
   */
  messageStartSubscribers: 64,
} as const;

export const queueFullCode = "host.population.queueFull";
/**
 * A command refused while emitted hand-offs wait for room the next drain frees: unlike `host.capacity.continuation`,
 * which every retry meets again, it ends as the hand-offs are taken (#142).
 */
export const handOffsWaitingCode = "host.population.handOffsWaiting";
/** A command or deployment this Run of the ingress does not take: it is ending, or keeps what it has left for its fan-out. */
export const nextRunCode = "host.population.nextRun";
/**
 * A command or deployment that came while the ingress stands: one of its Activities failed for good, and it makes the same
 * call again each minute until that succeeds. Nothing but the cause's end, such as a corrected Worker, ends it.
 */
export const actionFailedCode = "host.population.actionFailed";
/** The refusals before acceptance that another request or an operator need not end, so a caller retries them as it retries transport. */
export const drainingCodes: ReadonlySet<string> = new Set([queueFullCode, handOffsWaitingCode, nextRunCode, actionFailedCode, shardLostCode]);
export const fanOutCapacityCode = "host.population.fanOutCapacity";
/**
 * A scan whose next page the ingress's Run could not record within its Event History budget, even when it rolled over
 * first where it could carry the item (`population-history.ts`, CIB-LIM-0158): refused before any receiver, or, at a
 * cascade's snapshot, the cascade's stop.
 */
export const historyBudgetCode = "host.population.historyBudget";
export const timerLedgerCapacityCode = "host.population.timerLedgerCapacity";
/**
 * A Timer start's occurrence not after a gap its ledger closed: it started earlier or was passed over, which the ledger
 * no longer tells apart (`OccurrenceStanding.Closed`), so nothing starts and the answer claims neither.
 */
export const timerOccurrenceClosedCode = "host.population.timerOccurrenceClosed";
/** The code a delivery to a chain that no longer exists fails with. */
export const chainGoneCode = "workflow-closed";
/**
 * A population start's instance identity is already hosted by a chain no population start made (a direct start of that
 * identity): the start is refused, never attached to the other chain or waited on.
 */
export const instanceIdentityInUseCode = "host.population.instanceIdentityInUse";
/**
 * A population start or a chain registration naming an instance identity longer than the population's identity bound,
 * the largest `Bounds.instanceIdentityBytes` of its deployments (OD14): the fan-out's stop reserve holds an identity of
 * that bound at most (`fanOutBounds`).
 */
export const instanceIdentityBoundCode = "host.population.instanceIdentityBound";
/** A caller's chain configuration differs from the one its population's ingress runs with. */
export const configurationConflictCode = "host.population.configurationConflict";

/**
 * The Signals one committed input of a chain left, which the ingress reads from the chain when it reaches them. Its name is
 * the chain and `revision`, the publication revision its commit reached: a caller may use `commandId` again.
 */
export interface EmitReference {
  readonly workflowId: string;
  readonly revision: number;
  readonly commandId: string;
  readonly count: number;
  readonly digest: string;
}

/** `ticket` numbers accepted commands, so each Update that waits finds its own answer; an emit has none. */
export type Queued =
  | { readonly kind: "command"; readonly ticket: number; readonly commandId: string; readonly commandKind: string; readonly command: JsonValue;
      readonly digest: string }
  | { readonly kind: "emit"; readonly ticket: null; readonly reference: EmitReference };

export type Settled =
  | SettledCommand
  | { readonly kind: "emit"; readonly workflowId: string; readonly revision: number; readonly entries: JsonValue };

/** The occurrence a Timer start firing consumes once its instance starts: `start` is `startEvent`'s ledger position. */
export interface ConsumedTimer {
  readonly deploymentId: number;
  readonly startEvent: string;
  readonly start: number;
  readonly dueMs: number;
}

/** How a finished fan-out answers: a delivery's cascade, a fan-out after its `prefix`, or an emitted hand-off. */
export type Finish =
  | { readonly kind: "committed"; readonly target: Wire; readonly chain: string }
  | { readonly kind: "fanOut"; readonly prefix: readonly Wire[] }
  | { readonly kind: "emit" };

export type Phase<M> =
  /** A command the ledger does not answer: whether its identifier has a record (`population-record.ts`). */
  | { readonly kind: "recall" }
  /** A command's first answer, which settles once its record is written; the rest of the item in flight is dropped. */
  | { readonly kind: "record"; readonly record: CommandRecord }
  | { readonly kind: "intents" }
  | { readonly kind: "settleEmit"; readonly entries: JsonValue }
  | { readonly kind: "messageScan" }
  | { readonly kind: "messageStarts" }
  | { readonly kind: "messageDeliver"; readonly workflowId: string; readonly target: Wire; readonly channel: Wire }
  | { readonly kind: "broadcastScan" }
  | { readonly kind: "conditionsScan"; readonly deployments: readonly number[] }
  /** A Timer start of a registered deployment, whose summary the check reads from the deployment's Workflow. */
  | { readonly kind: "timerDeployment" }
  /** Then the record of that summary's key, whose current deployment the check reads. */
  | { readonly kind: "timerRegistry"; readonly key: string }
  /** A command's process key selector, whose current deployment the key's record names. */
  | { readonly kind: "selectorRegistry"; readonly key: string }
  | { readonly kind: "rootStart"; readonly deploymentId: number; readonly startEvent: string; readonly instanceId: string;
      readonly request: Wire; readonly consumes: ConsumedTimer | null }
  | { readonly kind: "fanOut"; readonly machine: M; readonly budget: number; readonly finish: Finish; readonly answer: AnswerBytes;
      /** The population's identity bound when the fan-out's last scan was answered (`fanOutBounds`). */
      readonly identityBytes: number;
      /**
       * The host code its stop records once a host bound spent it, whatever `budget` is: `fanOutCapacityCode` by its
       * answer's bytes, `historyBudgetCode` at a snapshot its Run's history could not hold; `null` while only `budget` does.
       */
      readonly stop: string | null;
      /** The deployments its Signals could not ask, `null` for none. */
      readonly lost: LostDeployments | null };

export type FanOutPhase<M> = Extract<Phase<M>, { kind: "fanOut" }>;

/**
 * An occurrence's key and the Workflow of the chain it waits in; for an instance's Signal also the chain's own instance, if
 * the occurrence is one of an instance it called: nobody outside the chain knows a called instance by its name.
 */
export type ReceiverRoute = readonly [key: string, workflowId: string, instanceId?: string];

/** The item being run: its command decoded, its ordinal, the receivers' chains learned so far and its reach count. */
export interface InFlight<M> {
  readonly item: Queued;
  readonly ordinal: number;
  readonly atMs: number;
  readonly command: Wire | null;
  readonly view: CommandView | null;
  readonly phase: Phase<M>;
  /** The chain of each snapshot receiver not yet reached, by occurrence key; a reached receiver's route is dropped. */
  readonly routes: readonly ReceiverRoute[];
  readonly reached: number;
  /** The summaries of deployments the item read from their deployment Workflows, by deploy ordinal. */
  readonly summaries: readonly (readonly [number, Wire])[];
  /** The current deployment the command's process key selector named when its record was read, `null` for none. */
  readonly named: number | null;
  /**
   * The item this one interrupts, `null` for none: a hand-off that a chain owes goes before the delivery whose step would
   * throw a later one (`interrupted`), which is made again once this settled.
   */
  readonly resumes: InFlight<M> | null;
}

/** All that is in flight: what is under way, then what it interrupts, and last what was taken from the queue. */
export function allInFlight<M>({ current }: Pick<IngressState<M>, "current">): readonly InFlight<M>[] {
  const all: InFlight<M>[] = [];
  for (let each = current; each !== null; each = each.resumes) all.push(each);
  return all;
}

/** The items of all that is in flight, in that order. */
export function itemsInFlight<M>(state: Pick<IngressState<M>, "current">): readonly Queued[] {
  return allInFlight(state).map(({ item }) => item);
}

export interface FanningOut<M> extends InFlight<M> {
  readonly phase: FanOutPhase<M>;
}

export function isFanningOut<M>(current: InFlight<M>): current is FanningOut<M> {
  return current.phase.kind === "fanOut";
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
  /** The ordinals refused deployments took, ascending. */
  readonly refused: readonly number[];
  /**
   * The current deployments' ordinals, in deploy order. With `refused` it holds at most one number per deployment
   * ordinal (`populationCapacity.deployments`), whatever the keys' lengths.
   */
  readonly currentIds: readonly number[];
  /**
   * The compact registry's readings (`PopulationPort.readingsOf`), at most one per Message correlation reading, `null`
   * before the first deployment; its key and name records live in the key shards (`population-keys.ts`).
   */
  readonly readings: Wire | null;
  /** The largest instance identity bound and element identifier of the registered programs (`fanOutBounds`). */
  readonly identityBytes: number;
  readonly identifierBytes: number;
  /**
   * Each registry shard's latest count of registrations, by shard, which together are counted against
   * `populationCapacity.registrations` (`registeredChains`).
   */
  readonly registered: readonly ShardCount[];
  /** The registry and key shards the ingress opened (`population-shards.ts`), of which it alone writes and loses none unnoticed. */
  readonly shards: OpenShards;
  readonly ledger: readonly Settled[];
  readonly queue: readonly Queued[];
  /** The consumed Timer start occurrences of current deployments, as ranges (`population-timers.ts`). */
  readonly timers: TimerLedger;
  readonly tickets: number;
  /**
   * The commands this Run settled whose Update has not returned the answer, by ticket: a waiting Update takes its own,
   * and those of the Updates that answered `pending` stay for the Run, since their clients read them by a Query, which
   * leaves no trace. A Run holds no more of them than its own Event History brought it, and begins with its carried
   * ledger's commands (`resumedState`). Never carried, so no bound measures them.
   */
  readonly answers: readonly (readonly [number, SettledCommand])[];
  /** The newest thrown Signals that did not do what they were sent for, for whoever asks (`populationStandingQuery`). */
  readonly notices: SignalNotices;
  readonly current: InFlight<M> | null;
}

export const emptyIngress: IngressState<never> = {
  ordinal: 0, deployments: 0, refused: [], currentIds: [], readings: null, identityBytes: 0, identifierBytes: 0, registered: [], shards: noShards, ledger: [], queue: [],
  timers: emptyTimerLedger, tickets: 0, answers: [], notices: noNotices, current: null,
};

/**
 * What the driver needs answered: a read from or an input to one chain, a scan of the chains the registry shards find
 * by `lookup` or of deployments, a deployment's summary, or a start.
 */
export type Action =
  | { readonly kind: "readRecord"; readonly commandId: string }
  /** Writes a command's first answer unless a record of its identifier exists already, which then stands. */
  | { readonly kind: "writeRecord"; readonly record: CommandRecord }
  | { readonly kind: "readIntents"; readonly workflowId: string; readonly revision: number }
  | { readonly kind: "settleEmit"; readonly workflowId: string; readonly revision: number }
  /**
   * A broadcast's scan, refused past the receivers one command may reach, so it may stop once it passes them (`scanPages`),
   * as a Conditional evaluation's may.
   */
  | { readonly kind: "scanSignal"; readonly lookup: RegistryLookup; readonly deployments: readonly number[];
      readonly address: Wire; readonly variables: Wire; readonly emitter: string | null }
  /**
   * A cascade's snapshot, read in the kernel's order only until it holds one receiver more than `reach`, the cascade's
   * remaining reach (`population-snapshot.ts`).
   */
  | { readonly kind: "scanSnapshot"; readonly lookup: RegistryLookup; readonly deployments: readonly number[];
      readonly address: Wire; readonly variables: Wire; readonly emitter: string | null; readonly reach: number }
  | { readonly kind: "scanMessage"; readonly lookup: RegistryLookup; readonly publication: Wire }
  | { readonly kind: "readDeployment"; readonly deploymentId: number }
  /** The key shards' records of `ask`; deployments write them, so the read waits for none to be under way. */
  | { readonly kind: "readRegistry"; readonly ask: RegistryAsk }
  | { readonly kind: "scanMessageStarts"; readonly deployments: readonly number[]; readonly message: Wire }
  | { readonly kind: "scanConditionalStarts"; readonly deployments: readonly number[] }
  | { readonly kind: "deliver"; readonly workflowId: string; readonly deliveryId: string; readonly delivery: Wire;
      /** The newest hand-off of that chain in flight, by its revision (`PopulationDelivery.performing`). */
      readonly performing: number | null }
  | { readonly kind: "start"; readonly deploymentId: number; readonly instanceId: string; readonly request: Wire };

/** One chain's answer to a Signal scan; `instanceId` null when the chain no longer exists. */
export interface ChainSignals {
  readonly workflowId: string;
  readonly instanceId: string | null;
  readonly receivers: readonly Wire[];
  readonly refusesVariables: boolean;
}

/** A deployment's Signal start receivers, with its registered summary when it has any, which a start reads. */
export interface DeploymentSignals {
  readonly deploymentId: number;
  readonly receivers: readonly Wire[];
  readonly refusesVariables: boolean;
  readonly summary: Wire | null;
}

/**
 * What reaching one receiver answered: its outcome, or that its chain no longer exists (`gone`), or, for a start, that
 * another chain hosts its instance identity (`identityInUse`) or nobody can read its deployment (`deploymentLost`).
 */
export type ReachAnswer = ReachOutcome | { readonly kind: "gone" | "identityInUse" | "deploymentLost" };

export type Answer =
  /** What an identifier first answered, `null` for none. */
  | { readonly kind: "record"; readonly record: CommandRecord | null }
  /** The record that stands after a write: the one written, or an earlier one. */
  | { readonly kind: "recorded"; readonly record: CommandRecord }
  | { readonly kind: "intents"; readonly instanceId: string | null; readonly intents: readonly Wire[] }
  | { readonly kind: "settled" }
  | SignalScan
  | { readonly kind: "messageScan"; readonly chains: readonly { readonly workflowId: string; readonly scan: MessageScan }[] }
  | AskedDeployments & { readonly kind: "messageStarts"; readonly starts: readonly { readonly deploymentId: number; readonly summary: Wire;
      readonly candidates: readonly (readonly [string, Wire])[] }[] }
  /** Each deployment's root Conditional starts by public identifier, in the order the action named the deployments. */
  | AskedDeployments & { readonly kind: "conditionalStarts"; readonly starts: readonly { readonly deploymentId: number; readonly summary: Wire;
      readonly startEvents: readonly string[] }[] }
  /** A deployment's registered summary, which its Workflow holds; `null` for a lost one. */
  | { readonly kind: "deployment"; readonly summary: Wire | null }
  | { readonly kind: "registry"; readonly records: RegistryRecords }
  | { readonly kind: "reached"; readonly outcome: ReachAnswer }
  /** The chain of the delivery owes an earlier hand-off, which goes first (`interrupted`). */
  | { readonly kind: "owes"; readonly workflowId: string; readonly emit: OwedEmit }
  /** A command's scan the Run's Event History budget cut short, before any receiver. */
  | { readonly kind: "historyBudget" }
  /** A command's scan that ended at an instance which did not answer, before any receiver. */
  | { readonly kind: "unanswered" }
  /** The first receiver of a cascade whose snapshot that budget cut short, over every Signal it had still to look up. */
  | { readonly kind: "closed" } & ClosingAnswer;

export interface SignalScan extends AskedDeployments, AskedInstances {
  readonly kind: "signalScan";
  readonly chains: readonly ChainSignals[];
  readonly starts: readonly DeploymentSignals[];
}

// The registered deployments the driver reads.

export function readingsOf<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): Wire {
  return state.readings ?? port.emptyRegistry;
}

/** Whether `deploymentId` is a registered deployment: an ordinal taken that no refusal took. */
function isRegistered<M>(state: IngressState<M>, deploymentId: number): boolean {
  return Number.isInteger(deploymentId) && deploymentId >= 1 && deploymentId <= state.deployments && !state.refused.includes(deploymentId);
}

/**
 * The registered summary of `deploymentId` the item in flight read from its deployment Workflow, `null` when it read
 * none: the compact registry keeps only each current deployment's entry.
 */
function summaryOf<M>(state: IngressState<M>, deploymentId: number): Wire | null {
  return state.current?.summaries.find(([held]) => held === deploymentId)?.[1] ?? null;
}

function requireSummary<M>(state: IngressState<M>, deploymentId: number): Wire {
  const summary = summaryOf(state, deploymentId);
  if (summary === null) throw new TypeError(`deployment ${String(deploymentId)} is not registered`);
  return summary;
}

// Queue and ledger.

/**
 * An accepted command's state and the ticket its answer is kept under, `null` for one that joined the command of an
 * earlier ticket, or the code it was refused with. A ticket's answer is taken once, and whoever sent the command first may
 * still read it, told `pending` by the Run before; so the one that joined is told `pending` too and takes nothing.
 */
export type Enqueued<M> = { readonly state: IngressState<M>; readonly ticket: number | null } | { readonly refused: string };

/**
 * Accept a command for the queue, or refuse it before acceptance: a command beyond the stimulus bound, a full queue,
 * or one the ingress could no longer carry across Continue-As-New. While emitted hand-offs wait (`waiting`, see
 * `enqueueEmit`) every command is refused with `handOffsWaitingCode`: the room that frees is theirs first, in arrival
 * order. One that is queued or in flight already is that command sent again to a later Run, which knows no Update of the
 * Run before: it takes no other place, whatever room is left, and joins the one that waits.
 */
export function enqueueCommand<M>(frame: IngressFrame, state: IngressState<M>, commandId: string, commandKind: string, command: JsonValue,
  digest: string, waiting: readonly EmitReference[]): Enqueued<M> {
  if (heldCommand(state, commandId, digest) !== null) return { state, ticket: null };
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
  const tooLarge = oversized(CapacityBound.Stimulus, command);
  if (tooLarge !== null) return tooLarge;
  if (state.queue.filter((item) => item.kind === "command").length >= populationCapacity.queue) return queueFullCode;
  return null;
}

/** An emit the ingress accepted for its queue, or deferred: its chain keeps it and offers it again when woken or by itself. */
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
  if (holdsEmit(state, reference)) return { state };
  if (waiting.length > 0) return { deferred: true };
  const fitted = queuedEmit(frame, state, reference);
  return fitted === null ? { deferred: true } : { state: fitted };
}

/** Whether the ingress has `reference` queued, in flight or settled. */
function holdsEmit<M>(state: IngressState<M>, reference: EmitReference): boolean {
  return [...state.queue, ...itemsInFlight(state)].some((item) => item.kind === "emit" && sameEmit(item.reference, reference)) ||
    state.ledger.some((entry) => entry.kind === "emit" && sameEmit(entry, reference));
}

/** Whether two emits are the hand-off of one committed input. */
export function sameEmit(one: Pick<EmitReference, "workflowId" | "revision">, other: Pick<EmitReference, "workflowId" | "revision">): boolean {
  return one.workflowId === other.workflowId && one.revision === other.revision;
}

function queuedEmit<M>(frame: IngressFrame, state: IngressState<M>, reference: EmitReference): IngressState<M> | null {
  return admittedAtRest(frame, { ...state, tickets: state.tickets + 1, queue: [...state.queue, { kind: "emit", ticket: null, reference }] });
}

/**
 * The waiting hand-offs the ingress can hold now, accepted in arrival order until the first that does not fit, which
 * holds back the rest: the ingress with them queued, those `taken`, and those still `waiting`. `holds` is what the
 * ingress's Run asks of its state beside that room (`population-fence.ts`).
 */
export function admitWaiting<M>(frame: IngressFrame, state: IngressState<M>, waiting: readonly EmitReference[],
  holds: (state: IngressState<M>) => boolean = () => true):
  { readonly state: IngressState<M>; readonly taken: readonly EmitReference[]; readonly waiting: readonly EmitReference[] } {
  let admitted = state;
  let count = 0;
  for (const reference of waiting) {
    // One a chain owed when a delivery reached it went before its turn (`interrupted`).
    const fitted = holdsEmit(admitted, reference) ? admitted : queuedEmit(frame, admitted, reference);
    if (fitted === null || !holds(fitted)) break;
    admitted = fitted;
    count += 1;
  }
  return { state: admitted, taken: waiting.slice(0, count), waiting: waiting.slice(count) };
}

/**
 * The refusal of a caller whose chain configuration differs from the one the ingress was started with: the chains the
 * ingress starts never run under a configuration their caller did not give.
 */
export function configurationConflict(held: HostConfig, requested: HostConfig): string | null {
  return canonicalJson(held) === canonicalJson(requested) ? null : configurationConflictCode;
}

/** Settle the item in flight as `entry`, and go on with what it interrupted; a command's is also kept under its ticket until its Update returns it. */
function settle<M>(state: IngressState<M>, entry: Settled): IngressState<M> {
  const { item, resumes } = inFlight(state);
  const answers = item.kind === "command" && entry.kind === "command" ? [...state.answers, [item.ticket, entry] as const] : state.answers;
  return { ...state, current: resumes, ledger: [...state.ledger, entry].slice(-populationCapacity.ledger), answers };
}

// The driver.

type StartFailure = Exclude<ReachAnswer, { readonly kind: "committed" | "passed" }>;

/** The host's refusal for each end of a start before the new instance took a step. */
const startRefusals: Readonly<Record<Exclude<StartFailure["kind"], "failed">, string>> =
  { gone: chainGoneCode, skipped: chainGoneCode, identityInUse: instanceIdentityInUseCode, deploymentLost: deploymentLostCode };

/** Every code that says a start was refused before the new instance took a step (`startFailure`, `identityFailure`). */
export const startRefusalCodes: readonly string[] = [...new Set([instanceIdentityBoundCode, ...Object.values(startRefusals)])];

/** The failure a start receiver records when its start did not commit: the kernel's, or the host's refusal. */
function startFailure<P, S, M>(port: PopulationPort<P, S, M>, outcome: StartFailure): Wire {
  return outcome.kind === "failed" ? outcome.failure : port.hostRefusal(startRefusals[outcome.kind]);
}

/** The failure a population start of `instanceId` records when the identity is past `identityBytes`, the population's bound, else null. */
export function identityFailure<P, S, M>(port: PopulationPort<P, S, M>, identityBytes: number, instanceId: string): Wire | null {
  return utf8Bytes(instanceId) > identityBytes ? port.capacityFailure(instanceIdentityBoundCode) : null;
}

/** `state` with the summaries among `read` the item in flight does not hold yet, kept for it. */
function withSummaries<M>(state: IngressState<M>, read: readonly (readonly [number, Wire | null])[]): IngressState<M> {
  const current = inFlight(state);
  const added = read.flatMap(([deploymentId, summary]) =>
    summary === null || current.summaries.some(([held]) => held === deploymentId) ? [] : [[deploymentId, summary] as const]);
  return added.length === 0 ? state : { ...state, current: { ...current, summaries: [...current.summaries, ...added] } };
}

function inFlight<M>(state: IngressState<M>): InFlight<M> {
  if (state.current === null) throw new TypeError("no population item is in flight");
  return state.current;
}

function withPhase<M>(state: IngressState<M>, phase: Phase<M>, extra: Partial<Pick<InFlight<M>, "routes" | "reached">> = {}): IngressState<M> {
  return { ...state, current: { ...inFlight(state), ...extra, phase } };
}

/** An occurrence's key, its role only when it names one, so an instance's key keeps its bytes. */
export function occurrenceKey(occurrence: OccurrenceId): string {
  return canonicalJson([
    occurrence.processInstanceId, occurrence.elementId, occurrence.activation, ...(occurrence.role === undefined ? [] : [occurrence.role]),
  ]);
}

/** Answer the command in flight with `parts`, to be recorded before it settles; `chain` is the chain a Message delivery reached. */
function resolve<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, parts: ResolutionParts, chain: string | null = null): IngressState<M> {
  const current = inFlight(state);
  if (current.item.kind !== "command" || current.view === null) throw new TypeError("only a command resolves");
  const answer = { commandId: current.view.commandId, ordinal: current.ordinal, atMs: current.atMs, resolution: port.renderResolution(parts), chain,
    ...lostDeploymentsOf(current.phase) };
  return { ...state, current: { ...current, command: null, view: null, routes: [], summaries: [],
    phase: { kind: "record", record: { digest: current.item.digest, answer } } } };
}

function rejected<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, code: string): IngressState<M> {
  return resolve(port, state, { kind: "rejected", code });
}

/**
 * The deployments a selector names: one, none (`definition-not-deployed`) or, without one, every current deployment. A
 * process key names the deployment its record named when the command read it (`selectorRegistry`).
 */
function scope<M>(state: IngressState<M>, selector: SelectorView | null): readonly number[] | null {
  if (selector === null) return state.currentIds;
  if ("deploymentId" in selector) return isRegistered(state, selector.deploymentId) ? [selector.deploymentId] : null;
  const named = inFlight(state).named;
  return named === null ? null : [named];
}

/** The Message that the command `view` publishes, by the version it names. */
function published<M>(state: IngressState<M>, view: Extract<CommandView, { kind: "publish" }>): SoughtMessage {
  return soughtMessage(view, view.definition === null ? null : scope(state, view.definition)?.[0] ?? null);
}

/** The Message whose receivers the item in flight looks for, `null` where it does something else. */
export function messageSought<M>(state: IngressState<M>): SoughtMessage | null {
  if (state.current?.phase.kind !== "messageScan" || state.current.view?.kind !== "publish") return null;
  return published(state, state.current.view);
}

/** The Message whose receivers the item in flight looks for, that it delivers or starts an instance with, `null` where it does something else. */
export function messageInFlight<M>(state: IngressState<M>): ToldMessage | null {
  const { phase, view } = state.current ?? {};
  if (view?.kind !== "publish") return null;
  if (phase?.kind === "rootStart") return soughtMessage(view, phase.deploymentId).told;
  return phase?.kind === "messageScan" || phase?.kind === "messageDeliver" ? published(state, view).told : null;
}

/** The command in flight once its selector's deployments are known: refused when it names none, else its first scan. */
function scoped<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>): IngressState<M> {
  const view = inFlight(state).view;
  if (view?.kind !== "publish" && view?.kind !== "evaluateConditions") throw new TypeError("no selector");
  const deployments = scope(state, view.definition);
  if (deployments === null) return rejected(port, state, "definition-not-deployed");
  if (view.kind === "evaluateConditions") return withPhase(state, { kind: "conditionsScan", deployments });
  return withPhase(state, view.executions ? { kind: "messageScan" } : { kind: "messageStarts" });
}

/** The emit `item` as its performance begins. */
function emitInFlight<M>(item: Extract<Queued, { kind: "emit" }>, atMs: number): Omit<InFlight<M>, "resumes"> {
  return { item, ordinal: 0, atMs, command: null, view: null, phase: { kind: "intents" }, routes: [], reached: 0, summaries: [], named: null };
}

/**
 * `state` with the hand-off `emit` that the chain `workflowId` owes performed before the item in flight goes on, whether
 * the ingress has accepted it, deferred it or not heard of it yet. Its chain never names one that is in flight already
 * (`performingOf`), so each interrupts at most once. A Message is looked up again afterwards, having reached nobody yet:
 * what the hand-off brings about may close the wait it was going to, or open another.
 */
function interrupted<M>(state: IngressState<M>, workflowId: string, { revision, commandId, count }: OwedEmit): IngressState<M> {
  const current = inFlight(state);
  const reference: EmitReference = { workflowId, revision, commandId, count, digest: "" };
  const queued = state.queue.find((item) => item.kind === "emit" && sameEmit(item.reference, reference));
  const item = queued?.kind === "emit" ? queued : { kind: "emit", ticket: null, reference } as const;
  const resumes = current.phase.kind === "messageDeliver" ? { ...current, phase: { kind: "messageScan" } as const } : current;
  return { ...state, queue: state.queue.filter((held) => held !== queued), current: { ...emitInFlight<M>(item, current.atMs), resumes } };
}

/** The newest hand-off of the chain `workflowId` among the items in flight, by its revision, `null` for none. */
function performingOf<M>(state: IngressState<M>, workflowId: string): number | null {
  const revisions = itemsInFlight(state).flatMap((item) => item.kind === "emit" && item.reference.workflowId === workflowId ? [item.reference.revision] : []);
  return revisions.length === 0 ? null : Math.max(...revisions);
}

/**
 * Take the next queued item at `atMs`: a command takes the next ordinal. One whose identifier the ledger still holds is
 * answered from it, and any other looks for its record first.
 */
function take<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, atMs: number): IngressState<M> {
  const [item, ...queue] = state.queue;
  if (item === undefined) return state;
  const base = { ...state, queue };
  if (item.kind === "emit") {
    return { ...base, current: { ...emitInFlight<M>(item, atMs), resumes: null } };
  }
  const { view, command } = port.decodeCommand(item.commandKind, item.command);
  const ordinal = state.ordinal + 1;
  const started = { ...base, ordinal, current: { item, ordinal, atMs, command, view, phase: { kind: "recall" } as Phase<M>, routes: [], reached: 0, summaries: [], named: null, resumes: null } };
  const held = firstHeld(state, view.commandId, item.digest);
  return held === null ? started : settle(started, repeated(port, held, item, ordinal, atMs));
}

/**
 * The publication in flight refused where a look-up found a receiver and a deployment registered since `begun` asked
 * refuses the criteria: the receiver may come from it or have begun after it, so the publication comes after it. One
 * that found none came before it. A reading once registered stays, so a command passed here was passed all along.
 */
function refusedOnceFound<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, command: Wire, found: readonly unknown[]): IngressState<M> | null {
  const refusal = found.length === 0 ? null : port.publicationRefusal(readingsOf(port, state), command);
  return refusal === null ? null : resolve(port, state, refusal);
}

/** The first step of the command in flight, whose identifier is `_unrecorded`. */
function begun<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, _unrecorded: Unrecorded): IngressState<M> {
  const { view, command } = inFlight(state);
  if (view === null || command === null) throw new TypeError("only a command begins");
  switch (view.kind) {
    case "publish": {
      const refusal = port.publicationRefusal(readingsOf(port, state), command);
      if (refusal !== null) return resolve(port, state, refusal);
      return selected(port, state, view.definition);
    }
    // The kernel refuses a broadcast's and an evaluation's form before anything else, as a publication's.
    case "broadcast": {
      const refusal = port.broadcastRefusal(command);
      if (refusal !== null) return resolve(port, state, refusal);
      return withPhase(state, { kind: "broadcastScan" });
    }
    case "evaluateConditions": {
      const refusal = port.evaluationRefusal(command);
      if (refusal !== null) return resolve(port, state, refusal);
      return selected(port, state, view.definition);
    }
    case "timerStart":
      // A registered deployment's summary is in its Workflow: the check reads it first (`timerDeployment`).
      return isRegistered(state, view.deploymentId) ? withPhase(state, { kind: "timerDeployment" }) : timerChecked(port, state, null, []);
    case "overrideJobPriority":
      return resolve(port, state, { kind: "unsupported", code: view.code });
  }
}

/** The command in flight with its process key selector's record read first (`selectorRegistry`), else scoped at once. */
function selected<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, selector: SelectorView | null): IngressState<M> {
  return selector !== null && "processKey" in selector ? withPhase(state, { kind: "selectorRegistry", key: selector.processKey }) : scoped(port, state);
}

/**
 * The Timer start in flight checked against its deployment's registered `summary` (`null` for none) over the key
 * records `records` of its key, and its root start when the kernel lets it fire and the ledger takes its occurrence.
 */
function timerChecked<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, summary: Wire | null,
  records: readonly KeyRecord[]): IngressState<M> {
  const current = inFlight(state);
  const view = current.view;
  if (view?.kind !== "timerStart") throw new TypeError("not a Timer start");
  // Without a summary or a start of that name the kernel refuses before it reads consumption (`timerStartCheck`).
  const start = summary === null ? null : port.timerStartIndex(summary, view.startEvent);
  const standing = start === null ? OccurrenceStanding.Unconsumed : occurrenceStanding(state.timers, view.deploymentId, start, view.dueMs);
  // Over its key's record the check answers as over the whole registry (`Kernel.Laws.Population.timerStartCheck_agrees`).
  const registry = port.projectedRegistry(readingsOf(port, state), records);
  const refusal = port.timerStartCheck(registry, summary, view.startEvent, view.dueMs, current.atMs, standing === OccurrenceStanding.Consumed);
  if (refusal !== null) return rejected(port, state, refusal);
  // After the kernel's own refusals, of which consumption is the last.
  if (standing === OccurrenceStanding.Closed) return rejected(port, state, timerOccurrenceClosedCode);
  if (start === null) throw new TypeError("the kernel let a Timer start fire that its deployment does not hold");
  const consumes = { deploymentId: view.deploymentId, startEvent: view.startEvent, start, dueMs: view.dueMs };
  const timers = consumedLedger(port, state, consumes);
  if (timerLedgerEntries(timers) > populationCapacity.timerOccurrences) return rejected(port, state, timerLedgerCapacityCode);
  const instanceId = port.timerInstanceId(view.deploymentId, view.startEvent, view.dueMs);
  const refusedIdentity = identityFailure(port, state.identityBytes, instanceId);
  if (refusedIdentity !== null) {
    return resolve(port, state, { kind: "fanOut", entries: [port.failedEntry(port.startReceiver(view.deploymentId, view.startEvent), refusedIdentity)] });
  }
  return withPhase(state, {
    kind: "rootStart", deploymentId: view.deploymentId, startEvent: view.startEvent, instanceId,
    request: port.timerStartRequest(instanceId, view.startEvent),
    consumes,
  });
}

/** The Timer start ledger once `occurrence` is consumed, its start's due instants read from its deployment's summary. */
function consumedLedger<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, occurrence: ConsumedTimer): TimerLedger {
  const summary = summaryOf(state, occurrence.deploymentId);
  const next: NextOccurrence = (afterMs) => summary === null ? null : port.nextTimerOccurrence(summary, occurrence.startEvent, afterMs);
  return consumeTimer(state.timers, occurrence.deploymentId, occurrence.start, occurrence.dueMs, next);
}

function messageLookup(view: Extract<CommandView, { kind: "publish" }>, deployments: readonly number[] | null): RegistryLookup {
  return { kind: "message", name: view.name, channel: view.channel, deployments };
}

function deliveryId<M>(current: InFlight<M>): string {
  const item = current.item;
  const owner = item.kind === "command" ? ["command", current.view?.commandId ?? ""] : ["emit", item.reference.workflowId, item.reference.revision];
  return canonicalJson(["populationDelivery", ...owner, current.reached]);
}

function commandIdOfFlight<M>(current: InFlight<M>): string {
  return current.item.kind === "emit" ? current.item.reference.commandId : current.view?.commandId ?? "";
}

function thrownSignal<P, S, M>(port: PopulationPort<P, S, M>, step: ReturnType<typeof port.fanOutThrown>[number]): ThrownSignal {
  return { lookup: { kind: "signal", address: step.address }, address: port.emissionAddress(step.emission),
    variables: port.emissionVariables(step.emission), emitter: step.emitter };
}

/** The Signal of each step a port answered, made once, so what is measured of it is measured once (`closingBytes`). */
const thrownSignals = new WeakMap<object, ThrownSignal>();

/**
 * The Signals the fan-out in flight has still to look up before a receiver it already holds (`PopulationPort.fanOutThrown`),
 * which a cascade that stops for its Run's history looks up in one read.
 */
export function thrownAhead<P, S, M>(port: PopulationPort<P, S, M>, { current }: Pick<IngressState<M>, "current">): readonly ThrownSignal[] {
  if (current?.phase.kind !== "fanOut") return [];
  return port.fanOutThrown(current.phase.machine).map((step) => {
    const signal = thrownSignals.get(step) ?? thrownSignal(port, step);
    thrownSignals.set(step, signal);
    return signal;
  });
}

/**
 * `state` with the failure of the receiver `next` among its notices, if an instance threw the Signal: whoever sent the
 * command that a fan-out is for reads each failure in its answer, but a step that threw got none.
 */
function withFailure<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, next: Extract<FanOutStep, { readonly kind: "reach" }>,
  deploymentId: number | null, failure: Wire): IngressState<M> {
  const { view, emission } = next;
  const senderId = emission === null ? null : port.emissionThrower(emission);
  if (senderId === null) return state;
  const instanceOf = (occurrence: OccurrenceId): string => {
    const key = occurrenceKey(occurrence);
    return inFlight(state).routes.find(([held]) => held === key)?.[2] ?? occurrence.processInstanceId;
  };
  return { ...state, notices: withFailedSignal(state.notices, {
    deploymentId, code: port.failureCode(failure), atMs: inFlight(state).atMs, senderId,
    ...(view.kind === "occurrence"
      ? { elementId: view.occurrence.elementId, receiver: { kind: "waits", processInstanceId: instanceOf(view.occurrence) } as const }
      : { elementId: view.startEvent, receiver: { kind: "start", processId: port.summaryKey(requireSummary(state, view.deploymentId)) } as const }),
  }) };
}

/**
 * `state` with the Signal of the instance `senderId` among its notices if its snapshot lacks deployments that are lost. Which
 * starts they had nobody knows, so a Process may have had to start; a command's scan is refused for it instead (`lacksDeployment`).
 */
function withUnasked<M>(state: IngressState<M>, senderId: string | null, { lost }: AskedDeployments): IngressState<M> {
  if (lost === undefined || senderId === null) return state;
  return { ...state, notices: withFailedSignal(state.notices, { deploymentId: lost.first, elementId: null, code: deploymentLostCode,
    atMs: inFlight(state).atMs, senderId, receiver: { kind: "mayStart" } }) };
}

/**
 * `state` with the Signal of the instance `senderId` among its notices if its look passed over instances that did not answer.
 * Whether any of them waited for it nobody knows, so their step is not told either.
 */
function withPassedOver<M>(state: IngressState<M>, senderId: string | null, { passedOver }: AskedInstances): IngressState<M> {
  if (passedOver === undefined || senderId === null) return state;
  return { ...state, notices: withFailedSignal(state.notices, { deploymentId: null, elementId: null, code: receiverUnansweredCode,
    atMs: inFlight(state).atMs, senderId, receiver: { kind: "mayWait", processInstanceId: passedOver.instanceId }, times: passedOver.count }) };
}

/** The action a fan-out needs next, or the finished item; `limit` is the most its answer may grow the ingress. */
function fanOutAction<P, S, M>(port: PopulationPort<P, S, M>, held: IngressState<M>, limit: number): readonly [IngressState<M>, Action | null] {
  let state = held;
  const current = inFlight(state);
  if (!isFanningOut(current)) throw new TypeError("not fanning out");
  const phase = current.phase;
  const next = port.fanOutNext(phase.machine);
  switch (next.kind) {
    case "done": {
      const entries = port.hostCapacityEntries(next.entries, next.stopped, phase.stop === null ? phase.budget : 0, phase.stop ?? fanOutCapacityCode);
      const finish = phase.finish;
      if (next.stopped) {
        state = { ...state, notices: withCutSignals(state.notices, port.fanOutCut(phase.machine), current.atMs, port.renderEntries(entries)) };
      }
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
      return [state, { kind: "scanSnapshot", ...thrownSignal(port, next), deployments: state.currentIds, reach: port.fanOutReach(phase.machine) }];
    case "reach": {
      const view = next.view;
      if (view.kind === "occurrence") {
        const workflowId = current.routes.find(([key]) => key === occurrenceKey(view.occurrence))?.[1];
        if (workflowId === undefined) {
          const target = port.skippedEntry(port.receiverTarget(next.receiver));
          if (!roomFor(phase, entryBytes(port, target), limit)) return [withPhase(state, spent(port, phase, fanOutCapacityCode)), null];
          return [withPhase(state, recorded(port, phase, target, [], "")), null];
        }
        if (next.emission === null) throw new TypeError("an occurrence is reached only by a Signal");
        // Reached only with room for the entry it commits with; one that fails commits nothing (`answered`).
        const delivered = committedEntry(port, current, next.receiver, next.emission);
        if (!roomFor(phase, entryBytes(port, delivered), limit)) return [withPhase(state, spent(port, phase, fanOutCapacityCode)), null];
        return [state, { kind: "deliver", workflowId, deliveryId: deliveryId(current),
          delivery: port.signalDelivery(next.emission, port.receiverTarget(next.receiver)), performing: performingOf(state, workflowId) }];
      }
      const instanceId = startIdentity(port, current, next.emission, view);
      const refusedIdentity = identityFailure(port, phase.identityBytes, instanceId);
      const entry = committedEntry(port, current, next.receiver, next.emission);
      if (!roomFor(phase, entryBytes(port, entry), limit)) return [withPhase(state, spent(port, phase, fanOutCapacityCode)), null];
      if (refusedIdentity !== null) {
        return [withPhase(withFailure(port, state, next, view.deploymentId, refusedIdentity), recorded(port, phase, entry, [], "")), null];
      }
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
      state = settledFit(frame, state, take(port, state, atMs));
      continue;
    }
    const current = state.current;
    const phase = current.phase;
    const view = current.view;
    switch (phase.kind) {
      case "recall":
        return [state, { kind: "readRecord", commandId: view?.commandId ?? "" }];
      case "record":
        return [state, { kind: "writeRecord", record: phase.record }];
      case "intents": {
        if (current.item.kind !== "emit") throw new TypeError("only an emit reads intents");
        return [state, { kind: "readIntents", workflowId: current.item.reference.workflowId, revision: current.item.reference.revision }];
      }
      case "settleEmit": {
        if (current.item.kind !== "emit") throw new TypeError("only an emit settles");
        return [state, { kind: "settleEmit", workflowId: current.item.reference.workflowId, revision: current.item.reference.revision }];
      }
      case "messageScan": {
        if (view?.kind !== "publish" || current.command === null) throw new TypeError("not a publication");
        return [state, { kind: "scanMessage", lookup: messageLookup(view, view.definition === null ? null : scope(state, view.definition)), publication: port.publication(current.command) }];
      }
      case "messageStarts": {
        if (view?.kind !== "publish" || current.command === null) throw new TypeError("not a publication");
        return [state, { kind: "scanMessageStarts", deployments: scope(state, view.definition) ?? [], message: port.messageAddress(current.command) }];
      }
      case "messageDeliver":
        if (current.command === null) throw new TypeError("not a publication");
        return [state, { kind: "deliver", workflowId: phase.workflowId, deliveryId: deliveryId(current),
          delivery: port.messageDelivery(current.command, phase.target, phase.channel), performing: performingOf(state, phase.workflowId) }];
      case "broadcastScan": {
        if (view?.kind !== "broadcast" || current.command === null) throw new TypeError("not a broadcast");
        return [state, { kind: "scanSignal", lookup: { kind: "signal", address: view.address }, deployments: state.currentIds,
          address: port.emissionAddress(port.broadcastEmission(current.command)),
          variables: port.emissionVariables(port.broadcastEmission(current.command)), emitter: null }];
      }
      case "conditionsScan":
        return [state, { kind: "scanConditionalStarts", deployments: phase.deployments }];
      case "timerDeployment": {
        if (view?.kind !== "timerStart") throw new TypeError("not a Timer start");
        return [state, { kind: "readDeployment", deploymentId: view.deploymentId }];
      }
      case "timerRegistry":
      case "selectorRegistry":
        return [state, { kind: "readRegistry", ask: { keys: [phase.key], names: [] } }];
      case "rootStart":
        return [state, { kind: "start", deploymentId: phase.deploymentId, instanceId: phase.instanceId, request: phase.request }];
      case "fanOut": {
        const [next, action] = fanOutAction(port, state, answerRoom(frame, inFlight(state)));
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

/**
 * The receivers a Signal scan found, linearized by the kernel, and `state` with what reaching and measuring them reads:
 * each one's chain and each started deployment's summary. Whoever hands the snapshot to a machine goes on from that state.
 * `thrown` tells an instance's Signal, whose receivers are remembered by name if they fail, from a caller's broadcast.
 */
function signalSnapshot<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, answer: SignalScan, thrown: boolean): readonly [readonly Wire[], IngressState<M>] {
  const live = answer.chains.flatMap((chain) => chain.instanceId === null ? [] : [{ ...chain, instanceId: chain.instanceId }]);
  const routes = live.flatMap((chain) => chain.receivers.map((ref): ReceiverRoute => {
    const view = port.receiverView(port.occurrenceReceiver(ref));
    if (view.kind !== "occurrence") throw new TypeError("a chain answered a start");
    const key = occurrenceKey(view.occurrence);
    return thrown && view.occurrence.processInstanceId !== chain.instanceId ? [key, chain.workflowId, chain.instanceId] : [key, chain.workflowId];
  }));
  const snapshot = port.linearize(live.map((chain) => [chain.instanceId, chain.receivers] as const),
    answer.starts.map((start) => [start.deploymentId, start.receivers] as const));
  const read = withSummaries(state, answer.starts.map((start) => [start.deploymentId, start.summary] as const));
  const current = inFlight(read);
  return [snapshot, { ...read, current: { ...current, routes: [...current.routes, ...routes] } }];
}

const unreachedScans: ReadonlySet<Phase<unknown>["kind"]> = new Set(["messageScan", "messageStarts", "broadcastScan", "conditionsScan"]);

/**
 * The cascade in flight once its Run's Event History could not hold its snapshot: it stops as its spent receivers would,
 * at the receiver it would reach first. The `passed` Signals before that receiver's reach nobody; without `first` none of
 * those it had still to look up does, and it stops at the next receiver it already held, or ended if it held none.
 */
function closedCascade<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, { passed, first, lost, ...over }: ClosingAnswer): IngressState<M> {
  const phase = inFlight(state).phase;
  if (phase.kind !== "fanOut") throw new TypeError(`a ${phase.kind} step is no cascade`);
  // The cascade would ask for the same snapshot again without end.
  if (passed === 0 && first === null) throw new TypeError("a closing read settles the Signal in turn");
  const stopped = spent(port, phase, historyBudgetCode);
  let machine = stopped.machine;
  for (let index = 0; index < passed; index += 1) machine = port.fanOutSnapshot(machine, []);
  const asked = lost === null ? {} : { lost };
  // Which of the Signals it looked up lacked the most or passed instances over the read does not tell; the one in turn stands for them.
  const senderId = port.fanOutThrown(phase.machine)[0]?.emitter ?? null;
  const noted = withPassedOver(withUnasked(state, senderId, asked), senderId, over);
  if (first === null) return withPhase(noted, snapshotTaken(port, noted, stopped, machine, asked));
  const found = unpackScanAnswer(first);
  if (found.kind !== "signalScan") throw new TypeError("a snapshot answers a Signal scan");
  const [snapshot, read] = signalSnapshot(port, noted, found, true);
  return withPhase(read, snapshotTaken(port, read, stopped, port.fanOutSnapshot(machine, snapshot), asked));
}

/** The command in flight refused with `code` before it reached a receiver, as its Run could not hold its fan-out. */
export function refuseUnreached<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, code: string): IngressState<M> {
  return rejected(port, state, code);
}

/** The fan-out in flight stopped at the receiver it was about to reach, which records `code`; what it reached stays. */
export function stopFanOut<P, S, M>(port: PopulationPort<P, S, M>, state: IngressState<M>, code: string): IngressState<M> {
  const phase = inFlight(state).phase;
  if (phase.kind !== "fanOut") throw new TypeError(`a ${phase.kind} step reaches no receiver`);
  return withPhase(state, spent(port, phase, code));
}

/**
 * Record `answer` to the action the item in flight needed; `receivers` is the most receivers one command may reach, the
 * host's capacity (`populationCapacity.receivers`) on Temporal. Fits the item it settles as `advance` does.
 */
export function answer<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>, given: Answer,
  receivers: number): IngressState<M> {
  return settledFit(frame, state, answered(port, frame, state, given, receivers, answerRoom(frame, inFlight(state))));
}

function answered<P, S, M>(port: PopulationPort<P, S, M>, frame: IngressFrame, state: IngressState<M>, given: Answer, receivers: number,
  limit: number): IngressState<M> {
  const current = inFlight(state);
  const phase = current.phase;
  const view = current.view;
  const capacity = receivers;
  if (given.kind === "owes") return interrupted(state, given.workflowId, given.emit);
  if (given.kind === "closed") return closedCascade(port, state, given);
  if (given.kind === "historyBudget" || given.kind === "unanswered") {
    if (!unreachedScans.has(phase.kind)) throw new TypeError(`no ${phase.kind} step scans that far`);
    return rejected(port, state, given.kind === "unanswered" ? receiverUnansweredCode : historyBudgetCode);
  }
  if (unreachedScans.has(phase.kind) && lacksDeployment(given)) return rejected(port, state, deploymentLostCode);
  switch (phase.kind) {
    case "recall": {
      if (given.kind !== "record" || current.item.kind !== "command") break;
      const found = lookedUpRecord(given);
      return "unrecorded" in found ? begun(port, state, found.unrecorded)
        : settle(state, repeated(port, found, current.item, current.ordinal, current.atMs));
    }
    case "record": {
      if (given.kind !== "recorded" || current.item.kind !== "command") break;
      return settle(state, firstSettled(port, given, current.item, current.ordinal, current.atMs));
    }
    case "intents": {
      if (given.kind !== "intents" || current.item.kind !== "emit") break;
      const machine = port.cascadeBegin(current.item.reference.commandId, given.instanceId ?? "", given.instanceId === null ? [] : given.intents, capacity);
      return withPhase(state, fanningOut(port, state, machine, capacity, { kind: "emit" }));
    }
    case "settleEmit": {
      if (given.kind !== "settled" || current.item.kind !== "emit") break;
      const { workflowId, revision } = current.item.reference;
      return settle(state, { kind: "emit", workflowId, revision, entries: phase.entries });
    }
    case "messageScan": {
      if (given.kind !== "messageScan" || view?.kind !== "publish" || current.command === null) break;
      // A reached wait's refusal is the command's, whatever the other chains reach, and the least code wins whatever the
      // registrations' order (`Population.publish`, `leastScanRefusal`).
      const refused = leastScanRefusal(
        given.chains.flatMap(({ workflowId, scan }) => scan.kind === "refused" ? [{ workflowId, refusal: scan.refusal }] : []), ({ refusal }) => refusal.code);
      if (refused !== null) return resolve(port, state, refused.refusal, refused.workflowId);
      const matches = given.chains.flatMap((chain) => chain.scan.kind === "receivers"
        ? chain.scan.receivers.map(([target, channel]) => ({ workflowId: chain.workflowId, target, channel })) : []);
      const late = refusedOnceFound(port, state, current.command, matches);
      if (late !== null) return late;
      if (matches.length > 1) return resolve(port, state, { kind: "ambiguous" });
      const [only] = matches;
      if (only !== undefined) return withPhase(state, { kind: "messageDeliver", ...only });
      return view.starts ? withPhase(state, { kind: "messageStarts" }) : resolve(port, state, { kind: "noMatch" });
    }
    case "messageStarts": {
      if (given.kind !== "messageStarts" || current.command === null) break;
      const candidates = given.starts.flatMap((start) => start.candidates.map(([startEvent, channel]) => ({ deploymentId: start.deploymentId, startEvent, channel })));
      const late = refusedOnceFound(port, state, current.command, candidates);
      if (late !== null) return late;
      if (candidates.length > 1) return resolve(port, state, { kind: "ambiguous" });
      const [only] = candidates;
      if (only === undefined) return resolve(port, state, { kind: "noMatch" });
      const summary = given.starts.find((start) => start.deploymentId === only.deploymentId)?.summary;
      if (summary === undefined) throw new TypeError(`deployment ${String(only.deploymentId)} answered no summary`);
      const refusal = port.startRefusal(summary, current.command);
      if (refusal !== null) return resolve(port, state, refusal);
      const instanceId = port.startedInstanceId(commandIdOfFlight(current), only.deploymentId, only.startEvent);
      const refusedIdentity = identityFailure(port, state.identityBytes, instanceId);
      if (refusedIdentity !== null) {
        return resolve(port, state, { kind: "fanOut", entries: [port.failedEntry(port.startReceiver(only.deploymentId, only.startEvent), refusedIdentity)] });
      }
      return withPhase(withSummaries(state, [[only.deploymentId, summary]]), { kind: "rootStart", deploymentId: only.deploymentId,
        startEvent: only.startEvent, instanceId, request: port.messageStart(current.command, instanceId, only.startEvent, only.channel), consumes: null });
    }
    case "messageDeliver": {
      if (given.kind !== "reached") break;
      const outcome = given.outcome;
      const reached = current.reached + 1;
      switch (outcome.kind) {
        case "committed":
          return withPhase(state, fanningOut(port, state, port.cascadeBegin(commandIdOfFlight(current), outcome.instanceId, outcome.intents, capacity),
            capacity, { kind: "committed", target: phase.target, chain: phase.workflowId }), { reached });
        case "failed":
          return resolve(port, state, { kind: "failed", target: phase.target, failure: outcome.failure }, phase.workflowId);
        case "skipped":
        case "gone":
          return resolve(port, state, { kind: "failed", target: phase.target, failure: port.hostRefusal(chainGoneCode) }, phase.workflowId);
        case "passed":
        case "identityInUse":
        case "deploymentLost":
          break;
      }
      break;
    }
    case "broadcastScan": {
      if (given.kind !== "signalScan" || view?.kind !== "broadcast" || current.command === null) break;
      // Past the cap first: the capped scan stopped there, so no whole-answer check below may read it.
      if (scanReceivers(given) > capacity) return rejected(port, state, fanOutCapacityCode);
      const reachedRefusing = [...given.chains.filter((chain) => chain.instanceId !== null), ...given.starts]
        .some((reached) => reached.receivers.length > 0 && reached.refusesVariables);
      if (view.hasVariables && reachedRefusing) return rejected(port, state, "broadcast-variables-not-admitted");
      const [snapshot, read] = signalSnapshot(port, state, given, false);
      const machine = port.broadcastBegin(current.command, snapshot, capacity);
      if (machine === null) return rejected(port, state, "discovery-order-mismatch");
      if (snapshot.length > capacity) return rejected(port, state, fanOutCapacityCode);
      const fanning = fanningOut(port, state, machine, capacity, { kind: "fanOut", prefix: [] });
      // All of its receivers or none: a caller told of the refusal can act on it, one told of a part cannot undo it. The
      // room is for receivers that commit: what one throws, or that it fails with a longer entry, is known only once reached.
      const emission = port.broadcastEmission(current.command);
      const entries = snapshot.map((receiver) => committedEntry(port, { ...inFlight(read), phase: fanning }, receiver, emission));
      return stoppable(port, fanning, entries, limit) ? withPhase(read, fanning) : rejected(port, state, fanOutCapacityCode);
    }
    case "conditionsScan": {
      if (given.kind !== "conditionalStarts" || current.command === null) break;
      if (scanReceivers(given) > capacity) return rejected(port, state, fanOutCapacityCode);
      const starts = given.starts.flatMap((deployment) =>
        deployment.startEvents.map((startEvent) => port.startReceiver(deployment.deploymentId, startEvent)));
      if (starts.length === 0) return rejected(port, state, "no-conditional-start");
      const machine = port.conditionsBegin(current.command, starts, capacity);
      if (machine === null) return rejected(port, state, "discovery-order-mismatch");
      if (starts.length > capacity) return rejected(port, state, fanOutCapacityCode);
      const fanning = fanningOut(port, state, machine, capacity, { kind: "fanOut", prefix: [] });
      // Which of its predicates hold is known only once each start is asked, so only the first one's room is.
      if (!stoppable(port, fanning, [], limit)) return rejected(port, state, fanOutCapacityCode);
      return withPhase(withSummaries(state, given.starts.map((start) => [start.deploymentId, start.summary] as const)), fanning);
    }
    case "timerDeployment": {
      if (given.kind !== "deployment" || view?.kind !== "timerStart") break;
      if (given.summary === null) return rejected(port, state, lostTimerRefusal(state.currentIds.includes(view.deploymentId)));
      return withPhase(withSummaries(state, [[view.deploymentId, given.summary]]), { kind: "timerRegistry", key: port.summaryKey(given.summary) });
    }
    case "timerRegistry":
      if (given.kind !== "registry" || view?.kind !== "timerStart") break;
      return timerChecked(port, state, requireSummary(state, view.deploymentId), given.records.keys);
    case "selectorRegistry": {
      if (given.kind !== "registry") break;
      const named = given.records.keys.find((record) => record.key === phase.key)?.current?.deploymentId ?? null;
      return scoped(port, { ...state, current: { ...current, named } });
    }
    case "rootStart": {
      if (given.kind !== "reached") break;
      const summary = requireSummary(state, phase.deploymentId);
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
      return withPhase({ ...state, timers }, fanningOut(port, state, port.cascadeBegin(commandIdOfFlight(current), outcome.instanceId,
        outcome.intents, budget), budget, { kind: "fanOut", prefix: [entry] }), { reached: current.reached + 1 });
    }
    case "fanOut": {
      const next = port.fanOutNext(phase.machine);
      if (next.kind === "snapshot" && given.kind === "signalScan") {
        const [snapshot, read] = signalSnapshot(port, withPassedOver(withUnasked(state, next.emitter, given), next.emitter, given), given, true);
        return withPhase(read, snapshotTaken(port, read, phase, port.fanOutSnapshot(phase.machine, snapshot), given));
      }
      if (next.kind !== "reach" || given.kind !== "reached") break;
      const outcome = given.outcome;
      const reached = current.reached + 1;
      // A receiver that committed was reached only with room for its entry (`fanOutAction`); one that did not commits
      // nothing, so when its entry leaves no room the fan-out stops at it instead.
      const unless = (entry: Wire): Phase<M> | null => roomFor(phase, entryBytes(port, entry), limit) ? null : spent(port, phase, fanOutCapacityCode);
      const record = (entry: Wire, intents: readonly Wire[], emitter: string): IngressState<M> =>
        withPhase(state, recorded(port, phase, entry, intents, emitter), { reached });
      const uncommitted = (entry: Wire, extra: Partial<Pick<InFlight<M>, "routes">> = {}, from = state): IngressState<M> =>
        withPhase(from, unless(entry) ?? recorded(port, phase, entry, [], ""), { reached, ...extra });
      const failedWith = (failure: Wire, deploymentId: number | null, extra: Partial<Pick<InFlight<M>, "routes">> = {}): IngressState<M> =>
        uncommitted(port.failedEntry(next.receiver, failure), extra, withFailure(port, state, next, deploymentId, failure));
      if (next.view.kind === "occurrence") {
        const target = port.receiverTarget(next.receiver);
        const key = occurrenceKey(next.view.occurrence);
        const at = current.routes.findIndex(([held]) => held === key);
        const routes = at < 0 ? current.routes : [...current.routes.slice(0, at), ...current.routes.slice(at + 1)];
        switch (outcome.kind) {
          case "committed":
            return withPhase(state, recorded(port, phase, port.deliveredEntry(target), outcome.intents, outcome.instanceId), { reached, routes });
          case "failed": return failedWith(outcome.failure, outcome.deploymentId ?? null, { routes });
          case "skipped":
          case "gone": return uncommitted(port.skippedEntry(target), { routes });
          case "passed":
          case "identityInUse":
          case "deploymentLost": break;
        }
        break;
      }
      if (outcome.kind === "passed") return withPhase(state, { ...phase, machine: port.fanOutPass(phase.machine) }, { reached });
      const summary = requireSummary(state, next.view.deploymentId);
      const instanceId = startIdentity(port, current, next.emission, next.view);
      if (outcome.kind === "committed") {
        return record(port.startedEntry(summary, instanceId, next.view.startEvent), outcome.intents, outcome.instanceId);
      }
      return failedWith(startFailure(port, outcome), next.view.deploymentId);
    }
  }
  throw new TypeError(`answer ${given.kind} does not fit the ${phase.kind} step`);
}
