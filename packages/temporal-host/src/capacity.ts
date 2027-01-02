/**
 * The Workflow-chain capacity table ([lifecycle specification](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity))
 * and its one measure, the UTF-8 bytes of a value's canonical JSON: the bytes Temporal's JSON converter writes for it,
 * since key order does not change a length. Every module that checks a bound reads it here, and no value is raised
 * without reopening the owner-approved table (2026-08-17; the two raises of 2026-11-13, which the owner ratified, are stated there).
 *
 * A bound is checked on the candidate the kernel's step produced, before the host commits it, publishes its journal or
 * starts its work, so an overflow commits nothing; it is refused with `host.capacity.<bound>`, a host restriction,
 * never a meaning of the construct. Rollover triggers are no refusals: they make the Run continue as new.
 */
import { canonicalJson } from "./canonical-json.js";
import type { DerivedBytes } from "./port.js";

const KiB = 1_024;
const MiB = 1_024 * KiB;

export const chainCapacity = {
  /** Event History length at which a Run continues as new, unless the program's own budget is lower. */
  historyEvents: 8_000,
  historyBytes: 8 * MiB,
  /**
   * The Event History at which a Run takes no new input of a caller but one that frees it (`historySpent`), below
   * the 50 MiB and 51,200 Events at which Temporal ends it (`limit.historySize.error`, `limit.historyCount.error`).
   * Twice the triggers above, so that the main loop usually meets a trigger first, on an input still taken: a refused
   * Update wakes no condition (SDK 1.27.0, `worker-interface.ts`). No bound of what a Run writes between two looks of
   * the loop shows that it always does, so this is no reserve and no promise of a next Run (`historyFence`).
   */
  callerHistoryEvents: 16_000,
  callerHistoryBytes: 16 * MiB,
  /** Canonical bytes of the publication batches one Run retains. */
  retainedPublicationBytes: 2 * MiB,
  /**
   * The weight at which a Run continues as new: what a replay does again, `judgedWeightBytes` for each step and half a KiB for
   * each Event. A replay blocks every other Workflow of its Worker, and past 30 s its Task is lost. 7 MiB replay in 5 to 6 s
   * (calculated from Runs measured 2026-12-31). A sixteenth of the state is more than it costs, which was about a 24th.
   */
  runWeightBytes: 7 * MiB,
  /**
   * The weights at which a Run that cannot go on, since it waits for Activities, takes only what frees it: from the first on what
   * callers send and the Timers it set later, from the second on Messages, Signals and all its Timers too. The 4 MiB between them
   * are for the Timers set before the first, at most `pendingTimers`, so that they fire on their dates: 23 of them, if each
   * publishes `inputPublicationBytes` beside a full state, and the further ones then wait as those set later do. On a development computer
   * 1,900 steps beside 241 KiB of state, 35 MiB, replayed in 13.6 s, 0.39 s for each MiB (2026-12-31, the SDK's own replay without
   * a server); a slow machine takes about 1.6 times as long, so the second mark and what may follow it, some 30 MiB, stay below
   * 20 s of the 30 s of a Task (`instanceTaskTimeout`).
   */
  callerWeightBytes: 17 * MiB,
  populationWeightBytes: 21 * MiB,
  updatesPerRun: 1_500,
  /**
   * The Updates at which a Run turns its population away too (`populationFence`). The 100 that are left of the 2,000 Temporal
   * takes (`history.maxTotalUpdates`) are for what ends the instance or withdraws an Activity under way, whoever sends it and at most 32, for the
   * answer to a population start and a delivery that an earlier Run took and the ingress repeats: each few in a Run. A
   * caller's repeat takes none of them, since it is turned away from `updatesPerRun` on.
   */
  populationUpdatesPerRun: 1_900,
  /**
   * The bytes of Event History at which a Run turns a Message or a Signal away too (`deliveryFence`), each of which may leave
   * 64 KiB there. The rest up to the 50 MiB is for what frees the Run and for what nothing refuses, whose sum no bound
   * covers. The Events have no mark of their own for them: `populationUpdatesPerRun` stands for it, at about 15 Events for
   * a Message whose step throws a Signal (calculated 2026-12-31).
   */
  populationHistoryBytes: 32 * MiB,
  updatesInFlight: 8,
  /** Service steps with an Activity at a time; the further ones wait in a line (`effect-slots.ts`). */
  pendingActivities: 32,
  /**
   * The Timers that are due at a time and the jobs a firing runs, one whose incident is open left out. The delayed runs of
   * failed effects sleep beside them, only the `pendingActivities` due earliest, so up to 96 durable timers stand in one Run.
   */
  pendingTimers: 64,
  programBytes: 192 * KiB,
  /**
   * The UTF-8 bytes of a program's longest element identifier, as CIB's `ACT_ID_` columns are varchar(255): every
   * receiver of a population answer names its element, so the bound sizes those answers (CIB-LIM-0142). It covers
   * every identifier the host publishes, a sequence flow's and a referenced Message's, Interface's, Operation's or
   * Signal's too, which a job wait, a Message receiver's channel or a broadcast carries (`PopulationPort.publishedWithinBound`).
   * It counts UTF-8 bytes, not the canonical bytes the other bounds count, which escape a control character in 6: harmless,
   * since the program row bounds every identifier's canonical bytes too. A Message or Signal name is bounded in characters
   * by the kernel's `nameWithinBound` instead.
   */
  elementIdentifierBytes: 255,
  /**
   * The UTF-8 bytes of a command's identifier, as many as an instance's identity takes (`Kernel.Bounds.keyBytes`). The names of
   * the instances a command starts are derived of it, and each is hashed anew, so a long one makes one uninterrupted step of
   * hundreds of starts last seconds. The engine API refuses a longer one (`command-identifier.ts`); the identifiers that the
   * engine and the host form themselves are not judged, since one may hold an instance's identity beside other text.
   */
  commandIdentifierBytes: 1_024,
  startBytes: 64 * KiB,
  /** A caller's input, a population command, or a delivery or start the population derived. */
  stimulusBytes: 64 * KiB,
  /** The encoded kernel state without the last input's journal and intents (`kernel-port.ts`, `encodeState`). */
  stateBytes: 256 * KiB,
  /** One pair of an input's publication, its execution and its occurrence batch together (`publication.ts`, `pairsOf`). A single micro-step over it is refused, but for a cancellation's. */
  publicationBatchBytes: 64 * KiB,
  /** All pairs of one input together: a longer input is refused. */
  inputPublicationBytes: 160 * KiB,
  /**
   * What a cancellation may publish instead, however its pairs are cut: it is the way out of an instance, and ends it in one
   * micro-step that names every open step with the instance's identifier. Of an instance as large as its state may be, with an
   * identifier of 1,024 characters, that is 0.5 MB (measured 2027-01-01). Such a pair fills a Query's answer of its own, and
   * Temporal takes 2 MB there. One such answer and no second stands in the answer of a Workflow Task, which Temporal takes
   * up to 4 MiB and ends the Workflow beyond (TD-014): Server 1.31.2 lets one Query of a Workflow wait for its Task
   * (`history.MaxBufferedQueryCount`). What else stands there is counted in `task-answer-bytes.test.ts`.
   */
  cancellationPublicationBytes: 1 * MiB,
  /**
   * The units of one input's closure the host has the kernel run at most, for a program whose every unit publishes a
   * transition (`programWithinHost`). No input publishes nearly as many, so it is refused by the row above in any case; run
   * to the kernel's own bound first, it can outlast the 5 s that the SDK gives a Workflow Task's code, and Temporal
   * repeats such a Task until one is in time. Whoever raises that row judges this value again (`closure-units.test.ts`).
   */
  closureUnits: 10_000,
  /** An answer to a Query, but for a page with a cancellation's pair (`cancellationPublicationBytes`). */
  queryBytes: 192 * KiB,
  effectRequestBytes: 64 * KiB,
  /** An effect's protocol and operation together, as they stand in the name of its handler's Task Queue (`handler-queue.ts`). */
  handlerKeyBytes: 720,
  effectResultBytes: 64 * KiB,
  /** The whole Continue-As-New argument of a process chain or of the population ingress. */
  continuationBytes: 448 * KiB,
} as const;

/**
 * The time of one Workflow Task of an instance, set at its start; every Run that continues the chain keeps it. A Worker that
 * does not hold a Run replays it within its first Task, and in Temporal's own 10 s one of 13,000 Events was accepted at
 * the fifth attempt only, a minute later (28 December 2026; owner's decision of that day). The price: an instance whose Worker
 * dies during a Task stands still for up to as long, and so it does between two attempts of a Task that keeps failing, since
 * the SDK reports the first failure alone and lets the later attempts run out. The SDK's 5 s for each uninterrupted piece of
 * code stay as they are.
 */
export const instanceTaskTimeout = "30s";

/**
 * The same of a population's ingress, which every start and every Message passes through (owner's decision of 2 January 2027).
 * On an eighth of a processor and with a hundred instances waiting, each of four Worker restarts lost the ingress's Tasks at
 * Temporal's own 10 s, and no start and no Message was answered within three minutes; at 30 s none of four did. The price: a
 * Worker that dies during a step of the ingress holds all starts and Messages up for as long.
 */
export const ingressTaskTimeout = "30s";

/** The refused bounds; each value is its refusal code's last segment. */
export enum CapacityBound {
  Program = "program",
  ElementIdentifier = "elementIdentifier",
  CommandIdentifier = "commandIdentifier",
  Start = "start",
  Stimulus = "stimulus",
  State = "state",
  PublicationBatch = "publicationBatch",
  EffectRequest = "effectRequest",
  /** A Script's request under the same limit, apart because the script can be written to need less (`script-variables.ts`). */
  ScriptRequest = "scriptRequest",
  HandlerKey = "handlerKey",
  PendingTimers = "pendingTimers",
  EffectResult = "effectResult",
  /** What a step throws to the population, as its receivers would be handed it: a delivery is a stimulus, a start a start. */
  HandOff = "handOff",
  Continuation = "continuation",
  History = "history",
  Updates = "updates",
  UpdatesInFlight = "updatesInFlight",
}

export const capacityCodePrefix = "host.capacity.";

export function capacityCode<Bound extends CapacityBound>(bound: Bound): `${typeof capacityCodePrefix}${Bound}` {
  return `${capacityCodePrefix}${bound}`;
}

/** Who refuses a request under a bound: an instance's process chain, or its population's ingress. */
export enum Refuser {
  Chain = "chain",
  Ingress = "ingress",
}

/**
 * Whose refusal under a bound time alone ends, `null` where only another request, or none, would be taken: a chain's
 * fences open as its Updates answer and its Run continues as new, which waits for the Activities in flight. The
 * continuation bound differs by refuser. A chain refuses a step whose own result is too large, which every repeat meets
 * again; an ingress refuses for the room its queue, ledger or rollover takes at that moment, since what it always holds
 * leaves room for the largest request (`population-capacity.test.ts`). `endsByItself` (`not-taken.ts`) reads this table
 * with the population's own codes.
 */
export const passingRefuser: Readonly<Record<CapacityBound, Refuser | null>> = {
  [CapacityBound.Program]: null,
  [CapacityBound.ElementIdentifier]: null,
  [CapacityBound.CommandIdentifier]: null,
  [CapacityBound.Start]: null,
  [CapacityBound.Stimulus]: null,
  [CapacityBound.State]: null,
  [CapacityBound.PublicationBatch]: null,
  [CapacityBound.EffectRequest]: null,
  [CapacityBound.ScriptRequest]: null,
  [CapacityBound.HandlerKey]: null,
  [CapacityBound.PendingTimers]: null,
  [CapacityBound.EffectResult]: null,
  [CapacityBound.HandOff]: null,
  [CapacityBound.Continuation]: Refuser.Ingress,
  [CapacityBound.History]: Refuser.Chain,
  [CapacityBound.Updates]: Refuser.Chain,
  [CapacityBound.UpdatesInFlight]: Refuser.Chain,
};

/** The UTF-8 length of `text`, counted without encoding it; a lone surrogate counts as the three bytes of U+FFFD. */
export function utf8Bytes(text: string): number {
  let bytes = 0;
  for (let i = 0; i < text.length; i += 1) {
    const unit = text.charCodeAt(i);
    if (unit < 0x80) bytes += 1;
    else if (unit < 0x800) bytes += 2;
    else if (unit >= 0xd800 && unit <= 0xdbff && i + 1 < text.length &&
        text.charCodeAt(i + 1) >= 0xdc00 && text.charCodeAt(i + 1) <= 0xdfff) {
      bytes += 4;
      i += 1;
    } else bytes += 3;
  }
  return bytes;
}

/**
 * How many bytes `canonicalJson` writes for `value`, counted without its sorted copy, since no order of names changes the length.
 * It counts also where `canonicalJson` itself would run out of stack, so it guards nobody against depth (`nestsTooDeep`).
 * A chain measures its whole state so after every step, also of a rebuild: with 220 KiB of state the sorting took more than a
 * quarter of a step's time (2026-12-31).
 */
export function canonicalBytes(value: unknown): number {
  return utf8Bytes(JSON.stringify(value));
}

/** The bounds of what a caller sends, each judged by the caller's client and again by the Workflow that takes it. */
const sentBytes = {
  [CapacityBound.Program]: chainCapacity.programBytes,
  [CapacityBound.Start]: chainCapacity.startBytes,
  [CapacityBound.Stimulus]: chainCapacity.stimulusBytes,
} as const;
type SentBound = keyof typeof sentBytes;

/** Whether what takes `bytes` is over `bound`; exactly at it, it is taken. */
export function overSent(bound: SentBound, bytes: number): boolean {
  return bytes > sentBytes[bound];
}

/**
 * The code that refuses `value` as over `bound`, `null` for one that is not. Whoever sends it asks first, since the Workflow's
 * refusal comes too late for one of megabytes: the answer of a Workflow Task repeats every Update that came with it, a refused
 * one too, and Temporal ends the Workflow when that answer passes 4 MiB (TD-014). The Workflow asks again, as it cannot know who sent it.
 */
export function oversized<Bound extends SentBound>(bound: Bound, value: unknown): `${typeof capacityCodePrefix}${Bound}` | null {
  return overSent(bound, canonicalBytes(value)) ? capacityCode(bound) : null;
}

/** `oversized` of a caller's start: its program, then its stimulus. */
export function oversizedStart({ program, start }: { readonly program: unknown; readonly start: unknown }): string | null {
  return oversized(CapacityBound.Program, program) ?? oversized(CapacityBound.Start, start);
}

/**
 * The canonical bytes of an object whose members' values measure `members`, without encoding it again: braces, each
 * quoted key and colon, and the commas between members. A member measured `undefined` is absent, as JSON omits it.
 */
export function objectBytes(members: Readonly<Record<string, number | undefined>>): number {
  const present = Object.entries(members).filter((entry): entry is [string, number] => entry[1] !== undefined);
  const content = present.reduce((sum, [key, value]) => sum + utf8Bytes(JSON.stringify(key)) + 1 + value, 0);
  return 2 + content + Math.max(0, present.length - 1);
}

/** What a process chain's committed candidate would hand Temporal, each measured. */
export interface ChainMeasures {
  readonly stateBytes: number;
  /** All pairs of batches that the candidate publishes, together; 0 when its journal is empty. */
  readonly batchBytes: number;
  /** The largest of them. */
  readonly largestPairBytes: number;
  /** Whether the candidate cancels its instance. */
  readonly cancels: boolean;
  /** The requests of all the candidate's open effects but Scripts, those that wait for a slot included, under durable scheduling; empty otherwise. */
  readonly activityRequestBytes: readonly number[];
  /** Those of its Scripts, likewise. */
  readonly scriptRequestBytes: readonly number[];
  /** The effects among them whose handler no Worker can register (`handlerKeyRefusal`), over `handlerKeyBytes` or no text. */
  readonly unservableHandlers: number;
  /** Of each Signal it throws to the population, the largest inputs that are derived of it. */
  readonly handedOn: readonly DerivedBytes[];
  /** The durable Timers its open waits need, under durable scheduling; 0 otherwise. */
  readonly timers: number;
  readonly continuationBytes: number;
}

/** Whether an input is refused for what it publishes: its pairs together are over their bound, or one is, which then holds a single micro-step. */
export function publishesTooMuch({ batchBytes, largestPairBytes, cancels }: Pick<ChainMeasures, "batchBytes" | "largestPairBytes" | "cancels">): boolean {
  if (cancels) return batchBytes > chainCapacity.cancellationPublicationBytes;
  return batchBytes > chainCapacity.inputPublicationBytes || largestPairBytes > chainCapacity.publicationBatchBytes;
}

/** The first bound the candidate exceeds, in this order, or `null` when it fits every one. */
export function chainRefusal(measures: ChainMeasures): CapacityBound | null {
  if (measures.stateBytes > chainCapacity.stateBytes) return CapacityBound.State;
  if (publishesTooMuch(measures)) return CapacityBound.PublicationBatch;
  if (measures.activityRequestBytes.some((bytes) => bytes > chainCapacity.effectRequestBytes)) return CapacityBound.EffectRequest;
  if (measures.scriptRequestBytes.some((bytes) => bytes > chainCapacity.effectRequestBytes)) return CapacityBound.ScriptRequest;
  if (measures.unservableHandlers > 0) return CapacityBound.HandlerKey;
  if (measures.handedOn.some(({ delivery, start }) => delivery > chainCapacity.stimulusBytes || start > chainCapacity.startBytes)) return CapacityBound.HandOff;
  if (measures.timers > chainCapacity.pendingTimers) return CapacityBound.PendingTimers;
  if (measures.continuationBytes > chainCapacity.continuationBytes) return CapacityBound.Continuation;
  return null;
}

/** What a Run has used of Event History, Updates and retained publication. */
export interface RunUsage {
  readonly historyEvents: number;
  readonly historyBytes: number;
  readonly continueAsNewSuggested: boolean;
  readonly updates: number;
  readonly retainedPublicationBytes: number;
  /** The sum of `judgedWeightBytes` (`run-weight.ts`) over the steps that this Run judged and a replay judges again. */
  readonly stepWeightBytes: number;
}

/** What one step beside a state of `stateBytes` weighs that published `batchBytes`. */
export function stepWeightBytes(stateBytes: number, batchBytes: number): number {
  return batchBytes + Math.ceil(stateBytes / 16);
}
/** What an Event weighs. */
const eventWeightBytes = 512;

/** What a replay of the Run does again. */
function weightOf({ stepWeightBytes, historyEvents }: Pick<RunUsage, "stepWeightBytes" | "historyEvents">): number {
  return stepWeightBytes + historyEvents * eventWeightBytes;
}

/** What the marks of a Run's history are read of. The Run's weight belongs to it, as what a replay of the history costs. */
type HistoryUsage = Pick<RunUsage, "historyEvents" | "historyBytes" | "stepWeightBytes">;

/**
 * Whether the Run's Event History leaves no more room for a caller's input. Who is refused at this mark and at those of the
 * fences below stands in `run-room.ts`, and only that module asks a fence.
 */
export function historySpent(usage: HistoryUsage): boolean {
  return usage.historyEvents >= chainCapacity.callerHistoryEvents || usage.historyBytes >= chainCapacity.callerHistoryBytes ||
    weightOf(usage) >= chainCapacity.callerWeightBytes;
}

/**
 * Whether the Run should continue as new: the SDK suggests it, or Event History reaches `eventBudget` (the program's
 * budget, never above `historyEvents` unless a test overrides it) or `historyBytes`, or the mark at which callers are
 * turned away, or the Run weighs `runWeightBytes`, or it accepted `updatesPerRun` Updates, or a further input of up to
 * `inputPublicationBytes` could take the retained publication past its bound.
 * Detection follows an activation, so a Run may overshoot a trigger by the work it drains before it rolls over.
 */
export function rolloverDue(usage: RunUsage, eventBudget: number): boolean {
  return usage.continueAsNewSuggested ||
    usage.historyEvents >= eventBudget ||
    usage.historyBytes >= chainCapacity.historyBytes ||
    historySpent(usage) ||
    weightOf(usage) >= chainCapacity.runWeightBytes ||
    usage.updates >= chainCapacity.updatesPerRun ||
    usage.retainedPublicationBytes + chainCapacity.inputPublicationBytes > chainCapacity.retainedPublicationBytes;
}

/**
 * Whether a chain's Run continues as new: a trigger fired (`rolloverDue`) after the Run took something from outside.
 * `taken` counts the start it committed, the Updates it accepted and the arrivals it handled, whatever came of them,
 * since each fills its history. A fresh Run has taken nothing, so a trigger it meets at once, such as a budget below its
 * own history, cannot chain Runs without end: nothing bounds how many Runs a chain has. What a Run does by itself is not
 * counted, an offer to the ingress included, since every Run offers what it carries again; of its own Timers for those
 * offers only every `timersPerRun`th is, and each once the history is spent (`historySpent`).
 */
export function chainRolloverDue(taken: number, usage: RunUsage, eventBudget: number): boolean {
  return taken > 0 && rolloverDue(usage, eventBudget);
}

/** The event budget of a program whose own budget is `derived`: the table's trigger caps it unless a test overrides it. */
export function eventBudget(derived: number, override: number | null): number {
  return override ?? Math.min(derived, chainCapacity.historyEvents);
}

/**
 * The refusal of a caller's Update before Temporal accepts it: a Run that accepted `updatesPerRun` Updates takes no more
 * until it rolls over, but for an input that frees it (`fullRun`), and `placeFence` bounds those that run at once.
 */
export function updateFence(accepted: number, inFlight: number): CapacityBound | null {
  return accepted >= chainCapacity.updatesPerRun ? CapacityBound.Updates : placeFence(inFlight);
}

/**
 * The refusal of a new delivery, but for one that frees the Run (`refusedByFull`), and of a wake before Temporal accepts it, which so costs the Run no Update. A Run comes this far
 * only while something it waits for keeps it from continuing as new, and the whole population would wait with it for an answer.
 */
export function populationFence(accepted: number): CapacityBound.Updates | null {
  return accepted >= chainCapacity.populationUpdatesPerRun ? CapacityBound.Updates : null;
}

/** The mark at which a Run turns a new Message or Signal away: `populationFence` or, once it took something (`historyFence`), the bytes or the weight of its history. */
export function deliveryFence(taken: number, usage: RunUsage): CapacityBound.Updates | CapacityBound.History | null {
  return populationFence(usage.updates) ?? timerFence(taken, usage, false);
}

/**
 * The mark at which a Timer of the Run waits that does not free it, the first for one set `late`, after the Run had passed that,
 * else the second. By bytes and weight alone: a firing takes no Update, and 21 MiB are at most 43,008 of the 51,200 Events at
 * which Temporal ends a Run.
 */
export function timerFence(taken: number, usage: HistoryUsage, late: boolean): CapacityBound.History | null {
  const [bytes, weight] = late ? [chainCapacity.callerHistoryBytes, chainCapacity.callerWeightBytes]
    : [chainCapacity.populationHistoryBytes, chainCapacity.populationWeightBytes];
  return taken > 0 && (usage.historyBytes >= bytes || weightOf(usage) >= weight) ? CapacityBound.History : null;
}

/** At most `updatesInFlight` caller Updates, a `settle` included, run at once. */
export function placeFence(inFlight: number): CapacityBound | null {
  return inFlight >= chainCapacity.updatesInFlight ? CapacityBound.UpdatesInFlight : null;
}

/**
 * The refusal of a caller's new input before Temporal accepts it, once the Run's Event History is spent. `usage` is what the
 * last activation began with, so the Updates of one activation may pass the mark together. A Run that took nothing yet
 * refuses nothing, or a chain whose Runs begin past the mark would take no input ever again. Only the refusal is enforced.
 * The Run is due to continue as new wherever this refuses (`chainRolloverDue`), but a refusal does not wake its main loop,
 * so a Run that jumped past the mark stands there until something it accepts, or an arrival, does.
 */
export function historyFence(taken: number, usage: HistoryUsage): CapacityBound | null {
  return taken > 0 && historySpent(usage) ? CapacityBound.History : null;
}

/** The mark that makes a Run full for a caller's new input, which it then takes only when that ends its instance or withdraws an Activity under way (`workflow-host.ts`, `freesRun`). */
export function fullRun(taken: number, usage: RunUsage): CapacityBound | null {
  return usage.updates >= chainCapacity.updatesPerRun ? CapacityBound.Updates : historyFence(taken, usage);
}

/** One page of a Query answer's canonical JSON text. */
export interface TextPage {
  /** The whole text's length in UTF-16 code units and a digest of it, so a reader joins pages of one answer only. */
  readonly length: number;
  readonly digest: string;
  readonly from: number;
  readonly text: string;
}

/** The bytes one code point of `text` at `at` takes inside a JSON string, and the code units it spans. */
function escaped(text: string, at: number): readonly [number, number] {
  const unit = text.charCodeAt(at);
  if (unit >= 0xd800 && unit <= 0xdbff && at + 1 < text.length) {
    const low = text.charCodeAt(at + 1);
    if (low >= 0xdc00 && low <= 0xdfff) return [4, 2];
  }
  if (unit === 0x22 || unit === 0x5c) return [2, 1];
  if (unit < 0x20 || (unit >= 0xd800 && unit <= 0xdfff)) return [utf8Bytes(JSON.stringify(text[at]).slice(1, -1)), 1];
  return [utf8Bytes(text[at] ?? ""), 1];
}

/** The longest prefix of `text` in whole code points that takes at most `bytes` inside a JSON string. */
export function textWithin(text: string, bytes: number): string {
  let room = bytes;
  let end = 0;
  while (end < text.length) {
    const [taken, units] = escaped(text, end);
    if (taken > room) break;
    room -= taken;
    end += units;
  }
  return text.slice(0, end);
}

/** A 32-bit FNV-1a digest of `text`'s code units: it tells two texts apart that no one forges, never for security. */
export function digestOf(text: string): string {
  let hash = 0x811c9dc5;
  for (let i = 0; i < text.length; i += 1) {
    hash ^= text.charCodeAt(i);
    hash = Math.imul(hash, 0x01000193) >>> 0;
  }
  return hash.toString(16).padStart(8, "0");
}

/**
 * The page of `value`'s canonical JSON text from code unit `from`: the largest prefix of whole code points whose page
 * stays within `queryBytes`. A Query answer that could exceed the bound travels as these pages; `readPages` joins them.
 */
export function textPage(value: unknown, from: number): TextPage {
  const whole = canonicalJson(value) ?? "null";
  const page = { length: whole.length, digest: digestOf(whole), from, text: "" };
  return { ...page, text: textWithin(whole.slice(from), chainCapacity.queryBytes - canonicalBytes(page)) };
}

/**
 * The value `read` pages out, joined from its pages; an answer that changed between two pages is read again from the
 * start, at most `attempts` times, after which the change is an infrastructure fault.
 */
export async function readPages(read: (from: number) => Promise<TextPage>, attempts = 3): Promise<unknown> {
  for (let attempt = 0; attempt < attempts; attempt += 1) {
    const first = await read(0);
    let text = first.text;
    let consistent = true;
    while (text.length < first.length) {
      const next = await read(text.length);
      if (next.digest !== first.digest || next.length !== first.length || next.text.length === 0) {
        consistent = false;
        break;
      }
      text += next.text;
    }
    if (consistent) return JSON.parse(text) as unknown;
  }
  throw new Error(`the paged answer changed in each of ${String(attempts)} reads`);
}
