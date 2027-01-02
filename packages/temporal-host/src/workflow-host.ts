/**
 * The one generic Workflow that hosts a process instance on the kernel. It holds the kernel state, applies every
 * input through the kernel's `step`, and drives timers and Activities from the host view alone; it never interprets
 * BPMN. Temporal facts (Run IDs, Workflow Tasks, Activity attempts, retries, Event History) never reach the kernel:
 * an Activity's transport failures are retried by Temporal, and only its business result becomes an input.
 *
 * Inputs arrive as Updates whose validators run the kernel on the current state, so a rejected input is refused
 * before it enters Event History and never changes state. Host arrivals (a due timer, an Activity's result or its failure
 * for good) are queued as they resolve and applied one at a time in that recorded order (`nextArrival`), which is the
 * schedule the kernel sees. One whose wait is gone from the host view (it closed first) is stale and is dropped. The
 * kernel's refusal of any other, a rejection included, holds its step, as a failure for good does (`held-steps.ts`): the
 * instance goes on, and the step rests until a person releases it. Dropped, it would be a stop nobody sees, and whatever
 * input commits next would start the effect again, calling its handler by accident.
 *
 * Under durable scheduling every input the host applies carries Workflow time in epoch milliseconds as its logical time,
 * never one before the state's own (`hostInstant`), which absolute Date and Cron Timers need; the kernel advances its clock
 * to it. A caller's stimulus that states its own time is refused (`hostOwnsLogicalTime`) rather than overridden. Under
 * external scheduling the caller's stimuli keep the logical times they state, since a scenario's times are its explicit
 * inputs.
 *
 * The Run continues as new once a rollover trigger fires (`capacity.ts`, `rolloverDue`: Event History against the budget
 * derived from the program's requirements and the table's trigger, history bytes, the weight of its steps, accepted
 * Updates, retained publication): it stops starting Activities, but for released steps, waits until none is in flight, no arrival is queued and every Update
 * handler has finished, and carries `{program, state, publication cursor}` and what it owes. Durable timers do not cross
 * Runs; the next Run re-arms them from the carried state at their remaining logical delay. The wait of a failed effect
 * for its next run's due time is such a timer, not an Activity in flight, so it holds no draining Run. An Activity whose
 * transport fails is in flight for as long as Temporal retries it; meanwhile the Run fills, and past a mark it turns
 * callers' new inputs away (`run-room.ts`), but for one that ends the instance or withdraws such an Activity. A chain has as
 * many Runs as it needs; each continues as new only once it took something (`chainRolloverDue`), and everything it must
 * carry was judged beforehand.
 *
 * At most `pendingActivities` effects have an Activity at a time, each in a slot that comes back if no Worker takes it, and the
 * others wait in a line (`effect-slots.ts`). An Activity that ends may free a slot without a commit, so the work is planned
 * again after each.
 *
 * Every committed candidate is first judged against the chain's capacity bounds (`chain-candidate.ts`), so an overflow
 * commits, publishes and starts nothing: a caller's Update is refused in its validator, a population delivery or start
 * fails with the bound's code, and a host arrival leaves its step held.
 *
 * Under a population scope the instance registers its open Message and Signal waits' addresses with the population
 * ingress whenever they change, one Activity at a time from the main loop, and clears them when it ends or halts. That
 * registration is a barrier: an input's Update returns only once the registry acknowledged exactly the addresses then due,
 * none for an ended or halted instance, and no registration is outstanding, and a start's caller waits on the `settle`
 * Update it sends with the start, which also waits for the ingress's answer to the start's Signals, so a population
 * command sent after the caller saw the commit finds them and follows them. The ingress itself waits for no registration:
 * a delivery and a population start answer in the Workflow Task that commits and hand it over (`Told`). From then on the
 * chain counts what the registry holds as unsure until its own registration of what is due settles it.
 *
 * The Signals a committed input throws are handed to the ingress after the registration, one emit at a time in commit
 * order. An emit the ingress cannot hold is deferred: the ingress keeps it in arrival order and accepts it once room
 * frees, and the chain keeps it in its carry until it settles. The input's Update waits for the ingress's answer,
 * accepted or deferred, never for room (`emit-offers.ts`): behind a deferral the ingress refuses every later command and
 * defers every later emit, so no input overtakes it. Every held emit counts in the continuation bound of each later
 * candidate (`judge`), so a commit the chain could not carry beside them is refused before it commits. An ingress Run
 * that continues as new hands its deferred emits back (`emitWake`), and the chain offers exactly those to the next Run;
 * one that missed that word offers them by its own Timer.
 *
 * No deadlock: an offer is one Activity whose ingress handler answers at once, and no handler of the chain waits for
 * room. A Run draining for Continue-As-New still registers and offers whatever a handler waits on, a commit made during
 * the drain included, before it ends. The ingress fan-out waits on a chain's `populationDeliver`, which waits on nothing
 * of the ingress. Temporal's per-execution Update limits hold too: at
 * most `updatesInFlight` caller Updates and `settle`s run at once and the ingress sends one Update at a time, so a
 * hand-back's wake finds one of the ten in-flight slots; and a Run continues as new by its Update count whether or not it
 * committed (`chainRolloverDue`).
 *
 * A release permits one more attempt of a held step in the turn that takes it: a firing is judged, an effect's Activity
 * scheduled, and the receipt returned, so no released step ever waits for the main loop. It is no input and waits for no
 * registration and no answer of the ingress, which the main loop sees to after it. Its handler is installed last.
 *
 * An ended or halted instance keeps its Workflow until the ingress settled every Signal it threw: the ingress accepts a
 * hand-off by reference and reads the Signals from the chain, so the chain alone holds them. Until then it continues as
 * new like any other, its halt carried.
 */
import {
  ActivityFailure,
  TimeoutFailure,
  ApplicationFailure,
  CancellationScope,
  allHandlersFinished,
  condition,
  continueAsNew,
  currentUpdateInfo,
  isCancellation,
  log as workflowLog,
  proxyActivities,
  proxyLocalActivities,
  scheduleActivity,
  setHandler,
  sleep,
  workflowInfo,
  type ActivityOptions,
} from "@temporalio/workflow";

import { effectActivityOptions, refusableRetry, scriptActivityOptions, transportRetry } from "./activity-retry.js";
import {
  ArrivalKind,
  applyInput,
  arrivalCommandId,
  arrivalInput,
  assertNever,
  attemptRecord,
  awaited,
  clockStimulus,
  decodeRouted,
  historyBudget,
  hostInstant,
  hostOwnsLogicalTime,
  hostScheduled,
  hostScheduledInput,
  hostWork,
  mayRoll,
  nextArrival,
  planHost,
  readOrRefusal,
  timerDelayMs,
  WorkKind,
  type Arrival,
  type EffectRun,
  type InputArrival,
  type ReadOrRefused,
} from "./host-machine.js";
import { unansweredType } from "./handler-failures.js";
import { handlerQueue, intakeQueue, scriptQueue, waitingQueue } from "./handler-queue.js";
import { answerSignal, askQuery, asksQuery, canAnswerSignal, deliverSignal, entriesSignal, inPieces, isLater, renewSignal, storedSignal, summonSignal, wordAnswerSignal, wordSignal, type AskAnswer, type DeliverMessage, type DeliveryAnswer, type EntriesMessage, type PutId, type IntakeActivities, type IntakeLocalActivities, type WordAnswer } from "./intake.js";
import { told as said, toldAtLast, wordMs } from "./intake-workflows.js";
import { canonicalJson } from "./canonical-json.js";
import {
  CapacityBound,
  canonicalBytes,
  capacityCode,
  eventBudget,
  chainRolloverDue,
  oversized,
  textPage,
  type RunUsage,
} from "./capacity.js";
import { InputOrigin, answerIn, derivedRefusal, heldOf, judgeCommitted, noCarry, startBound, successorCarry, withDelivery, type ChainFrame, type HeldCarry, type Judged, type PopulationOrigin } from "./chain-candidate.js";
import { LoanEnd, givenBack, lend, linedUp, loanTerms, slotsOf, type EndedLoan, type Line, type Loan, type LoanTerms } from "./effect-slots.js";
import { arrivalCause, carriedHolds, changesHeld, heldStepChanged, heldSteps, noHolds, openedHolds, openedLine, malformedRelease, readsAsRelease, releasedWork, rememberedReceipt, stillHeld, usableAnswer, withHold, withoutHold, type HoldCause, type Holds } from "./held-steps.js";
import { answeredInput, remembered, type RecordedInput } from "./input-ledger.js";
import { judgedOnce } from "./judged-once.js";
import { allAnswered, awaitsRoom, dueOffers, firstAgain, handedBack, noOffers, offerPauseMs, offered, timersPerRun, waitingAt } from "./emit-offers.js";
import type {
  EmitVerdict,
  EmitWake,
  OwedEmit,
  PopulationActivities,
  RegistrationRequest,
  Told,
  PopulationCarry,
  PopulationDelivery,
  PopulationScope,
  UnsettledEmit,
} from "./population-contract.js";
import {
  EffectResultKind,
  Route,
  type DecodedStimulus,
  type HostView,
  type JsonValue,
  type KernelPort,
  type PopulationPort,
  type PopulationStartStep,
  type PopulationStep,
  type ReachOutcome,
  type ScriptSource,
  type WaitEntryView,
  type WaitView,
} from "./port.js";
import {
  HoldReason,
  HoldReceived,
  RunKind,
  ResultKind,
  Scheduling,
  commandUpdate,
  deliverUpdate,
  earlierEmitOwed,
  effectResultUpdate,
  emitSettledSignal,
  emitWakeUpdate,
  hostViewQuery,
  pendingIntentsQuery,
  populationDeliverUpdate,
  populationMessageQuery,
  populationSignalQuery,
  populationStartOutcomeQuery,
  populationStartedUpdate,
  registrationRefusedSignal,
  observationQuery,
  taskObservationQuery,
  stateQuery,
  publicationQuery,
  recordedAnswerQuery,
  releaseHoldUpdate,
  rejectionType,
  settleUpdate,
  startNotCommitted,
  snapshotView,
  timerFireUpdate,
  malformedEffectResult,
  owedSignals,
  runGoesOn,
  unsupportedScriptFormat,
  workflowClosed,
  type CommandResult,
  type Halt,
  type DeliveryRefusalCode,
  type FullRunDetail,
  type HoldRelease,
  type HostActivities,
  type HostConfig,
  type HostSnapshot,
  type PopulationUpdate,
  type ProcessResult,
  type ReleaseReceipt,
  type ProgramVerdict,
  type RunProcessArgs,
} from "./protocol.js";
import { Room, WayIn, freeingMark, runRoom, type Outright, type RoomUse } from "./run-room.js";
import { judgedWeightBytes, type RefusedStep } from "./run-weight.js";
import { distinctAddresses, registrationSupersededCode, type RegistrationRefusalCode, type RegistrationVerdict, type WaitAddress } from "./population-registry.js";
import { packMessageScan, packReceivers } from "./population-scan.js";
import type { TaskObservation } from "./process-port.js";
import { initialCursor, openLog, readPage } from "./publication.js";
import { takenAway, waitingTimers, type TimerArrival } from "./waiting-timers.js";
import { heldBack, toldWaiting, type HeldBack } from "./waiting-told.js";
import { internStrings } from "./wire-codec.js";

/** The kernel's status name for an instance that has not ended (`Kernel.InstanceStatus.statusName`). */
const running = "running";

const hasEnded = (view: HostView): boolean => view.status !== running;

function rejection(code: string, ...details: unknown[]): ApplicationFailure {
  return ApplicationFailure.create({ message: code, type: rejectionType, nonRetryable: true, details });
}
/** The refusal of a delivery, whose code says what the ingress does then (`deliveryRefusal`). */
const deliveryRefused = (code: DeliveryRefusalCode, detail: OwedEmit | ReachOutcome): ApplicationFailure => rejection(code, detail);

/**
 * Why a non-retryable failure of an effect's Activity holds its step, once its turn comes while its wait is open. Temporal
 * hands the Workflow an `ActivityFailure` whose message is the server's "Activity task failed" and whose cause is the
 * Activity's own refusal, so the refusal is read from the cause, by its type. The text of a refusal stays in the Run's
 * Event History, since a handler wrote it at any length.
 */
export function effectFailureCause(error: unknown): HoldCause {
  const refusal = error instanceof ActivityFailure ? error.cause : error;
  if (!(refusal instanceof ApplicationFailure)) return { reason: HoldReason.Unknown, received: HoldReceived.Unknown };
  switch (refusal.type) {
    case capacityCode(CapacityBound.EffectResult): return { reason: HoldReason.AnswerTooLarge, received: HoldReceived.Answer };
    case malformedEffectResult: return { reason: HoldReason.AnswerUnreadable, received: HoldReceived.Answer };
    case unsupportedScriptFormat: return { reason: HoldReason.ScriptLanguage, received: HoldReceived.None };
    default: return { reason: HoldReason.StepFailed, received: HoldReceived.Failure };
  }
}

/**
 * What an Activity left that its Worker ended because the handler did not answer (`handler-errors.ts`), `null` for any other end. The
 * server takes such an end from the attempt that is under way alone, so none is once the Workflow hears of it.
 */
export function unanswered(error: unknown): { readonly handlerErrors: number } | null {
  const end = error instanceof ActivityFailure ? error.cause : undefined;
  if (!(end instanceof ApplicationFailure) || end.type !== unansweredType) return null;
  return { handlerErrors: attemptRecord(end.details?.[0])?.handlerErrors ?? 0 };
}

/** How the loan of a slot ended with the Activity that failed with `error`, `null` where the step has an end of its own. */
function endedLoan(error: unknown): EndedLoan | null {
  const [untook, silent] = [untaken(error), unanswered(error)];
  if (untook !== null) return { by: LoanEnd.Untaken, ...untook };
  return silent === null ? null : { by: LoanEnd.Unanswered, ...silent };
}

/**
 * What an Activity left that ended because no Worker took it while its slot was lent, `null` for any other end. Its
 * `handlerErrors` are `null` if none took an attempt before either. The server names the end of that attempt as the timeout's cause
 * (`AddActivityTaskTimedOutEvent`, Temporal Server 1.31.2), which the SDK's error has in its `failure` alone (1.27.0). A count in
 * the heartbeat details proves such an attempt as well, so that it is not lost with a server that names no cause.
 */
export function untaken(error: unknown): { readonly handlerErrors: number | null } | null {
  const end = error instanceof ActivityFailure ? error.cause : undefined;
  if (!(end instanceof TimeoutFailure) || end.timeoutType !== "SCHEDULE_TO_START") return null;
  return { handlerErrors: attemptRecord(end.lastHeartbeatDetails)?.handlerErrors ?? ((end.failure?.cause ?? null) === null ? null : 0) };
}

/** An answer to the population with no registration beside it. */
const alone = <O>(outcome: O): Told<O> => ({ outcome, handOver: null });

function commandResult(applied: Judged<unknown>, revision: number): CommandResult {
  return applied.committed
    ? { outcome: "committed", code: null, revision }
    : { outcome: applied.outcome, code: applied.code, revision };
}

/** The code of a population start whose Conditional predicate did not hold, so that no instance started. */
const conditionNotHeldCode = "conditional-start-not-held";


export function createRunProcess<P, S, I, M>(
  port: KernelPort<P, S, I>,
  population: PopulationPort<P, S, M>,
  terms: LoanTerms = loanTerms,
): (args: RunProcessArgs, verdict: ProgramVerdict) => Promise<ProcessResult> {
  return (args, verdict) => hostProcess(port, population, terms, args, verdict);
}

/** The program a Run is given, or the code that refuses it: the codec cannot read it, or the Worker says that admission refuses it. */
function judgedProgram<P, S, I>(port: KernelPort<P, S, I>, program: JsonValue, verdict: ProgramVerdict | undefined): ReadOrRefused<P> {
  if (verdict === undefined) throw new TypeError("the Worker that built this Workflow did not judge its program (`EngineWorker`)");
  // First, since the code may be the one a closed Run ended with, whose program this release cannot read.
  return verdict.refused !== null ? { refused: verdict.refused } : readOrRefusal("malformed-program", () => port.decodeProgram(program));
}

/**
 * Ends a starting Run whose program is refused, before the Run has any state. Whoever started it still gets an answer: a direct
 * start's `settle` that nothing committed, a population start its failure. A population start that finds the identity
 * taken by a direct one learns that too, from the closed Run as well.
 */
async function programRefused(args: Exclude<RunProcessArgs, { readonly kind: RunKind.Continue }>, code: string, failure: JsonValue): Promise<ProcessResult> {
  const outcome: ReachOutcome | null = args.kind === RunKind.PopulationStart ? { kind: "failed", failure } : null;
  setHandler(populationStartOutcomeQuery, (from) => textPage(outcome, from));
  setHandler(populationStartedUpdate, () => alone(outcome ?? { kind: "identityInUse" } as const));
  if (args.kind === RunKind.Start) setHandler(settleUpdate, () => { throw rejection(startNotCommitted); });
  await condition(allHandlersFinished);
  return { kind: ResultKind.Refused, code, populationStart: outcome };
}

async function hostProcess<P, S, I, M>(port: KernelPort<P, S, I>, populationPort: PopulationPort<P, S, M>, terms: LoanTerms, args: RunProcessArgs, verdict: ProgramVerdict): Promise<ProcessResult> {
  const config: HostConfig = args.config;
  const carried: PopulationCarry | null = args.kind === RunKind.Continue ? args.carry : null;
  /** What the chain holds beside its state, but for the addresses the registry holds and the callers' inputs. */
  let held: HeldCarry = carried === null ? noCarry : heldOf(carried);
  /** The callers' inputs that committed, in commit order (`input-ledger.ts`). */
  let inputs: readonly RecordedInput[] = carried?.inputs ?? [];
  const delivered = (deliveryId: string): ReachOutcome | undefined => held.deliveries.find(([known]) => known === deliveryId)?.[1];
  // Before anything ends the Run: the client asks every closed chain this, one whose program was refused included.
  setHandler(recordedAnswerQuery, (id, from) => textPage(answerIn({ deliveries: held.deliveries, inputs }, id), from));
  const received = judgedProgram(port, args.program, verdict);
  if ("refused" in received) {
    // A continued Run holds a running instance whose program an earlier Run took, so the Worker is what is wrong: a codec
    // or an admission that became stricter. A failing Workflow Task keeps the instance for a Worker that takes the program
    // again, where a refusal would end it and tell nobody.
    if (args.kind === RunKind.Continue) throw new TypeError(received.refused);
    return programRefused(args, received.refused, populationPort.capacityFailure(received.refused));
  }
  const program = received.read;
  const budget = eventBudget(historyBudget(port.requirements(program)), config.historyEventBudget);
  const frame: ChainFrame<P, S, I> = {
    port, populationPort, program, programBytes: canonicalBytes(args.program), config, population: args.population,
  };
  const durable = config.scheduling === Scheduling.Durable;
  /** The stimulus as the kernel receives it, `null` when it states a time the host owns. */
  const timed = (stimulus: JsonValue): JsonValue | null => durable ? clockStimulus(stimulus, instant()) : stimulus;

  const restored = (state: S): { readonly state: S; readonly view: HostView } => ({ state, view: port.hostView(program, state) });
  /**
   * The committed state and its host view; `null` until a start commits. A continued Run has its own from here on, before
   * any handler reads it: the SDK hands an Update that reached the Run before its first task to the handler as that is
   * installed (`setHandler`, SDK 1.27.0), and such a delivery would find no instance and count as missed.
   */
  let instance = args.kind === RunKind.Continue ? restored(port.decodeState(program, args.state)) : null;
  /** The logical time of an input the host applies now. */
  const instant = (): number => hostInstant(port, instance?.state ?? null, Date.now());
  let holds: Holds = args.kind === RunKind.Continue && instance !== null ? openedHolds(args.holds, instance.view) : noHolds;
  let line: Line = args.kind === RunKind.Continue && instance !== null ? openedLine(args.holds, instance.view) : new Map();
  /** The effects whose Activity is under way or answered and waiting for its turn. */
  const effects = new Map<string, CancellationScope>();
  /** The slot of each effect in `effects`, by its key; what was lent before is overwritten when it is lent again. */
  const loans = new Map<string, Loan>();
  /**
   * The effects that a release permitted in this Run and that had no slot since. They alone start in a Run that has to continue
   * as new: else a step a person just let go on would rest until the last Activity of others ended, with no hold left to show
   * it. Such a Run still ends, since each release starts one Activity and is refused past the Run's marks for callers (`WayIn.HoldRelease`).
   */
  const releases = new Set<string>();
  /** The service steps that this Run leaves to the next one. */
  let leftBack: HeldBack = new Map();
  /** The Timers that wait. */
  const madeUp = waitingTimers();
  const atWork = (key: string): boolean => effects.has(key) || holds.open.some(({ work }) => work.key === key);
  let log = openLog(args.kind === RunKind.Continue ? args.cursor : initialCursor);
  let halt: Halt | null = args.kind === RunKind.Continue ? args.halt : null;
  let commits = 0;
  /** The bytes of the present state, and what the steps weigh that this Run judged (`weigh`). */
  let stateBytes = args.kind === RunKind.Continue ? canonicalBytes(args.state) : 0;
  let stepsWeigh = 0;
  /** What the Run took from outside, the progress a rollover needs (`chainRolloverDue`). */
  let taken = 0;
  const scope: PopulationScope | null = args.population;
  /**
   * PROBE: what the parts by name are known to hold for the chain, by wait and name. An entry stands here once its part said so (rule 20),
   * and its `revision` is the chain's own when it was sent, which only commits move.
   */
  type Stored = { readonly text: string; readonly entry: WaitEntryView; readonly revision: number };
  // SDK 1.27.0 calls `startTime` the chain's, but gives the Run's (sdk-core `protos/mod.rs`, `start_time` of `InitializeWorkflow`), so the chain carries its own.
  const lived = (carried?.registeredAddresses ?? null) as unknown as { readonly life: number; readonly stored: (readonly [string, Stored])[] } | null;
  let life = lived?.life ?? Date.now();
  const stored = new Map<string, Stored>(lived?.stored ?? []);
  /** What a population start is answered: what the chain holds, or why this Run's committed nothing. */
  let startOutcome: ReachOutcome | null = held.startOutcome;
  const ended = (): boolean => instance === null || hasEnded(instance.view);
  /**
   * Whether the instance took its last input. Its Workflow may run on for the Signals it owes, which changes no answer:
   * a new input is told that the instance is closed, and a scan or a delivery finds nobody.
   */
  const over = (): boolean => instance !== null && (halt !== null || ended());
  let dueAt: { readonly of: unknown; readonly over: boolean; readonly entries: ReadonlyMap<string, Omit<Stored, "revision">> } | null = null;
  /** The entries that the parts should hold: none once the instance ended or halted. */
  const entriesDue = (): ReadonlyMap<string, Omit<Stored, "revision">> => {
    if (dueAt?.of !== instance || dueAt?.over !== over()) {
      const entries = scope === null || instance === null || over() ? [] : populationPort.waitEntries(instance.state, instance.view.addresses ?? []);
      dueAt = { of: instance, over: over(), entries: new Map(entries.map((entry) => [`${entry.wait} ${entry.name}`, { entry, text: canonicalJson(entry as unknown as JsonValue) }])) };
    }
    return dueAt.entries;
  };
  /** Whether a part has yet to say that it holds what the last commit opened or changed: until then nothing leaves the instance (rule 15). */
  const populationOwed = (): boolean => [...entriesDue()].some(([id, { text }]) => stored.get(id)?.text !== text);
  const removalOwed = (): boolean => [...stored.keys()].some((id) => !entriesDue().has(id));
  /** What the ingress answered this Run's offers (`emit-offers.ts`). */
  let offers = noOffers;
  /**
   * What a caller's input waits for: the registration, and the ingress's answer to every hand-off committed so far,
   * accepted or deferred. The ingress never refuses one, and a deferral holds no Update, since every later command waits
   * behind it at the ingress. A population Update waits for nothing: its step's Signals and its registration go back in its
   * answer (`told`).
   */
  const answerOwed = (): boolean => populationOwed() || !allAnswered(held.emits, offers);
  /** The answer to a population Update, which the probe's Messages do not use. */
  const told = <O>(outcome: O): Told<O> => alone(outcome);
  /** Halts the instance for a registration refused with `code`: it never keeps a wait no command can reach. One that is over keeps none. */
  const haltUnregistered = (code: RegistrationRefusalCode): void => {
    if (!over()) halt = { commandId: "host:population", outcome: "unsupported", code };
  };
  /**
   * The barrier before every answer to a caller's input: `answer`, taken in the turn in which nothing is `owed`. Waking says only that nothing
   * was owed when the condition was evaluated: a later job of the same activation may have committed since, and what one
   * wait brought may have been undone during the next, so the waiter looks again and one predicate names all it waits for.
   * An ended or halted chain owes the removal of its addresses, which the main loop makes before the Run ends, so the
   * barrier needs no other way out; a registration that fails for good fails the Run and its Updates.
   */
  const answeredOnce = async <T>(owed: () => boolean, answer: () => T): Promise<T> => {
    while (owed()) await condition(() => !owed());
    return answer();
  };
  /** Whether an emit waits to be offered. */
  const offerDue = (): boolean => scope !== null && dueOffers(held.emits, offers).length > 0;

  setHandler(observationQuery, (from) =>
    textPage(instance === null ? null : port.observation(program, instance.state), from));
  setHandler(taskObservationQuery, (task, names, from) => textPage((instance === null ? { state: null, values: null } : {
    state: port.observation(program, instance.state), values: port.taskValues(program, instance.state, task, names),
  }) satisfies TaskObservation, from));
  setHandler(stateQuery, (from) => textPage(instance === null ? null : port.encodeState(instance.state), from));
  /**
   * Whether the barrier held once since the start committed (`HostSnapshot.startAnswered`), which nothing takes back. A Run
   * continues as new only where nothing is owed, so every later one begins with it. A Query only reads it, since what a
   * Query finds out no replay knows. The SDK evaluates a waiting condition after every activation that may have changed
   * something (`tryUnblockConditionsAndMicrotasks`), so the one below sees each way to the barrier without naming it
   * where it is made: the start's commit when it owes nothing, the registry's acknowledgement of the addresses due or of
   * their removal, the ingress's answer to the last offer, and the settlement of that emit while its offer is still out
   * (`emitSettledSignal`).
   */
  let startAnswered = args.kind === RunKind.Continue;
  const confirmStart = (): void => { startAnswered = true; };
  // A cancelled Run ends as its main loop does; what it confirmed before stands.
  if (!startAnswered) condition(() => instance !== null && !answerOwed()).then(confirmStart, () => undefined);
  const scriptOf = (wait: WaitView): ScriptSource | null => port.scriptOf(program, wait);
  const isScript = (wait: WaitView): boolean => scriptOf(wait) !== null;
  /** What the snapshot tells of the steps of an instance that goes on: the held ones, those that wait, and those without a slot. */
  const toldSteps = (view: HostView): Pick<HostSnapshot, "holds" | "waitingSteps" | "lookAgainAtMs" | "slots"> => {
    const { told, heldBack: waits } = toldWaiting({ view, holds, owes: held.emits.length > 0, timers: madeUp, isOut: (key) => effects.has(key), back: leftBack });
    // A step that waits for the next Run needs no free slot.
    return { holds: heldSteps(holds, view, isScript), ...told, slots: slotsOf(line, view, (key) => atWork(key) || waits(key), Date.now()) };
  };
  setHandler(hostViewQuery, (from) => textPage({
    firstRunId: workflowInfo().firstExecutionRunId, startAnswered,
    revision: log.cursor.revision, view: instance === null ? null : snapshotView(instance.view), halt,
    owed: over() ? owedSignals(held.emits) : null, ...(over() || instance === null ? { holds: [], slots: { waiting: 0, givenBack: [] } } : toldSteps(instance.view)),
  } satisfies HostSnapshot, from));
  setHandler(populationSignalQuery, (question) => instance === null || over()
    ? { instanceId: null, receivers: packReceivers([]), refusesVariables: false }
    : {
        instanceId: populationPort.instanceIdOf(instance.state),
        receivers: packReceivers(populationPort.signalReceivers(program, instance.state, question.address, question.emitter)),
        refusesVariables: populationPort.refusesSignalVariables(program),
      });
  setHandler(populationMessageQuery, (publication) => packMessageScan(instance === null || over() ? { kind: "receivers", receivers: [] }
    : populationPort.messageReceivers(program, instance.state, publication)));
  // PROBE: a command's question (rule 7). What is not stored yet is not told, so the asker comes again (rule 15).
  const waitsFor = (name: string): readonly (readonly [wait: string, revision: number])[] =>
    [...stored].flatMap(([id, { entry, revision }]) => entry.name === name && entriesDue().has(id) ? [[entry.wait, revision] as const] : []);
  /** A stored word stays in the history until a step has read it. So what one Message makes throw is its refusal: a step that fails for it would fail for ever, and nothing else of the instance would go on. */
  const caught = <T>(look: () => T): T | { readonly kind: "refused"; readonly code: string } => { try { return look(); } catch { return { kind: "refused", code: "matching-failed" }; } };
  const asked = (name: string, publication: Parameters<typeof populationPort.messageReceivers>[2]): AskAnswer => {
    const own = instance;
    if (own === null || (!over() && populationOwed())) return { kind: "again" };
    if (over()) return { kind: "ended" };
    const waits = waitsFor(name);
    return caught<AskAnswer>(() => {
      const scan = populationPort.messageReceivers(program, own.state, publication);
      if (scan.kind === "refused") return { kind: "refused", code: "criteria-refused" };
      return { kind: "waits", life, revision: log.cursor.revision, waits, accepts: scan.receivers.map(([target, channel]) => [populationPort.waitOf(target), target, channel] as const) };
    });
  };
  setHandler(askQuery, asked);
  setHandler(asksQuery, (asks) => asks.map(([name, publication]) => asked(name, publication)));
  setHandler(pendingIntentsQuery, (revision, from) =>
    textPage(held.emits.find((emit) => emit.revision === revision)?.held ?? null, from));
  setHandler(populationStartOutcomeQuery, (from) => textPage(startOutcome, from));
  /** Every Update this Run accepted, which the table bounds per Run, and the caller inputs running now, `settle` included. */
  let accepted = 0;
  let inFlight = 0;
  const counted = <A extends unknown[], R>(handler: (...args: A) => Promise<R> | R) => async (...given: A): Promise<R> => {
    accepted += 1;
    taken += 1;
    const answer = handler(...given);
    noteEnd();
    return answer;
  };
  /** `handler` as one of the caller Updates the in-flight fence bounds. */
  const fenced = <A extends unknown[], R>(handler: (...args: A) => Promise<R>) => counted(async (...given: A): Promise<R> => {
    inFlight += 1;
    try {
      return await handler(...given);
    } finally {
      inFlight -= 1;
    }
  });
  /**
   * What a nearly full Run does with a new Update of its population, by its name, each its validator (`run-room.ts`).
   */
  const populationValidators = {
    emitWake: (_wake: EmitWake): void => { refuseWithoutRoom(runRoom[WayIn.Wake](used())); },
    populationDeliver: (sent: PopulationDelivery): void => { judgeDelivery(sent); },
    populationStart: (_reach: string): void => { refuseWithoutRoom(runRoom[WayIn.StartQuestion](used())); },
  } satisfies Record<PopulationUpdate, (given: never) => void>;
  const refuseWithoutRoom = (answer: Outright): void => {
    switch (answer.room) {
      case Room.Take: return;
      case Room.RefuseForNow:
      case Room.RefuseForGood: throw rejection(capacityCode(answer.mark));
      default: assertNever(answer);
    }
  };
  const usage = (): RunUsage => ({
    historyEvents: workflowInfo().historyLength,
    historyBytes: workflowInfo().historySize,
    continueAsNewSuggested: workflowInfo().continueAsNewSuggested,
    updates: accepted,
    retainedPublicationBytes: log.retainedBytes,
    stepWeightBytes: stepsWeigh,
  });
  const used = (): RoomUse => ({ ...usage(), taken, inFlight });
  const rolloverDue = (): boolean => chainRolloverDue(taken, usage(), budget);
  /**
   * What `rolloverDue` said as something came last that Event History holds. A condition reads this alone. What the SDK refreshes as a
   * Workflow Task begins already counts as it asks the conditions after an Update that is refused, if anything else came with that one. The
   * server drops the Update, so a rebuild asks later, and may send its commands in another order (`refused-input.test.ts`).
   */
  let mustEnd = false;
  const noteEnd = (): void => { mustEnd = rolloverDue(); };
  setHandler(emitSettledSignal, (revision) => {
    taken += 1;
    held = { ...held, emits: held.emits.filter((emit) => emit.revision !== revision) };
    noteEnd();
  });
  // A wake that is refused is not missed: the chain's own Timer offers again.
  setHandler(emitWakeUpdate, counted((wake: EmitWake) => {
    offers = handedBack(offers, wake);
  }), { validator: populationValidators.emitWake });
  setHandler(publicationQuery, (afterRevision, limit) => readPage(log, afterRevision, limit));
  /** Whether the Run's start committed nothing, so a `settle` waiting for it answers that it did not. */
  let notStarted = false;
  // A `settle` waits on the same barriers as a caller's input, so the same places bound it too: with at most one population
  // Update from the ingress at a time, a hand-back's wake always finds a free in-flight slot (Temporal allows ten). A
  // start's own `settle` arrives with it (Update-with-Start, `client.ts`) and is dispatched before any caller Update has
  // a handler, so it is never refused.
  setHandler(settleUpdate, fenced(async () => {
    await condition(() => instance !== null || notStarted);
    if (instance === null) throw rejection(startNotCommitted);
    return answeredOnce(answerOwed, () => {
      confirmStart();
      return log.cursor.revision;
    });
  }), { validator: () => { refuseWithoutRoom(runRoom[WayIn.Settle](used())); } });

  /** What a judgement of an Update depends on (`judgedOnce`). */
  const judgementStandsOn = (): readonly unknown[] => [currentUpdateInfo()?.id, instant(), instance, log, held, holds];
  /**
   * Counts a step that the Run judged, `null` for a delivery that found nobody, before it is committed or dropped. Never in a
   * validator, which no replay runs: the handler counts what its validator judged.
   */
  const weigh = (judged: Judged<S> | RefusedStep | null): void => {
    stepsWeigh += judgedWeightBytes({ stateBytes, openWaits: instance?.view.openWaits.length ?? 0 }, judged);
  };
  /** One input through the kernel, judged against the chain's bounds; nothing is committed. */
  const judge = (commandId: string, input: I): Judged<S> => {
    const applied = applyInput(port, program, instance?.state ?? null, input);
    if (!applied.committed) return applied;
    return judgeCommitted(frame, log, held, { kind: InputOrigin.Chain }, commandId, applied.state, applied.view);
  };
  const commitJudged = (judged: Extract<Judged<S>, { committed: true }>): void => {
    instance = { state: judged.state, view: judged.view };
    holds = stillHeld(holds, judged.view);
    log = judged.log;
    held = judged.carry;
    stateBytes = judged.stateBytes;
    commits += 1;
  };
  /**
   * One input through the kernel. The Signals a committed input throws go to the population ingress (`emit`); a
   * population input's go back to the fan-out that made it, in its answer, and are never emitted.
   */
  const commit = (commandId: string, input: I): Judged<S> => {
    const judged = judge(commandId, input);
    weigh(judged);
    if (judged.committed) commitJudged(judged);
    return judged;
  };
  /** A population step's committed state, judged against the chain's bounds; nothing is committed. */
  const judgeStep = (commandId: string, { state }: Extract<PopulationStep<S>, { readonly kind: "committed" }>, origin: PopulationOrigin): Judged<S> =>
    judgeCommitted(frame, log, held, origin, commandId, state, port.hostView(program, state));
  /**
   * A population step's committed state, its intents returned to the fan-out; a candidate over a bound fails with the
   * bound's code and commits nothing.
   */
  const reached = (commandId: string, step: PopulationStartStep<S>, origin: PopulationOrigin, before: Judged<S> | null = null): ReachOutcome => {
    if (step.kind !== "committed") {
      weigh(step.kind === "failed" ? { committed: false, code: populationPort.failureCode(step.failure) } : null);
      return step;
    }
    const judged = before ?? judgeStep(commandId, step, origin);
    weigh(judged);
    if (!judged.committed) return { kind: "failed", failure: populationPort.capacityFailure(judged.code) };
    commitJudged(judged);
    return judged.answer;
  };
  /** `outcome` with the deployment whose step failed. */
  const named = <O extends { readonly kind: string }>(outcome: O): O => outcome.kind === "failed" && scope !== null ? { ...outcome, deploymentId: scope.deploymentId } : outcome;
  /**
   * Whether `view`, once committed, brings a full Run nearer to its end: the instance has ended, or an Activity under way
   * that it still waits for now is wanted no more. One Activity is enough, since several services may hang side by side, each
   * with a way out of its own. A full Run begins no further one (`reconcile`), but for the steps a person released before, so
   * it takes at most as many such steps as Activities are under way, 32 (`pendingActivities`), also where a step leads back to its service.
   */
  const freesRun = (view: HostView): boolean => {
    const underWay = ({ openWaits }: HostView): ReadonlySet<string> => new Set(openWaits.flatMap((wait) => {
      const work = hostWork(wait);
      return work !== null && effects.has(work.key) ? [work.key] : [];
    }));
    const wanted = underWay(view);
    return hasEnded(view) || instance !== null && [...underWay(instance.view)].some((key) => !wanted.has(key));
  };
  /** What a delivery came to through the kernel and, where that was asked, its commit's judgement against the chain's bounds; nothing is committed. */
  type JudgedDelivery = { readonly step: PopulationStep<S> | { readonly kind: "skipped" }; readonly judged: Judged<S> | null };
  /**
   * What a full Run refuses the delivery with that comes to `step`, `null` for one it takes, which frees it (`freesRun`). Else
   * the way out that a model gives, a Message that cancels a service, would be shut for as long as the service does not answer.
   */
  const refusedByFull = (bound: CapacityBound, { step, judged }: JudgedDelivery): ReachOutcome | null => {
    if (step.kind !== "committed") return step;
    if (judged?.committed === true && freesRun(judged.view)) return null;
    return { kind: "failed", failure: populationPort.capacityFailure(judged?.committed === false ? judged.code : capacityCode(bound)) };
  };
  const stepOf = ({ deliveryId, delivery }: PopulationDelivery, { state }: { readonly state: S }): JudgedDelivery["step"] =>
    derivedRefusal(frame, { kind: InputOrigin.Delivery, deliveryId }, delivery) ?? populationPort.populationReach(program, state, delivery, instant());
  const judgedDelivery = judgedOnce<JudgedDelivery>(judgementStandsOn);
  /**
   * Refuses a delivery that a full Run does not take (`refusedByFull`), and one whose step throws while the chain owes an
   * earlier hand-off. The ingress performs what a delivery throws at once, before a hand-off of an earlier step that stands
   * in its queue or is still on its way there, so such a step waits for those: the ingress performs them and delivers again.
   */
  const judgeDelivery = (sent: PopulationDelivery): void => {
    const { deliveryId, performing } = sent;
    const full = freeingMark(runRoom[WayIn.Delivery](used()));
    const owed = held.emits.find(({ revision }) => performing === null || revision > performing);
    if ((full === null && owed === undefined) || instance === null || over() || delivered(deliveryId) !== undefined) return;
    const step = stepOf(sent, instance);
    const judged = full === null || step.kind !== "committed" ? null : judgeStep(deliveryId, step, { kind: InputOrigin.Delivery, deliveryId });
    // A full Run gives the answer with its refusal, which keeps none: nothing changed, and only the ingress remembers it.
    const refused = full === null ? null : refusedByFull(full, { step, judged });
    if (full !== null && refused !== null) throw deliveryRefused(step.kind === "committed" && effects.size === 0 ? runGoesOn : capacityCode(full), named(refused));
    if (owed === undefined || step.kind !== "committed" || populationPort.intentsOf(program, step.state).length === 0) return judgedDelivery.keep({ step, judged });
    throw deliveryRefused(earlierEmitOwed, { revision: owed.revision, commandId: owed.commandId, count: owed.held.intents.length } satisfies OwedEmit);
  };
  setHandler(populationDeliverUpdate, counted(async (sent: PopulationDelivery) => {
    const { deliveryId } = sent;
    // One that is there before the start's verdict waits for it; a start that committed nothing leaves nobody to reach.
    if (instance === null && !notStarted) await condition(() => instance !== null || notStarted);
    const known = delivered(deliveryId);
    if (known !== undefined) return told(known);
    if (instance === null || over()) return alone({ kind: "skipped" });
    const { step, judged } = judgedDelivery.take() ?? { step: stepOf(sent, instance), judged: null };
    if (step.kind === "skipped") weigh(null);
    const outcome = named(step.kind === "skipped" ? step : reached(deliveryId, step, { kind: InputOrigin.Delivery, deliveryId }, judged));
    if (outcome.kind !== "committed") held = withDelivery(held, deliveryId, outcome);
    return told(outcome);
  }), { validator: populationValidators.populationDeliver });
  // A refusal may arrive long after its registration: it says nothing once a later one was handed over, or one of its
  // revision or a later one stands. The main loop's own registration then decides.
  setHandler(registrationRefusedSignal, () => undefined);
  /** PROBE: the entries whose part said that it holds them, by the number each was sent under. */
  const acknowledged = new Set<PutId>();
  setHandler(storedSignal, (ids) => { for (const id of ids) acknowledged.add(id); noteEnd(); });
  // PROBE: after a reset in Temporal the parts hold what this Run never said; a later life replaces all of it (rule 18).
  setHandler(renewSignal, (held) => {
    taken += 1;
    if (isLater(held, { life, revision: log.cursor.revision })) {
      life = Math.max(Date.now(), held.life + 1);
      stored.clear();
    }
    noteEnd();
  });
  /** What becomes of one Message; the ledger answers a repeated one, refusals too. */
  const takesMessage = ({ deliveryId, delivery }: Omit<DeliverMessage, "command">): DeliveryAnswer => {
    let outcome = delivered(deliveryId);
    if (outcome === undefined && instance !== null && !over()) {
      const step = stepOf({ reach: "", deliveryId, delivery, performing: null }, instance);
      if (step.kind === "skipped") weigh(null);
      outcome = named(step.kind === "skipped" ? step : reached(deliveryId, step, { kind: InputOrigin.Delivery, deliveryId }));
      if (outcome.kind !== "committed") held = withDelivery(held, deliveryId, outcome);
    }
    return outcome === undefined ? { kind: "skipped" }
      : { kind: outcome.kind, ...(outcome.kind === "failed" ? { code: populationPort.failureCode(outcome.failure) } : {}) };
  };
  // PROBE: a Message of a command Workflow (rules 1, 15 and 16).
  setHandler(deliverSignal, async ({ command, ...message }) => {
    taken += 1;
    if (instance === null && !notStarted) await condition(() => instance !== null || notStarted);
    const answer = takesMessage(message);
    noteEnd();
    await answeredOnce(populationOwed, () => undefined);
    await toldAtLast(null, command, answerSignal, answer);
  });
  // PROBE: a question or the Message itself as a stored word. One command leaves one after the other at most, so its name is that of the delivery.
  setHandler(wordSignal, async ({ from, id, name, publication, take }) => {
    taken += 1;
    if (instance === null && !notStarted) await condition(() => instance !== null || notStarted);
    await answeredOnce(populationOwed, () => undefined);
    const word = (): WordAnswer => {
      if (take !== undefined && delivered(from) !== undefined) return { kind: "taken", answer: takesMessage({ deliveryId: from, delivery: null }) };
      if (take !== undefined && Date.now() > take.untilMs) return { kind: "late" };
      const message = caught(() => ({ kind: "read" as const, publication: populationPort.publication(publication) }));
      if (message.kind === "refused") return message;
      const now = asked(name, message.publication);
      if (take === undefined || now.kind !== "waits") return now;
      const [only, second] = now.accepts;
      if (only === undefined || second !== undefined || now.waits.length !== take.waits.length ||
        !take.waits.every(([wait, revision]) => now.waits.some(([own, at]) => own === wait && at === revision))) return now;
      const delivery = caught(() => ({ kind: "made" as const, delivery: populationPort.messageDelivery(publication, only[1], only[2]) }));
      // The step itself is not in it: what fails there fails as it does for every other input, and an error that no Message causes must not look like a refusal.
      return delivery.kind === "refused" ? delivery : { kind: "taken", answer: takesMessage({ deliveryId: from, delivery: delivery.delivery }) };
    };
    const answer = word();
    noteEnd();
    await answeredOnce(populationOwed, () => undefined);
    await toldAtLast(null, from, wordAnswerSignal, id, answer);
  });
  setHandler(summonSignal, async (room) => { taken += 1; noteEnd(); await said(room, canAnswerSignal); });
  let startAsked = false;
  setHandler(populationStartedUpdate, counted(async (_reach: string) => {
    startAsked = true;
    // A directly started chain holds the identity: it never gets a start outcome, so the start is refused, not waited on.
    if (startOutcome === null && args.kind !== RunKind.PopulationStart) return alone({ kind: "identityInUse" });
    // The Run's first Workflow Task takes the start and answers, whether the Update was there before it or not.
    await condition(() => startOutcome !== null);
    if (startOutcome === null) throw new TypeError("population start without an outcome");
    return told(startOutcome);
  }), { validator: populationValidators.populationStart });

  /** What the population start did when nobody asked for it, until a registration keeps it. */
  let untold: ReachOutcome | null = null;
  /** The revision up to which an offer of this Run or the argument it was handed tells the Signals; offers go in commit order. */
  let toldUpTo = log.cursor.revision;

  /** The Run's result when its start committed nothing, once every handler, a waiting `settle` included, finished. */
  const startFailed = async (outcome: string, code: string): Promise<ProcessResult> => {
    notStarted = true;
    await condition(allHandlersFinished);
    return { kind: ResultKind.NotStarted, outcome, code, populationStart: startOutcome };
  };
  if (args.kind === RunKind.PopulationStart) {
    const origin = { kind: InputOrigin.PopulationStart } as const;
    startOutcome = derivedRefusal(frame, origin, args.request)
      ?? reached(`population:${workflowInfo().workflowId}`, populationPort.populationStart(program, args.request, Date.now()), origin);
    if (startOutcome.kind !== "committed") {
      return startFailed(startOutcome.kind, startOutcome.kind === "failed" ? populationPort.failureCode(startOutcome.failure) : conditionNotHeldCode);
    }
    if (!startAsked) untold = startOutcome;
  } else if (args.kind === RunKind.Start) {
    const refused = startBound(frame, args.start);
    if (refused !== null) return startFailed("rejected", capacityCode(refused));
    const start = timed(args.start);
    if (start === null) return startFailed("rejected", hostOwnsLogicalTime);
    const decoded = decodeRouted(port, Route.Start, start, null);
    if ("refused" in decoded) return startFailed("rejected", decoded.refused);
    const started = commit(decoded.read.commandId, decoded.read.input);
    if (!started.committed) return startFailed(started.capacity ? "rejected" : started.outcome, started.code);
  }

  /** The decoded input an Update may carry, or the refusal its validator throws. */
  const admitted = (route: Route, stimulus: JsonValue): DecodedStimulus<I> => {
    if (over()) throw rejection(workflowClosed);
    if (hostScheduled(route, config.scheduling)) throw rejection(hostScheduledInput);
    const tooLarge = oversized(CapacityBound.Stimulus, stimulus);
    if (tooLarge !== null) throw rejection(tooLarge);
    const clocked = timed(stimulus);
    if (clocked === null) throw rejection(hostOwnsLogicalTime);
    const decoded = decodeRouted(port, route, clocked, instance === null ? null : { program, state: instance.state });
    if ("refused" in decoded) throw rejection(decoded.refused);
    return decoded.read;
  };

  const updates = [
    [commandUpdate, Route.Command],
    [deliverUpdate, Route.Deliver],
    [timerFireUpdate, Route.TimerFire],
    [effectResultUpdate, Route.EffectResult],
  ] as const;
  /** The first answer of the input Temporal now hands the Run, when it committed before. */
  const answeredBefore = (): CommandResult | null => answeredInput(inputs, currentUpdateInfo()?.id);
  /** A caller's input through the kernel; one that would change the attempt of a held step is refused, whatever it is. */
  const judgeCallers = ({ commandId, input }: DecodedStimulus<I>): Judged<S> => {
    const judged = judge(commandId, input);
    return judged.committed && changesHeld(holds, judged.view) ? heldStepChanged : judged;
  };
  /**
   * Refuses a caller's new input by what `judgeCallers` says of it, which its handler goes by too (`judgedOnce`), and changes
   * nothing. A full Run takes only an input that frees it, whatever its kind (`freesRun`). So a Run takes at most 33 inputs
   * past the marks, whoever sends them, beside those that withdraw a step a person released before: one sent again under
   * another name frees nothing any more. They add 33 Updates to a Run in which callers otherwise use 1,500, and the population
   * 1,900 (`refusedByFull`), of the 2,000 Temporal takes (`history.maxTotalUpdates`), at most 64 KiB each, and one Event for
   * each Activity and Timer they withdraw and a few more to a history past 16,000, which Temporal ends at 51,200
   * (`limit.historyCount.error`; Server 1.31.2, `common/dynamicconfig/constants.go`).
   */
  const takes = (route: Route, stimulus: JsonValue, full: CapacityBound | null): void => {
    const verdict = judgeCallers(admitted(route, stimulus));
    if (!verdict.committed && (verdict.capacity || verdict.rejected)) throw rejection(verdict.code);
    if (full !== null && (!verdict.committed || !freesRun(verdict.view))) {
      throw rejection(capacityCode(full), { waitsForService: verdict.committed && serviceUnderWay() } satisfies FullRunDetail);
    }
    judgedInput.keep(verdict);
  };
  /** A Script does not count: it runs in the engine, and nobody can ask a service about it. */
  const serviceUnderWay = (): boolean => instance !== null && instance.view.openWaits.some((wait) => {
    const work = isScript(wait) ? null : hostWork(wait);
    return work !== null && effects.has(work.key);
  });
  const judgedInput = judgedOnce<Judged<S>>(judgementStandsOn);
  const submitted = (route: Route, stimulus: JsonValue): CommandResult => {
    const judged = judgedInput.take() ?? judgeCallers(admitted(route, stimulus));
    weigh(judged);
    if (judged.committed) commitJudged(judged);
    if (judged.committed) inputs = remembered(inputs, currentUpdateInfo()?.id, log.cursor.revision);
    return commandResult(judged, log.cursor.revision);
  };
  for (const [update, route] of updates) {
    // A repeat waits like the first: whoever sent it may never have had an answer, and will send a population command next.
    setHandler(update, fenced(async (stimulus: JsonValue) => {
      const result = answeredBefore() ?? submitted(route, stimulus);
      return answeredOnce(answerOwed, () => result);
    }), {
      validator: (stimulus) => {
        const known = answeredBefore() !== null;
        // Before the Run's marks, which say that the instance would take the input later.
        if (!known && over()) throw rejection(workflowClosed);
        if (known) return refuseWithoutRoom(runRoom[WayIn.Repeated](used()));
        const room = runRoom[WayIn.CallersInput](used());
        if (room.room === Room.RefuseForNow) return refuseWithoutRoom(room);
        takes(route, stimulus, freeingMark(room));
      },
    });
  }

  const { taskQueue: engineQueue } = workflowInfo();
  // As the ingress's own Activities (`population-ingress.ts`): Temporal repeats an attempt whose Worker was killed only after
  // this time, and the population waits as long.
  // Both wait for the ingress, so they have the queue of the Activities that do (`WaitingActivity`).
  const populationOptions: ActivityOptions = { startToCloseTimeout: "1m", retry: refusableRetry, taskQueue: waitingQueue(engineQueue) };

  const populationActivities = (): Pick<PopulationActivities, "registerPopulation" | "offerEmit"> => ({
    registerPopulation: (request) => scheduleActivity<RegistrationVerdict>("registerPopulation" satisfies keyof HostActivities, [request],
      populationOptions),
    offerEmit: (request) => scheduleActivity<EmitVerdict>("offerEmit" satisfies keyof HostActivities, [request],
      populationOptions),
  });
  /** PROBE: a way to the parts that this Worker process knows, and a part that a first entry opens, on the queue of the parts. */
  const { wayTo } = proxyLocalActivities<IntakeLocalActivities>({ startToCloseTimeout: "10s" });
  const { openPart } = proxyActivities<Pick<IntakeActivities, "openPart">>({ startToCloseTimeout: "1m", retry: transportRetry, taskQueue: intakeQueue(engineQueue) });
  const { workflowId: chain } = workflowInfo();
  /** Sends each of `entries` to its part, one Signal for each part, and is over when Temporal stored them. */
  const sendEntries = async (population: string, puts: EntriesMessage["puts"], removals: EntriesMessage["removals"]): Promise<void> => {
    const ways = await wayTo(population, [...puts.map(({ entry }) => entry), ...removals].map(({ name, key, instance: of }) => ({ name, key, instance: of })));
    await Promise.all([...new Set(ways)].map(async (to) => {
      for (const message of inPieces({ from: chain, puts: puts.filter((_, at) => ways[at] === to), removals: removals.filter((_, at) => ways[puts.length + at] === to) })) {
        if (await toldAtLast(null, to, entriesSignal, message) !== true && message.puts.length > 0) await openPart(to, -1, message);
      }
    }));
  };
  /** Has the parts hold what is due, new entries first, and offers the ingress every emit that it has not answered, one at a time in commit order. */
  const reportPopulation = async (): Promise<void> => {
    if (scope === null || instance === null) return;
    untold = null;
    while (populationOwed()) {
      const [{ revision }, said] = [log.cursor, life];
      const due = [...entriesDue()].filter(([id, { text }]) => stored.get(id)?.text !== text);
      // Only a commit makes an entry due and moves the revision, so no late word for another entry, of an earlier Run either, bears this number.
      const puts = due.map(([, { entry }], at) => ({ id: `${said.toString(36)} ${String(revision)} ${String(at)}`, entry: { ...entry, instance: chain, life: said, revision } }));
      do await sendEntries(scope.population, puts, []);
      while (!await condition(() => puts.every(({ id }) => acknowledged.has(id)), wordMs));
      for (const { id } of puts) acknowledged.delete(id);
      if (life === said) for (const [id, { entry, text }] of due) stored.set(id, { entry, text, revision });
    }
    for (const emit of dueOffers(held.emits, offers)) {
      // A wake or the chain's Timer may have an earlier one offered again meanwhile, which goes first: the main loop comes back.
      if (dueOffers(held.emits, offers)[0]?.revision !== emit.revision) return;
      const offer = populationActivities().offerEmit({
        population: scope.population,
        reference: { workflowId: workflowInfo().workflowId, revision: emit.revision, commandId: emit.commandId, count: emit.held.intents.length, digest: "" },
        behind: waitingAt(held.emits, offers), handedBack: offers.handedBack, told: emit.revision > toldUpTo ? emit.held : null,
      });
      toldUpTo = Math.max(toldUpTo, emit.revision);
      const verdict = await offer;
      const answered = offered(held.emits, offers, emit.revision, verdict);
      held = { ...held, emits: answered.emits };
      offers = answered.offers;
    }
  };
  /** Rule 14: old entries go after the new ones are stored; no answer waits for that. */
  const withdraw = async (): Promise<void> => {
    if (scope === null) return;
    while (removalOwed()) {
      const gone = [...stored].filter(([id]) => !entriesDue().has(id));
      await sendEntries(scope.population, [], gone.map(([, { entry: { wait, name, key } }]) => ({ wait, name, key, instance: chain, life, revision: log.cursor.revision })));
      for (const [id] of gone) stored.delete(id);
    }
  };
  const timers = new Map<string, CancellationScope>();
  const arrivals: Arrival[] = [];

  /** The number of commits the work was last planned for; -1 when it must be planned again without one. */
  let reconciled = -1;

  /**
   * Owns `work` under `key` until its `outcome` or failure is dealt with or it is withdrawn; a withdrawn scope's is dropped.
   * A timer fails only by being withdrawn, so any other failure of one is a defect and fails the Workflow Task.
   */
  const own = <T>(owned: Map<string, CancellationScope>, key: string, work: () => Promise<T>, outcome: (value: T) => void,
    failed: (error: unknown) => void = (error) => { throw error; }) => {
    const scope = new CancellationScope();
    owned.set(key, scope);
    scope.run(work).then(
      (value) => { if (owned.get(key) === scope) outcome(value); },
      (error: unknown) => {
        if (owned.get(key) === scope && !isCancellation(error)) failed(error);
      },
    );
  };

  /** Starts the Activity of `run`; `judgeCommitted` refused every key whose queue's name Temporal would not take. */
  const perform = ({ activity, request }: EffectRun, loan: Loan): void => {
    loans.set(request.key, loan);
    const handlerErrors = line.get(request.key)?.back?.handlerErrors ?? 0;
    // The Activity ID is the SDK's own: an effect's key embeds its instance identity, which a caller's start may make longer
    // than Temporal's identifier limit; the handler receives a digest of it as its idempotency key (`effect-activities.ts`).
    const options = activity === "executeEffect" ? { ...effectActivityOptions, taskQueue: handlerQueue(engineQueue, request) }
      : { ...scriptActivityOptions, taskQueue: scriptQueue(engineQueue) };
    own(effects, request.key, () => scheduleActivity<unknown>(activity satisfies keyof HostActivities, activity === "executeEffect" ? [request, handlerErrors] : [request],
      { ...options, scheduleToStartTimeout: loan.forMs }),
      (answer) => {
        const usable = usableAnswer(port, answer, activity === "evaluateScript");
        arrivals.push("result" in usable ? { kind: ArrivalKind.Effect, key: request.key, effect: request.occurrence, result: usable.result }
          : { kind: ArrivalKind.EffectFailure, key: request.key, cause: usable.cause });
      },
      // Temporal retries every other failure (`transportRetry`).
      (error) => {
        const end = endedLoan(error);
        if (end !== null) {
          effects.delete(request.key);
          line = new Map(line).set(request.key, givenBack(line.get(request.key), loan, Date.now(), end));
          reconciled = -1;
          // Progress, or a Run whose steps nobody serves or answers would write these Events without ever continuing as new.
          taken += 1;
          return;
        }
        arrivals.push({ kind: ArrivalKind.EffectFailure, key: request.key, cause: effectFailureCause(error) });
      });
  };

  const reconcile = (draining: boolean): void => {
    if (!durable || instance === null) return;
    // The work of a held step counts as live, so the plan neither sleeps for it nor starts it.
    const live = (owned: ReadonlyMap<string, unknown>, kind: WorkKind): ReadonlySet<string> =>
      new Set([...owned.keys(), ...holds.open.flatMap(({ work }) => work.kind === kind ? [work.key] : [])]);
    const plan = planHost(instance.view, { timers: live(timers, WorkKind.Timer), effects: live(effects, WorkKind.Effect), due: new Set(line.keys()) },
      scriptOf, !draining || releases.size > 0, Date.now());
    for (const key of plan.cancelTimers) { timers.get(key)?.cancel(); timers.delete(key); }
    for (const key of plan.cancelEffects) { effects.get(key)?.cancel(); effects.delete(key); }
    madeUp.keep(timers);
    for (const arm of plan.armTimers) {
      const { key, timer, deadlineMs } = arm;
      madeUp.set(arm, Date.now(), runRoom[WayIn.LateTimer](used()).room !== Room.Take);
      own(timers, key, () => sleep(timerDelayMs(deadlineMs, Date.now())),
        () => { arrivals.push({ kind: ArrivalKind.Timer, key, timer, deadlineMs }); });
    }
    // A due time is no input: it only lets the next plan start the run, or wait on should the clock not have reached it.
    for (const { key, dueMs } of draining ? [] : plan.awaitDue) {
      own(timers, key, () => sleep(timerDelayMs(dueMs, Date.now())), () => { timers.delete(key); reconciled = -1; });
    }
    const due = new Map<string, EffectRun>([...plan.startEffects.map((request) => [request.key, { activity: "executeEffect", request }] as const),
      ...plan.evaluateScripts.map((request) => [request.key, { activity: "evaluateScript", request }] as const)]);
    const keys = [...due.keys()].filter((key) => !draining || releases.has(key));
    const standing = new Map(linedUp(line, instance.view, keys, Date.now()));
    const lent = lend(terms, standing, keys, [...effects.keys()].map((held) => loans.get(held)!), Date.now());
    for (const { key, loan } of lent) if (!loan.again) standing.delete(key);
    line = standing;
    for (const { key, loan } of lent) {
      releases.delete(key);
      perform(due.get(key)!, loan);
    }
    // One that gave its slot back is told as such (`slotsOf`).
    leftBack = draining ? heldBack(leftBack, instance.view, (key) => atWork(key) || releases.has(key) || (line.get(key)?.back ?? null) !== null, Date.now()) : new Map();
  };

  const ownerOf = (arrival: Arrival): Map<string, CancellationScope> => {
    switch (arrival.kind) {
      case ArrivalKind.Timer: return timers;
      case ArrivalKind.Effect:
      case ArrivalKind.EffectFailure: return effects;
    }
    return assertNever(arrival);
  };

  /** Counts too what is judged and then waits (`madeUp`): a replay judges it again. */
  const judgeArrival = (arrival: InputArrival, wait: WaitView): Judged<S> => {
    const judged = judge(arrivalCommandId(arrival), arrivalInput(port, arrival, wait, instant()));
    weigh(judged);
    return judged;
  };
  /**
   * Applies `arrival`, whose wait is open: why its step is held, `null` when it commits. `code` is that of the kernel or of
   * the bound that refused it; an answer of `unsupported` has none, since whoever ran the effect wrote its code.
   */
  const apply = (arrival: Arrival, wait: WaitView, before: Judged<S> | null): { readonly cause: HoldCause; readonly code?: string } | null => {
    if (arrival.kind === ArrivalKind.EffectFailure) return { cause: arrival.cause };
    const applied = before ?? judgeArrival(arrival, wait);
    if (applied.committed) {
      commitJudged(applied);
      return null;
    }
    const handlers = arrival.kind === ArrivalKind.Effect && arrival.result.kind === EffectResultKind.Unsupported;
    return { cause: arrivalCause(arrival, applied, isScript(wait)), ...(handlers ? {} : { code: applied.code }) };
  };
  /**
   * Applies `arrival`, whose wait is open and which was judged `before` if at all, or holds its step under a number of its
   * own, which the log alone tells the code of.
   */
  const settle = (arrival: Arrival, wait: WaitView, before: Judged<S> | null = null): void => {
    const refused = apply(arrival, wait, before);
    const work = hostWork(wait);
    if (refused === null || work === null) return;
    const { cause, ...code } = refused;
    holds = withHold(holds, wait, work, cause, Date.now());
    workflowLog.warn("a step is held", { number: holds.issued, element: wait.id.elementId, ...cause, ...code });
  };

  /**
   * Uses the permission `release` gives, if the hold it names still stands. The hold proves that its work was due, so no clock is
   * asked again: a Timer fires here, and an effect joins the line for a slot, also in a Run that has to continue as new.
   */
  const released = (release: HoldRelease): ReleaseReceipt => {
    const { commandId } = release;
    const permitted = over() || instance === null ? null : releasedWork(holds, instance.view, workflowInfo().firstExecutionRunId, release);
    if (permitted === null) return { kind: "over", commandId };
    const { work, wait } = permitted;
    holds = withoutHold(holds, release.number);
    switch (work.kind) {
      case WorkKind.Timer: settle({ kind: ArrivalKind.Timer, key: work.key, timer: wait.id, deadlineMs: work.dueMs }, wait); break;
      case WorkKind.Effect:
        line = new Map(line).set(work.key, { atMs: Date.now(), back: null });
        releases.add(work.key);
        reconciled = -1;
        break;
      default: assertNever(work);
    }
    inputs = remembered(inputs, currentUpdateInfo()?.id, log.cursor.revision);
    return { kind: "released", commandId, revision: log.cursor.revision };
  };
  // The last handler: the SDK hands an Update that waited for this Run to its handler as that is installed, and by now the
  // Run has the holds, its timers and all that a release uses.
  setHandler(releaseHoldUpdate, fenced(async (release: HoldRelease) => {
    const first = answeredBefore();
    return first === null ? released(release) : rememberedReceipt(first, release.commandId);
  }), {
    validator: (release: HoldRelease) => {
      const known = answeredBefore() !== null;
      if (!known && over()) throw rejection(workflowClosed);
      refuseWithoutRoom(runRoom[known ? WayIn.Repeated : WayIn.HoldRelease](used()));
      if (known) return;
      const tooLarge = oversized(CapacityBound.Stimulus, release);
      if (tooLarge !== null) throw rejection(tooLarge);
      if (!readsAsRelease(release)) throw rejection(malformedRelease);
    },
  });

  const mayApply = (): boolean => arrivals.length > 0 && halt === null && !ended();
  /**
   * Resolves in the next entry into this Workflow's code of the same activation. The SDK gives each entry 5 s, with all the
   * microtasks it leaves, and enters once more for the conditions that hold until none does (1.27.0, `src/workflow/vm-shared.ts`,
   * `tryUnblockConditionsAndMicrotasks`). It writes no Event, and a replay enters as often. So one arrival has those 5 s,
   * however many came with it, and what they have together is the time of the Workflow Task.
   */
  const ownEntry = (): Promise<void> => {
    let entered = false;
    const next = condition(() => entered);
    // A condition that holds when it is made resolves at once, in the entry under way.
    entered = true;
    return next;
  };

  const successor = (current: { readonly state: S; readonly view: HostView }): RunProcessArgs => {
    // Only the main loop registers, and it calls this between registrations, so none crosses into the next Run.
    if (populationOwed() || removalOwed()) throw new TypeError("a Run cannot continue as new before the parts hold its waits");
    const state = port.encodeState(current.state);
    const registeredAddresses = { life, stored: [...stored] } as unknown as JsonValue;
    const carried = carriedHolds(holds, line, current.view);
    return { kind: RunKind.Continue, program: args.program, config, population: scope, state, cursor: log.cursor, holds: carried,
      ...successorCarry(frame, canonicalBytes(state), log.cursor, { ...held, registeredAddresses }, carried, halt, inputs) };
  };
  /**
   * Offers the first deferred emit again while there are any, or lets a full Run end, whose next one does, since the ingress Run
   * that deferred them may have ended without a word this chain took.
   */
  const offerAgain = async (): Promise<void> => {
    const stands = (): boolean => awaitsRoom(held.emits, offers);
    for (let pauseMs: number = offerPauseMs.first, timers = 0; ;) {
      if (!stands()) pauseMs = offerPauseMs.first;
      await condition(stands);
      if (await condition(() => !stands(), pauseMs)) continue;
      timers += 1;
      const spent = runRoom[WayIn.OwnOffer](used()).room === Room.Wait;
      if (timers % timersPerRun === 0 || spent) taken += 1;
      noteEnd();
      // The next Run offers every emit anyway, so a full one that may end now makes no further round of offers before it does.
      const ends = spent && (over() || mayRoll({ activities: effects.size, arrivals: arrivals.length, over: false }));
      if (!ends) offers = firstAgain(held.emits, offers);
      pauseMs = Math.min(spent ? offerPauseMs.spent : offerPauseMs.longest, 2 * pauseMs);
      // The pause grows as long as the answers are deferrals.
      await condition(() => !offerDue());
    }
  };
  offerAgain().catch((error: unknown) => { if (!isCancellation(error)) throw error; });
  // The input that began the first Run is its progress; its work starts in the next one should a trigger have fired.
  if (args.kind !== RunKind.Continue) taken += 1;
  // A continued Run starts the work its state waits for before it may drain, or Updates that reach each Run first would
  // keep that work from ever starting.
  let planned = args.kind !== RunKind.Continue;
  for (;;) {
    if (ended() || halt !== null) break;
    // PROBE, rule 15: a service is called only once the entries of the commit before it are stored.
    await reportPopulation();
    if (ended() || halt !== null) break;
    const draining = planned && rolloverDue();
    planned = true;
    if (reconciled !== commits || draining) {
      reconcile(draining);
      reconciled = commits;
    }
    await withdraw();
    if (reconciled !== commits) continue;
    const quiet = (): boolean => mayRoll({ activities: effects.size, arrivals: arrivals.length, over: over() });
    if (draining && quiet()) {
      // A handler still running may wait on a registration or an offer that only this loop performs, for its own commit
      // or for one made while the Run drains, so the drain goes round again for either before the Run ends (#140).
      const owed = (): boolean => offerDue() || commits !== reconciled || populationOwed() || removalOwed();
      await condition(() => allHandlersFinished() || owed());
      if (owed()) continue;
      // A handler that ran while the drain waited may have started an Activity.
      if (quiet() && instance !== null) {
        return continueAsNew<(next: RunProcessArgs) => Promise<ProcessResult>>(successor(instance));
      }
    }
    const ready = (): TimerArrival | null => instance === null ? null : madeUp.ready(instance.view, holds, held.emits.length > 0);
    noteEnd();
    await condition(() => arrivals.length > 0 || ready() !== null || commits !== reconciled || halt !== null || offerDue() || populationOwed() ||
      (draining ? effects.size === 0 : mustEnd));
    const waited = arrivals.length === 0 ? ready() : null;
    if (waited !== null) {
      madeUp.goes(waited);
      arrivals.push(waited);
    }
    while (mayApply()) {
      await ownEntry();
      if (!mayApply()) break;
      const [arrival] = arrivals.splice(nextArrival(arrivals), 1);
      if (arrival === undefined || instance === null) break;
      const wait = awaited(instance.view, arrival);
      let judged: Judged<S> | null = null;
      if (wait !== null && arrival.kind === ArrivalKind.Timer) {
        const before = madeUp.before(instance.view, holds, arrival.key);
        const makesUp = held.emits.length > 0 && madeUp.isOverdue(arrival.key);
        const spent = freeingMark(runRoom[WayIn.LateTimer](used())) !== null;
        const room = freeingMark(runRoom[madeUp.isLate(arrival.key) ? WayIn.LateTimer : WayIn.EarlyTimer](used())) !== null;
        if (makesUp || before.length > 0 || room) judged = judgeArrival(arrival, wait);
        if (judged?.committed === true && !(spent && freesRun(judged.view))) {
          const settlement = makesUp && judged.carry.emits.length > held.emits.length;
          const behind = takenAway(before, judged.view);
          // It stays among the host's Timers, so it is not set again, and goes with its wait. A Run that may end does not wait for it.
          if (room || settlement || behind.length > 0) {
            madeUp.looked(arrival.key, instance.view, judged.view);
            madeUp.waits(arrival, { room, settlement, behind, takenBy: null });
            continue;
          }
        }
        const takenBy = spent ? madeUp.takerOf(instance.view, holds, arrival.key, (earlier, its) => {
          const fired = judgeArrival(earlier, its);
          return fired.committed ? fired.view : null;
        }) : null;
        if (takenBy !== null) {
          madeUp.waits(arrival, { room: false, settlement: false, behind: [], takenBy });
          continue;
        }
      }
      taken += 1;
      ownerOf(arrival).delete(arrival.key);
      if (arrival.kind !== ArrivalKind.Timer) {
        // Its slot is free, whether or not what it brought commits; without a commit nothing else would have the work planned again.
        line = new Map([...line].filter(([key]) => key !== arrival.key));
        reconciled = -1;
      }
      if (wait !== null) settle(arrival, wait, judged);
    }
  }

  for (const scope of [...timers.values(), ...effects.values()]) scope.cancel();
  await reportPopulation();
  await withdraw();
  while (scope !== null && instance !== null && held.emits.length > 0) {
    noteEnd();
    await condition(() => offerDue() || held.emits.length === 0 || mustEnd);
    if (!offerDue() && held.emits.length > 0) {
      // As in the drain, a handler may wait on an offer only this loop makes.
      await condition(() => allHandlersFinished() || offerDue() || held.emits.length === 0);
      if (!offerDue() && held.emits.length > 0) {
        return continueAsNew<(next: RunProcessArgs) => Promise<ProcessResult>>(successor(instance));
      }
    }
    await reportPopulation();
  }
  await condition(allHandlersFinished);
  if (halt !== null) return { kind: ResultKind.Halted, halt, revision: log.cursor.revision };
  return { kind: ResultKind.Ended, status: instance?.view.status ?? running, revision: log.cursor.revision };
}
