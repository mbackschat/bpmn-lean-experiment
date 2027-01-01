/**
 * The data half of the Workflow's public contract: the start and continuation arguments, the results and the host
 * configuration. It imports nothing from the Temporal SDK, so a client that only names these types type-checks
 * without the SDK's declarations; `protocol.ts` adds the SDK definitions of the Updates, queries and Activities.
 */
import type { PublicationCursor } from "./publication.js";
import type { PopulationCarry, PopulationScope, UnsettledEmit } from "./population-contract.js";
import type { HostView, JsonValue, OccurrenceId, ReachOutcome, Wire } from "./port.js";

/** The Workflow type every process instance runs. */
export const workflowType = "runProcess";

/**
 * Who submits timer firings and effect results. `durable`: the host, from durable timers and Activities, as in
 * production. `external`: the caller, through the `timerFire` and `effectResult` Updates, so a scenario's logical
 * times and effect outcomes stay explicit inputs.
 */
export enum Scheduling {
  Durable = "durable",
  External = "external",
}

export interface HostConfig {
  readonly scheduling: Scheduling;
  /** Overrides the history length derived from the program's requirements, so a test can force a rollover. */
  readonly historyEventBudget: number | null;
}

/** The configuration of every process an engine deployment starts: the host owns timers, effects and time. */
export const engineConfig: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };

export enum RunKind {
  Start = "start",
  /** A start the population ingress makes for a receiver: its outcome is the `populationStart` Update's answer. */
  PopulationStart = "populationStart",
  Continue = "continue",
}

/**
 * `program` is the kernel IL in its wire form, decoded afresh in every Run. `population` names the population whose
 * ingress the instance registers its open Message and Signal waits with, and the deployment it runs; `null` registers
 * nothing, and only an addressed delivery reaches its waits. A continued Run carries what the chain last registered.
 */
export type RunProcessArgs =
  | {
      readonly kind: RunKind.Start;
      readonly program: JsonValue;
      readonly config: HostConfig;
      readonly population: PopulationScope | null;
      readonly start: JsonValue;
    }
  | {
      readonly kind: RunKind.PopulationStart;
      readonly program: JsonValue;
      readonly config: HostConfig;
      readonly population: PopulationScope;
      readonly request: Wire;
    }
  | {
      readonly kind: RunKind.Continue;
      readonly program: JsonValue;
      readonly config: HostConfig;
      readonly population: PopulationScope | null;
      readonly state: JsonValue;
      readonly cursor: PublicationCursor;
      readonly holds: CarriedHolds;
      readonly carry: PopulationCarry;
      /** What the chain halted on, its texts cut to the room there was (`successorCarry`); it then lasts only for the Signals it owes. */
      readonly halt: Halt | null;
    };

/** The kernel's verdict on one input as a client sees it. A rejection reaches the client as a refused Update. */
export interface CommandResult {
  readonly outcome: string;
  readonly code: string | null;
  /** The publication head after the input; `null` for an input the Workflow never received. */
  readonly revision: number | null;
}

/** Why a step is held. */
export enum HoldReason {
  /** The kernel refused an answer the host could read. */
  AnswerRefused = "answerRefused",
  AnswerTooLarge = "answerTooLarge",
  AnswerUnreadable = "answerUnreadable",
  /** The step leads to a wait for a Message whose correlation key the instance's data does not give (`keyUnusableCodes`). */
  KeyUnusable = "keyUnusable",
  /** The step would have taken the instance over a bound of its chain. */
  LimitReached = "limitReached",
  /** The step leads to a Script that would have to be handed more than the bound on its request. */
  TooMuchForScript = "tooMuchForScript",
  /** The Script ended the process it ran in. */
  ScriptEnded = "scriptEnded",
  /** The Script used `execution` or `Java`. */
  ScriptHostObject = "scriptHostObject",
  /** The host runs no Script of its language. */
  ScriptLanguage = "scriptLanguage",
  /** The Script's process was ended from outside again and again. */
  ScriptLost = "scriptLost",
  ScriptMemory = "scriptMemory",
  /** The Script names a variable whose name JavaScript keeps for itself. */
  ScriptName = "scriptName",
  /** The Script's result is outside what the engine stores. */
  ScriptResult = "scriptResult",
  ScriptThrew = "scriptThrew",
  ScriptTime = "scriptTime",
  /** The Script read a variable whose value no Script can be handed. */
  ScriptValue = "scriptValue",
  /** The Script read a variable by a name it does not write out, and so was not handed its value (`script-variables.ts`). */
  ScriptVarUnnamed = "scriptVarUnnamed",
  /** What did the step failed for good, or the kernel refused to go on from a firing. */
  StepFailed = "stepFailed",
  Unknown = "unknown",
}

/** What the attempt of a held step had brought, which the host did not keep. */
export enum HoldReceived {
  Answer = "answer",
  Failure = "failure",
  None = "none",
  Unknown = "unknown",
}

/** A step whose own work the host could not commit (`held-steps.ts`): it rests, and nothing else of the instance does. */
export interface HeldStep {
  /** Counts the holds of the instance's life, so none of them is ever mistaken for another. */
  readonly number: number;
  readonly atMs: number;
  readonly reason: HoldReason;
  readonly received: HoldReceived;
  readonly occurrence: OccurrenceId;
}

/** A held step as a caller sees it. `script` is present exactly when the step is a Script, so that one more attempt calls no handler. */
export type ToldHeldStep = HeldStep & { readonly script?: true };

/** Why a due step of a Run waits. Where several hold for one step, the first of this order is told. */
export enum WaitingCause {
  /**
   * The Run has done nearly as much as one Run may and cannot continue as a new one while an Activity of it is out. A step that
   * waits so holds no other step up, or the deadline that would withdraw that Activity would wait for ever. So wait Timers and
   * automatic steps, and the service steps and Scripts that the Run leaves to the next one, but not one that gave its slot back,
   * which `HostSnapshot.slots` tells of.
   */
  Calls = "calls",
  /** Nearly all places for Timers are taken, and the step of a date waits until another has ended (`due-steps.ts`). */
  FreePlace = "freePlace",
  /** A Timer waits behind another that is due before it. */
  EarlierDates = "earlierDates",
  /** The Signals that the instance threw earlier are delivered first. */
  EarlierSignals = "earlierSignals",
}

/**
 * What a Run tells of its steps that are due and wait, each from the moment it waits: a Query has no clock of its own, so who reads
 * the answer judges how late a step is. A service step is due since the Run first left it to the next one, the repeat of a failed
 * step at its date, which may lie ahead. The steps and the calls are of one state, and telling them changes neither state nor command.
 */
export interface WaitingSteps {
  /** The one due first first, at most 64. */
  readonly steps: readonly [WaitingStep, ...WaitingStep[]];
  /** How many wait beyond those of `steps`. */
  readonly moreSteps: number;
  /** Steps whose Activity is out, each run by its own occurrence, at most 64; at least one where a step of `steps` waits for calls. */
  readonly awaitedCalls: readonly OccurrenceId[];
  /** How many are out beyond those of `awaitedCalls`. */
  readonly moreAwaitedCalls: number;
}

export type WaitingStep = Readonly<{ occurrence: OccurrenceId; dueMs: number }> & (
  | Readonly<{ cause: WaitingCause.Calls }>
  /** `follows` is the open Timer step after whose end the host looks again, and `followsDueMs` its date. */
  | Readonly<{ cause: WaitingCause.FreePlace; follows: OccurrenceId; followsDueMs: number }>
  /** `follows` is the open Timer step due first among those it waits behind, which `steps` need not list. */
  | Readonly<{ cause: WaitingCause.EarlierDates; follows: OccurrenceId }>
  | Readonly<{ cause: WaitingCause.EarlierSignals }>
);

/**
 * The holds a chain hands its next Run, and the effects that wait for a slot (`effect-slots.ts`): `open` and `line` name the work
 * of each by its place in the state's work, whose keys `keys` digests. No work is in both. `sinceMs` and `handlerErrors` are what
 * a returned slot left (`Returned`), both `null` for an effect that gave none back.
 */
export interface CarriedHolds {
  readonly issued: number;
  readonly keys: string;
  readonly open: readonly (readonly [place: number, number: number, atMs: number, reason: HoldReason, received: HoldReceived])[];
  readonly line: readonly (readonly [place: number, atMs: number, sinceMs: number | null, handlerErrors: number | null])[];
}

/** The permission for one more attempt of a held step, its life, number and occurrence as one `HostSnapshot` showed them. */
export interface HoldRelease {
  /** `HostSnapshot.firstRunId`. */
  readonly life: string;
  readonly number: number;
  readonly occurrence: OccurrenceId;
  readonly commandId: string;
}

/**
 * What became of a release. `released` says that it used the permission, at the publication head `revision`, and nothing of
 * what the attempt will do, nor that the registry holds the waits it opened. `over` says that no such hold was there to use,
 * so nothing changed.
 */
export type ReleaseReceipt =
  | { readonly kind: "released"; readonly commandId: string; readonly revision: number }
  | { readonly kind: "over"; readonly commandId: string };

/** Why an instance goes on no more though the kernel's status is open: a registration was refused. */
export interface Halt {
  readonly commandId: string;
  readonly outcome: string;
  readonly code: string;
}

export enum ResultKind {
  Ended = "ended",
  NotStarted = "notStarted",
  Halted = "halted",
  Refused = "refused",
}

/**
 * What a population start did, where the Run's own history keeps it for a population that may never have been told, once no
 * Worker can replay the Run (`ClosedRun.startOutcome`); `null` when there is nothing to keep.
 */
export interface KeptStart {
  readonly populationStart: ReachOutcome | null;
}

export type ProcessResult =
  | { readonly kind: ResultKind.Ended; readonly status: string; readonly revision: number }
  /** `populationStart` is `null` for a caller's start, whose verdict `outcome` and `code` are. */
  | { readonly kind: ResultKind.NotStarted; readonly outcome: string; readonly code: string } & KeptStart
  | { readonly kind: ResultKind.Halted; readonly halt: Halt; readonly revision: number }
  /** A starting Run's program is refused: the admission registry's code, or `malformed-program: …` when the codec cannot read it. */
  | { readonly kind: ResultKind.Refused; readonly code: string } & KeptStart;

/**
 * What the Worker found out about the admission of a Run's program before it built the Workflow, the process Workflow's
 * second argument: the code that refuses the program, or `null`. The Worker puts it there and drops whatever a caller
 * sent in its place (`run-verdict.ts`), so no history holds one.
 */
export type ProgramVerdict = Readonly<{ refused: string | null }>;

/** The code of a program that is not taken because its check did not finish (`admission-service.ts`), which judges nothing of it. */
export const admissionNoVerdictCode = "host.admission.noVerdict";

/** A host view without its journal, which the publication pages carry. */
export type SnapshotView = Omit<HostView, "journal">;

export function snapshotView(view: HostView): SnapshotView {
  const { journal: _journal, ...open } = view;
  return open;
}

export interface HostSnapshot {
  /** The first Run of the chain that answers: the instance, whose Workflow ID another may have after the retention period. */
  readonly firstRunId: string;
  readonly revision: number;
  /** `null` before a committed start. */
  readonly view: SnapshotView | null;
  readonly halt: Halt | null;
  /** The open instance's held steps, in the order they were held. */
  readonly holds: readonly ToldHeldStep[];
  /** Absent where no step waits, and from an engine Worker that does not tell it. */
  readonly waitingSteps?: WaitingSteps;
  /**
   * When whoever keeps a reading should ask again, though nothing is committed and the mark of the instance stays: a minute after the
   * date of the first step that waits, or may come to wait, for the instance's earlier Signals. Absent where no step does, so that a
   * Timer alone never has an instance read over and over, and from an engine Worker that does not tell it.
   */
  readonly lookAgainAtMs?: number;
  /**
   * How many of the open instance's service steps wait for a slot, and those that gave one back: each since when no Worker took
   * it, `null` where one had it to the last and got no answer from its handler, and whether one took an attempt before that. They
   * may have another slot now or wait (`effect-slots.ts`).
   */
  readonly slots: { readonly waiting: number; readonly givenBack: readonly { readonly occurrence: OccurrenceId; readonly sinceMs: number | null; readonly taken: boolean }[] };
  /**
   * What keeps the Workflow of an instance that ended or halted, `null` when nothing does or the instance is still open:
   * how many Signals it threw that the population ingress has not settled, and the earliest revision that threw one.
   */
  readonly owed: { readonly signals: number; readonly sinceRevision: number } | null;
  /**
   * Whether the committed start was answered for: a registry holds the waits it opened and the ingress answered the Signals
   * it threw. Only then is it confirmed to anyone, since whoever is told so may send a population command at once. Once it
   * holds, no later step takes it back; a Workflow closed before it held says `false` for good.
   */
  readonly startAnswered: boolean;
}

/** What `emits`, in commit order, leave an instance that is over to owe. */
export function owedSignals(emits: readonly UnsettledEmit[]): HostSnapshot["owed"] {
  const [first] = emits;
  return first === undefined ? null
    : { signals: emits.reduce((sum, { held }) => sum + held.intents.length, 0), sinceRevision: first.revision };
}

/** The failure type of an effect's Activity whose result the kernel's codec cannot read. */
export const malformedEffectResult = "malformed-effect-result";
/** The failure type of a Script in a language the host does not run. */
export const unsupportedScriptFormat = "UnsupportedScriptFormat";

/** The failure type a validator refuses with; the message is the kernel's or the host's refusal code. */
export const rejectionType = "rejected";

/** The refusal a `settle` answers when the Run's start committed nothing; the caller then reads the Run's result. */
export const startNotCommitted = "start-not-committed";

/**
 * The host's verdict for an input sent to an instance that ended or halted: nothing is left to judge it. It says nothing
 * of the Workflow, which may still run for the Signals the instance owes (`HostSnapshot.owed`).
 */
export const workflowClosed = "workflow-closed";

/**
 * The host's verdict for an input sent to an address that holds no chain the host can describe: one never started, or
 * one Temporal no longer retains. It is not `workflowClosed`, since nothing shows that an instance ever ran there.
 */
export const workflowUnknown = "workflow-unknown";
