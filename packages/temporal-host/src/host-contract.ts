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
  /** Start-to-close bound of an effect's Activity, a transport limit: a breach is retried and never reaches the kernel. */
  readonly effectStartToCloseMs: number;
  /** Overrides the history length derived from the program's requirements, so a test can force a rollover. */
  readonly historyEventBudget: number | null;
}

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
      readonly holds?: HeldSteps;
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

/** A host-generated input the kernel did not commit although its wait is open: the schedule cannot go on. */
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

/** A host view without its journal, which the publication pages carry. */
export type SnapshotView = Omit<HostView, "journal">;

export function snapshotView(view: HostView): SnapshotView {
  const { journal: _journal, ...open } = view;
  return open;
}

/** A step whose arrival could not commit: its work rests until a caller releases `number`, which no later hold has. */
export interface HeldStep {
  readonly number: number;
  readonly work: "timer" | "effect";
  readonly key: string;
  readonly occurrence: OccurrenceId;
  readonly code: string;
}

/** The holds a chain carries, and how many it ever issued. */
export interface HeldSteps {
  readonly issued: number;
  readonly open: readonly HeldStep[];
}

export interface HoldRelease {
  readonly firstRunId: string;
  readonly number: number;
  readonly occurrence: OccurrenceId;
  readonly commandId: string;
}

export interface HostSnapshot {
  readonly holds?: readonly HeldStep[];
  /** The first Run of the chain that answers: the instance, whose Workflow ID another may have after the retention period. */
  readonly firstRunId: string;
  readonly revision: number;
  /** `null` before a committed start. */
  readonly view: SnapshotView | null;
  readonly halt: Halt | null;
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
