/**
 * One-shot Temporal Schedules whose single action fires one Timer-start occurrence through the population
 * (`runTimerStartFiring`).
 *
 * A Schedule is the host's realization of a root Timer start ([architecture](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * the caller names an occurrence of a registered deployment by its due instant, and the host fires it once, durably,
 * at the first whole UTC second not before it, since a calendar spec has no finer unit. The kernel decides at the
 * firing whether the occurrence starts an instance. The stored Schedule is compared with what the caller expects
 * through a memo the caller owns, so drift in the action is found without decoding its arguments.
 */
import type { JsonValue } from "./port.js";
import { timerFiringWorkflowType, type CommandAnswer, type TimerFiringArgs } from "./population-contract.js";

/** A missed occurrence is taken late only within this window; later than that, the Schedule reports it missed. */
export const scheduleCatchupWindowMs = 60_000;

/**
 * How long after its action instant a Schedule may have taken its action up without having recorded it. Temporal gives
 * up a start that is still unanswered at the end of the catch-up window (Server 1.31.2,
 * `service/worker/scheduler/workflow.go`, `startWorkflow`) and never repeats it; the second window allows for a late
 * record and for a reader whose clock runs ahead.
 */
const scheduleTakeUpBoundMs = 2 * scheduleCatchupWindowMs;

/**
 * How long after its last event Temporal keeps a Schedule with nothing left to do before it forgets it and lets its
 * identifier be used again (Server 1.31.2, `service/worker/scheduler/workflow.go`, `RetentionTime`); a paused one it keeps.
 */
const scheduleForgottenAfterMs = 7 * 24 * 60 * 60 * 1_000;

/** The instant a Schedule fires the occurrence due at `dueMs`: the first whole UTC second not before it. */
export function scheduleActionAtMs(dueMs: number): number {
  return Math.ceil(dueMs / 1_000) * 1_000;
}

export interface OneShotScheduleRequest {
  readonly scheduleId: string;
  /** The occurrence the action fires; its due instant decides when (`scheduleActionAtMs`). */
  readonly firing: TimerFiringArgs;
  /** Compared verbatim by `assessSchedule`; the caller's fingerprint of everything above. */
  readonly memo: Readonly<Record<string, JsonValue>>;
  /** Creates the Schedule paused, so that it holds its identifier and never fires. */
  readonly paused?: boolean;
}

export enum ScheduleCreation {
  Created = "created",
  AlreadyExists = "alreadyExists",
}

export enum SchedulePhase {
  Pending = "pending",
  /** The one action was taken up and its result is not recorded yet; a later read tells what became of it. */
  Firing = "firing",
  /**
   * The one action was taken up, and the Schedule can no longer record what it started. That is no finding about the occurrence:
   * the action of a second Schedule of it ends so where the first one's firing Workflow, whose ID it has as well, still runs.
   */
  Unrecorded = "unrecorded",
  Started = "started",
  Missed = "missed",
  /**
   * The service passed the action instant without taking the action up or counting it as missed: the Schedule was created
   * after the instant or was paused across it. Nothing is left to fire.
   */
  Lapsed = "lapsed",
  /**
   * As `Lapsed`, but created so long after the action instant that Temporal may have forgotten an earlier Schedule of the
   * identifier: this one's counters do not tell whether that one fired.
   */
  Unwitnessed = "unwitnessed",
  /** Another installation holds the identifier: see {@link isForeignSchedule}. */
  Foreign = "foreign",
  Drift = "drift",
  InvalidPhase = "invalidPhase",
}

export type ScheduleAssessment =
  | { readonly phase: SchedulePhase.Pending | SchedulePhase.Firing | SchedulePhase.Lapsed | SchedulePhase.Unwitnessed; readonly paused: boolean }
  | { readonly phase: SchedulePhase.Started; readonly paused: boolean; readonly workflowId: string }
  | { readonly phase: SchedulePhase.Missed; readonly paused: boolean }
  | { readonly phase: SchedulePhase.Foreign }
  | { readonly phase: SchedulePhase.Unrecorded | SchedulePhase.Drift | SchedulePhase.InvalidPhase; readonly evidence: string };

/** What `assessSchedule` reads of a stored Schedule; `ScheduleClient.describe` projects the SDK description onto it. */
export interface StoredSchedule {
  readonly scheduleId: string;
  readonly workflowType: string;
  readonly taskQueue: string;
  readonly workflowId: string;
  readonly memo: JsonValue;
  readonly startAtEpochMs: number | null;
  readonly endAtEpochMs: number | null;
  readonly overlapSkip: boolean;
  readonly catchupWindowMs: number;
  readonly paused: boolean;
  readonly remainingActions: number | null;
  readonly actionsTaken: number;
  readonly actionsMissed: number;
  readonly actionsSkipped: number;
  readonly nextActionEpochMs: readonly number[];
  /** Workflow IDs of the taken actions' firing Workflows, recent ones first-to-last, then running ones. */
  readonly recentWorkflowIds: readonly string[];
  readonly runningWorkflowIds: readonly string[];
  /** When Temporal created the Schedule, by its clock. */
  readonly createdAtEpochMs: number;
  /** When the host read this, by the reader's clock. */
  readonly observedAtEpochMs: number;
}

export interface ExpectedSchedule {
  readonly scheduleId: string;
  readonly dueAtEpochMs: number;
  /** The firing Workflow's ID base (`timerFiringWorkflowId`). */
  readonly workflowIdBase: string;
  readonly taskQueue: string;
  readonly memo: Readonly<Record<string, JsonValue>>;
}

function sameJson(left: unknown, right: unknown): boolean {
  if (left === right) return true;
  if (Array.isArray(left) || Array.isArray(right)) {
    return Array.isArray(left) && Array.isArray(right) && left.length === right.length &&
      left.every((value, index) => sameJson(value, right[index]));
  }
  if (left === null || right === null || typeof left !== "object" || typeof right !== "object") return false;
  const leftKeys = Object.keys(left).sort();
  const rightKeys = Object.keys(right).sort();
  return leftKeys.length === rightKeys.length && leftKeys.every((key, index) => key === rightKeys[index] &&
    sameJson((left as Record<string, unknown>)[key], (right as Record<string, unknown>)[key]));
}

/**
 * Whether the Schedule belongs to an installation on another Task Queue than `taskQueue`. A Schedule ID names neither, so two
 * installations in one Namespace meet at it when both plan the same process, version and schedule.
 */
export const isForeignSchedule = (stored: StoredSchedule, taskQueue: string): boolean => stored.taskQueue !== taskQueue;

function immutableDrift(stored: StoredSchedule, expected: ExpectedSchedule): string | null {
  const actionAt = scheduleActionAtMs(expected.dueAtEpochMs);
  if (stored.scheduleId !== expected.scheduleId) return "Schedule identity drifted.";
  if (stored.startAtEpochMs !== actionAt || stored.endAtEpochMs !== actionAt) {
    return "Schedule occurrence drifted.";
  }
  if (!stored.overlapSkip || stored.catchupWindowMs !== scheduleCatchupWindowMs) return "Schedule policy drifted.";
  if (stored.workflowType !== timerFiringWorkflowType || stored.workflowId !== expected.workflowIdBase || !sameJson(stored.memo, expected.memo)) {
    return "Schedule action drifted.";
  }
  return null;
}

/**
 * Separates the immutable stored Schedule from its one-action phase: pending before the action instant, firing while its
 * single action runs, started once it ran (naming the firing Workflow it started), missed when the catch-up window
 * passed without it. Temporal looks for actions only after the instant it last processed, which is its creation at first,
 * and skips the time it spent paused without counting it (Server 1.31.2, `service/worker/scheduler/workflow.go`, `run` and
 * `processTimeRange`), so an instant passed either way leaves the action unspent with none to come. Temporal spends the remaining action before it starts the Workflow and counts the action as taken
 * only after, so a read between the two shows neither; an action whose start failed shows the same for good
 * (`Unrecorded`), and only the time tells them apart.
 *
 * Counters speak for the Schedule that holds the identifier now. Until Temporal can have forgotten one that fired, no
 * other held it before; both instants compared for that are Temporal's own, so a late reader changes nothing.
 */
export function assessSchedule(stored: StoredSchedule, expected: ExpectedSchedule): ScheduleAssessment {
  if (isForeignSchedule(stored, expected.taskQueue)) return { phase: SchedulePhase.Foreign };
  const drift = immutableDrift(stored, expected);
  if (drift !== null) return { phase: SchedulePhase.Drift, evidence: drift };
  const quiet = stored.actionsSkipped === 0;
  if (stored.remainingActions === 1 && stored.actionsTaken === 0 && stored.actionsMissed === 0 && quiet &&
      stored.recentWorkflowIds.length === 0 && stored.runningWorkflowIds.length === 0 &&
      stored.nextActionEpochMs.length === 1 && stored.nextActionEpochMs[0] === scheduleActionAtMs(expected.dueAtEpochMs)) {
    return { phase: SchedulePhase.Pending, paused: stored.paused };
  }
  if (stored.remainingActions === 0 && stored.actionsTaken === 0 && stored.actionsMissed === 0 && quiet &&
      stored.recentWorkflowIds.length === 0 && stored.runningWorkflowIds.length === 0 &&
      stored.nextActionEpochMs.length === 0) {
    return stored.observedAtEpochMs <= scheduleActionAtMs(expected.dueAtEpochMs) + scheduleTakeUpBoundMs
      ? { phase: SchedulePhase.Firing, paused: stored.paused }
      : { phase: SchedulePhase.Unrecorded, evidence: "The Schedule took its action up but never recorded a started Workflow." };
  }
  if (stored.remainingActions === 0 && stored.actionsTaken === 1 && stored.actionsMissed === 0 && quiet &&
      stored.nextActionEpochMs.length === 0) {
    const started = new Set([...stored.recentWorkflowIds, ...stored.runningWorkflowIds]);
    const [workflowId] = started;
    if (started.size !== 1 || workflowId === undefined) {
      return { phase: SchedulePhase.InvalidPhase, evidence: "A started Schedule must name exactly one Workflow." };
    }
    return { phase: SchedulePhase.Started, paused: stored.paused, workflowId };
  }
  if (stored.remainingActions === 1 && stored.actionsTaken === 0 && stored.actionsMissed <= 1 && quiet &&
      stored.recentWorkflowIds.length === 0 && stored.runningWorkflowIds.length === 0 &&
      stored.nextActionEpochMs.length === 0) {
    if (stored.actionsMissed === 1) return { phase: SchedulePhase.Missed, paused: stored.paused };
    const only = stored.createdAtEpochMs < scheduleActionAtMs(expected.dueAtEpochMs) + scheduleForgottenAfterMs;
    return { phase: only ? SchedulePhase.Lapsed : SchedulePhase.Unwitnessed, paused: stored.paused };
  }
  return { phase: SchedulePhase.InvalidPhase, evidence: "Schedule counters describe neither pending, firing, started, missed nor lapsed." };
}

/**
 * What a paused Schedule with its action unspent still stands in the way of. Its identifier refuses every later create
 * of the same Schedule, and one created after the action instant has no action, so it may go once the service itself
 * passed the instant. A paused Schedule notices that only when something wakes it (`SleepWhilePaused`), such as another
 * pause. The bound allows for a create that reaches a server whose clock runs behind.
 */
export enum ScheduleHold {
  None = "none",
  Unreached = "unreached",
  Unprocessed = "unprocessed",
}

export function scheduleHold(stored: StoredSchedule): ScheduleHold {
  if (!stored.paused || stored.remainingActions === 0) return ScheduleHold.None;
  if (stored.observedAtEpochMs <= (stored.endAtEpochMs ?? Infinity) + scheduleTakeUpBoundMs) return ScheduleHold.Unreached;
  return stored.nextActionEpochMs.length === 0 ? ScheduleHold.None : ScheduleHold.Unprocessed;
}

/**
 * What a started action's firing Workflow reached: still running, the population's answer to its `timerStart`, or a
 * failure, either before any answer (a refusal before acceptance, such as a configuration conflict) or because the answer
 * cannot be read.
 */
export type TimerFiringOutcome =
  | { readonly kind: "running" }
  | { readonly kind: "answered"; readonly answer: CommandAnswer }
  | { readonly kind: "failed"; readonly evidence: string };

/** The Schedule operations the engine API uses; `ScheduleClient` is the Temporal realization. */
export interface ScheduleHost {
  create(request: OneShotScheduleRequest): Promise<ScheduleCreation>;
  /** `null` when no Schedule has the identifier. */
  describe(scheduleId: string): Promise<StoredSchedule | null>;
  /** The outcome of the firing Workflow `workflowId`, which a started action names; `null` when no such Workflow is retained. */
  firing(workflowId: string): Promise<TimerFiringOutcome | null>;
  /** Pausing a paused Schedule makes the service process the time that passed since. */
  pause(scheduleId: string): Promise<void>;
  /** Deleting an absent Schedule succeeds: the caller's intent, no Schedule, holds. */
  delete(scheduleId: string): Promise<void>;
}
