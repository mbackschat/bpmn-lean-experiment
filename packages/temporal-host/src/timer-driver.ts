/**
 * What the driver of one root Timer start knows and does next ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress),
 * Timer drivers row), pure: the driver's Workflow (`timer-driving.ts`) and the in-memory host both run on it.
 *
 * A driver goes through the due dates of one deployment's Timer start in order and asks the population to start each. It
 * asks for one date at a time, so nothing of it overlaps, and a date that brings no start is counted and never holds back
 * the next one. After an outage the oldest date that passed is asked for once and the others are counted as skipped, as CIB
 * runs an overdue job once (`timer-start-population/cycle-start-late-firing`).
 *
 * A hold stops the dates only. The start under way when it comes may still take place, and a release goes on with the
 * first date after it: whoever held a timer for weeks does not want a start at the moment of the release.
 *
 * Whoever changes the driver names the revision the change was made on, and another one is not taken: a caller whose
 * records are older than the driver, as after a restored database, must not wake a timer that was held since.
 */
import { TimerVerdictKind, type TimerVerdict } from "./port.js";

/** A root Timer start of a registered deployment, which has one driver. */
export interface TimerName {
  readonly population: string;
  readonly deploymentId: number;
  readonly startEvent: string;
}

export enum TimerDriverState {
  Active = "active",
  Held = "held",
  /** Its schedule has no further date. */
  Finished = "finished",
  /** Another version of the process is current. */
  Replaced = "replaced",
  /** Its deployment, or the Timer start in it, is not there (`stoppedBy`). */
  Stopped = "stopped",
}

/** What a caller may order; that a version was replaced is known to whoever registered the next one. */
export type TimerOrderState = TimerDriverState.Active | TimerDriverState.Held | TimerDriverState.Replaced;

/** `revision` is the one the order was made on, 0 for a driver that does not exist yet. */
export interface TimerOrder {
  readonly state: TimerOrderState;
  readonly revision: number;
}

export enum TimerNotMadeReason {
  /** The population refused the start, the start failed, or its answer was lost; the code says which. */
  Refused = "refused",
  /** The date passed while another one was late or under way. */
  Skipped = "skipped",
}

/** The dates that brought no start for one reason and code, counted; `atLeast` when there were more than were counted. */
export interface TimerNotMade {
  readonly reason: TimerNotMadeReason;
  /** The refusal's code, `null` exactly for a skipped date. */
  readonly refusal: string | null;
  readonly count: number;
  readonly atLeast: boolean;
  readonly firstDueMs: number;
  readonly lastDueMs: number;
}

export interface TimerStarted {
  readonly dueMs: number;
  readonly processInstanceId: string;
}

/** What a reader is told of a driver. */
export interface TimerDriverView {
  readonly state: TimerDriverState;
  readonly revision: number;
  /** The next date, `null` while the driver reads it, holds or ended. */
  readonly nextDueMs: number | null;
  /** The date whose start is under way, which a hold no longer stops. */
  readonly underWayDueMs: number | null;
  readonly lastStart: TimerStarted | null;
  readonly notMade: readonly TimerNotMade[];
  /** Why it stopped, `null` in every other state. */
  readonly stoppedBy: string | null;
}

/** One date of a driver. `commandId` is the identity of its first command; a command refused as too early gets one of its own (`commandOf`). */
export interface TimerDate {
  readonly dueMs: number;
  readonly commandId: string;
  readonly tooEarly: number;
  /** The first moment at which it is asked for. */
  readonly askMs: number;
}

/** Which dates before the present the next look at the schedule leaves out. */
export enum Passed {
  /** None: the oldest is the next one, however late. */
  Due = "due",
  /** All, and they are counted. */
  Skipped = "skipped",
  /** All, uncounted, since an earlier driver that Temporal forgot went through them. */
  Used = "used",
}

export interface TimerDriver {
  readonly state: TimerDriverState;
  readonly revision: number;
  /** The date up to which everything is done, `null` before the first one. */
  readonly afterMs: number | null;
  readonly passed: Passed;
  readonly next: TimerDate | null;
  readonly asking: TimerDate | null;
  readonly lastStart: TimerStarted | null;
  readonly notMade: readonly TimerNotMade[];
  readonly stoppedBy: string | null;
}

/** A look at a schedule: the first date after `afterMs`, and with `overMs` the first after that, the dates up to it told apart. */
export interface TimerLook {
  readonly afterMs: number | null;
  readonly overMs: number | null;
}

export interface PassedDates {
  readonly count: number;
  readonly atLeast: boolean;
  readonly firstDueMs: number;
  readonly lastDueMs: number;
}

/** What the look found; `lacks` is the code by which the deployment or its Timer start is not there. */
export type TimerDates =
  | { readonly next: { readonly dueMs: number; readonly commandId: string } | null; readonly passed: PassedDates | null }
  | { readonly lacks: string };

export enum TimerStepKind {
  /** The driver is at its end. */
  End = "end",
  /** Nothing until an order comes. */
  Rest = "rest",
  Look = "look",
  Sleep = "sleep",
  Ask = "ask",
}

export type TimerStep =
  | { readonly kind: TimerStepKind.End | TimerStepKind.Rest }
  | { readonly kind: TimerStepKind.Look; readonly look: TimerLook }
  | { readonly kind: TimerStepKind.Sleep; readonly ms: number }
  | { readonly kind: TimerStepKind.Ask; readonly date: TimerDate };

/** The population's answer to a date will not come, or its question failed for good: whether it started an instance is not known. */
export const timerAnswerLostCode = "host.population.timerAnswerLost";

/** The longest sleep in one piece. */
export const longestSleepMs = 30 * 24 * 60 * 60 * 1_000;

/** The longest pause before a date is asked for again that the population's clock called too early. */
const longestTooEarlyMs = 60_000;

export function beginDriver(state: Exclude<TimerOrderState, TimerDriverState.Replaced>): TimerDriver {
  return { state, revision: 1, afterMs: null, passed: Passed.Due, next: null, asking: null, lastStart: null, notMade: [], stoppedBy: null };
}

export function hasEnded(driver: TimerDriver): boolean {
  return driver.state !== TimerDriverState.Active && driver.state !== TimerDriverState.Held;
}

export function viewOf(driver: TimerDriver): TimerDriverView {
  const { state, revision, next, asking, lastStart, notMade, stoppedBy } = driver;
  return { state, revision, nextDueMs: next?.dueMs ?? null, underWayDueMs: asking?.dueMs ?? null, lastStart, notMade, stoppedBy };
}

/** The command identity of a date: the refusal of a command stands for good, so one refused as too early is asked under another. */
export function commandOf({ commandId, tooEarly }: TimerDate): string {
  return tooEarly === 0 ? commandId : `${commandId}-${String(tooEarly + 1)}`;
}

/** What the driver does at `nowMs`. A start under way comes to its answer first, whatever was ordered meanwhile. */
export function nextStep(driver: TimerDriver, nowMs: number): TimerStep {
  const { next, asking, afterMs, passed } = driver;
  if (asking !== null) return { kind: TimerStepKind.Ask, date: asking };
  if (hasEnded(driver)) return { kind: TimerStepKind.End };
  if (driver.state === TimerDriverState.Held) return { kind: TimerStepKind.Rest };
  if (next === null) return { kind: TimerStepKind.Look, look: { afterMs, overMs: passed === Passed.Due ? null : nowMs } };
  return nowMs < next.askMs ? { kind: TimerStepKind.Sleep, ms: Math.min(next.askMs - nowMs, longestSleepMs) } : { kind: TimerStepKind.Ask, date: next };
}

/**
 * The driver under `order` at `nowMs`, or `null` when it does not take it. The order that brought the present revision is
 * taken again as it was, since its first answer may have been lost.
 */
export function ordered(driver: TimerDriver, { state, revision }: TimerOrder, nowMs: number): TimerDriver | null {
  if (revision === driver.revision - 1 && state === driver.state) return driver;
  if (revision !== driver.revision || hasEnded(driver)) return null;
  const changed = { ...driver, state, revision: revision + 1 };
  if (state === driver.state) return changed;
  return state === TimerDriverState.Active
    ? { ...changed, next: null, afterMs: Math.max(driver.afterMs ?? 0, nowMs), passed: Passed.Due }
    : { ...changed, next: null };
}

/** The driver once it looked for its next date, unless an order came meanwhile, which wants another look or none. */
export function looked(driver: TimerDriver, look: TimerLook, found: TimerDates): TimerDriver {
  if (driver.state !== TimerDriverState.Active || driver.afterMs !== look.afterMs) return driver;
  if ("lacks" in found) return { ...driver, state: TimerDriverState.Stopped, stoppedBy: found.lacks };
  const { next, passed } = found;
  const afterMs = passed === null ? driver.afterMs : Math.max(driver.afterMs ?? 0, passed.lastDueMs);
  const notMade = passed === null || driver.passed === Passed.Used ? driver.notMade : noted(driver, TimerNotMadeReason.Skipped, null, passed);
  return next === null
    ? { ...driver, state: TimerDriverState.Finished, afterMs, notMade }
    : { ...driver, afterMs, notMade, next: { ...next, tooEarly: 0, askMs: wholeSecond(next.dueMs) } };
}

/** The driver once it began to ask for `date`. */
export function asked(driver: TimerDriver, date: TimerDate): TimerDriver {
  return { ...driver, asking: date, next: null };
}

/** The driver once the date it asked for was answered at `nowMs`. */
export function answered(driver: TimerDriver, verdict: TimerVerdict, nowMs: number): TimerDriver {
  const date = driver.asking;
  if (date === null) throw new TypeError("no start of the driver is under way");
  const { dueMs } = date;
  if (verdict.kind === TimerVerdictKind.TooEarly) {
    // A hold ends the date here, and so does a release after it, whose first date is a later one.
    const goesOn = driver.state === TimerDriverState.Active && (driver.afterMs === null || driver.afterMs < dueMs);
    const tooEarly = date.tooEarly + 1;
    return { ...driver, asking: null, next: goesOn ? { ...date, tooEarly, askMs: nowMs + Math.min(longestTooEarlyMs, 1_000 * 2 ** (tooEarly - 1)) } : null };
  }
  const released = driver.afterMs !== null && driver.afterMs >= dueMs;
  const done: TimerDriver = released ? { ...driver, asking: null } : { ...driver, asking: null, afterMs: dueMs, passed: Passed.Skipped };
  switch (verdict.kind) {
    case TimerVerdictKind.Started:
      return { ...done, lastStart: { dueMs, processInstanceId: verdict.processInstanceId } };
    case TimerVerdictKind.Used:
      return released ? done : { ...done, passed: Passed.Used };
    case TimerVerdictKind.Superseded:
      return { ...done, state: TimerDriverState.Replaced };
    case TimerVerdictKind.Undeployed:
      return { ...done, state: TimerDriverState.Stopped, stoppedBy: verdict.code, notMade: noted(done, TimerNotMadeReason.Refused, verdict.code, once(dueMs)) };
    case TimerVerdictKind.Refused:
      return { ...done, notMade: noted(done, TimerNotMadeReason.Refused, verdict.code, once(dueMs)) };
  }
}

const once = (dueMs: number): PassedDates => ({ count: 1, atLeast: false, firstDueMs: dueMs, lastDueMs: dueMs });

/** The first whole second not before `epochMs`, at which Temporal's timers and the population's clock agree best. */
const wholeSecond = (epochMs: number): number => Math.ceil(epochMs / 1_000) * 1_000;

function noted({ notMade }: TimerDriver, reason: TimerNotMadeReason, refusal: string | null, dates: PassedDates): readonly TimerNotMade[] {
  const at = notMade.findIndex((entry) => entry.reason === reason && entry.refusal === refusal);
  const held = notMade[at];
  if (held === undefined) return [...notMade, { reason, refusal, ...dates }];
  return notMade.with(at, { ...held, count: held.count + dates.count, atLeast: held.atLeast || dates.atLeast, lastDueMs: dates.lastDueMs });
}
