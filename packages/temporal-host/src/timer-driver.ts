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
 * first date after it: whoever held a timer for weeks does not want a start at the moment of the release. The dates that
 * passed before the hold, while the driver was active, are counted as skipped at the release; those of the hold are not.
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
  /** Its deployment, the Timer start in it, or the whole population is not there (`stoppedBy`). */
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
  /** The population refused the start, or the start failed; the code says why. */
  Refused = "refused",
  /** The answer will not come, so whether the date began an instance is not known. */
  AnswerLost = "answerLost",
  /** The date passed while another one was late or under way. */
  Skipped = "skipped",
}

/** The dates of which no start is known for one reason and code, counted; `atLeast` when there were more than were counted. */
export interface TimerNotMade {
  readonly reason: TimerNotMadeReason;
  /** The code of a refusal, `null` for every other reason. */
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

/** Dates that the driver leaves out: those after `afterMs`, `null` for all from the first, and not after `upToMs`. */
export interface TimerSpan {
  readonly afterMs: number | null;
  readonly upToMs: number;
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
  /** The dates before each hold that the next look counts; a look that succeeds empties it. */
  readonly beforeHolds: readonly TimerSpan[];
  readonly next: TimerDate | null;
  readonly asking: TimerDate | null;
  readonly lastStart: TimerStarted | null;
  readonly notMade: readonly TimerNotMade[];
  readonly stoppedBy: string | null;
}

/** A look at a schedule: the first date after `afterMs` that is in none of the spans `leftOut`, whose dates are told apart. */
export interface TimerLook {
  readonly afterMs: number | null;
  readonly leftOut: readonly TimerSpan[];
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

/** The longest sleep in one piece. */
export const longestSleepMs = 30 * 24 * 60 * 60 * 1_000;

/** The longest pause before a date is asked for again that the population's clock called too early. */
const longestTooEarlyMs = 60_000;

export function beginDriver(state: Exclude<TimerOrderState, TimerDriverState.Replaced>): TimerDriver {
  return { state, revision: 1, afterMs: null, passed: Passed.Due, beforeHolds: [], next: null, asking: null, lastStart: null, notMade: [], stoppedBy: null };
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
  const { next, asking, afterMs, passed, beforeHolds } = driver;
  if (asking !== null) return { kind: TimerStepKind.Ask, date: asking };
  if (hasEnded(driver)) return { kind: TimerStepKind.End };
  if (driver.state === TimerDriverState.Held) return { kind: TimerStepKind.Rest };
  if (next === null) return { kind: TimerStepKind.Look, look: { afterMs, leftOut: passed === Passed.Due ? beforeHolds : [{ afterMs, upToMs: nowMs }] } };
  return nowMs < next.askMs ? { kind: TimerStepKind.Sleep, ms: Math.min(next.askMs - nowMs, longestSleepMs) } : { kind: TimerStepKind.Ask, date: next };
}

/**
 * Whether a driver is as `order` wants it already: by an earlier sending of the order, whose answer may have been lost, or, for
 * `replaced`, because it ended so by itself.
 */
export function isAsOrdered(driver: Pick<TimerDriver, "state" | "revision">, { state, revision }: TimerOrder): boolean {
  return state === driver.state && (revision === driver.revision - 1 || state === TimerDriverState.Replaced);
}

/** The driver under `order` at `nowMs`, or `null` when it does not take it. */
export function ordered(driver: TimerDriver, order: TimerOrder, nowMs: number): TimerDriver | null {
  if (isAsOrdered(driver, order)) return driver;
  const { state, revision } = order;
  if (revision !== driver.revision || hasEnded(driver)) return null;
  const changed = { ...driver, state, revision: revision + 1 };
  if (state === driver.state) return changed;
  return state === TimerDriverState.Active
    ? { ...changed, next: null, afterMs: Math.max(driver.afterMs ?? 0, nowMs), passed: Passed.Due }
    : { ...changed, next: null, beforeHolds: driver.state === TimerDriverState.Active ? withHoldAt(driver, nowMs) : driver.beforeHolds };
}

/** The spans to count once an active driver is held at `nowMs`. The date under way has its own answer, and what an earlier driver used is not counted. */
function withHoldAt({ beforeHolds, passed, asking, afterMs }: TimerDriver, nowMs: number): readonly TimerSpan[] {
  const from = asking === null || afterMs !== null && afterMs >= asking.dueMs ? afterMs : asking.dueMs;
  return passed === Passed.Used || from !== null && from >= nowMs ? beforeHolds : [...beforeHolds, { afterMs: from, upToMs: nowMs }];
}

/** The driver once it looked for its next date, unless an order came meanwhile, which wants another look or none. */
export function looked(driver: TimerDriver, look: TimerLook, found: TimerDates): TimerDriver {
  if (driver.state !== TimerDriverState.Active || driver.afterMs !== look.afterMs) return driver;
  if ("lacks" in found) return { ...driver, state: TimerDriverState.Stopped, stoppedBy: found.lacks };
  const { next, passed } = found;
  const afterMs = passed === null ? driver.afterMs : Math.max(driver.afterMs ?? 0, passed.lastDueMs);
  const notMade = passed === null || driver.passed === Passed.Used ? driver.notMade : noted(driver, TimerNotMadeReason.Skipped, null, passed);
  const done = { ...driver, afterMs, notMade, beforeHolds: [] };
  return next === null
    ? { ...done, state: TimerDriverState.Finished }
    : { ...done, next: { ...next, tooEarly: 0, askMs: wholeSecond(next.dueMs) } };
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
    // A hold ends the date here, and so does a release after it, whose first date is a later one; it had passed before the hold.
    const goesOn = driver.state === TimerDriverState.Active && (driver.afterMs === null || driver.afterMs < dueMs);
    if (!goesOn) return { ...driver, asking: null, notMade: hasEnded(driver) ? driver.notMade : noted(driver, TimerNotMadeReason.Skipped, null, once(dueMs)) };
    const tooEarly = date.tooEarly + 1;
    return { ...driver, asking: null, next: { ...date, tooEarly, askMs: nowMs + Math.min(longestTooEarlyMs, 1_000 * 2 ** (tooEarly - 1)) } };
  }
  const released = driver.afterMs !== null && driver.afterMs >= dueMs;
  const done: TimerDriver = released ? { ...driver, asking: null } : { ...driver, asking: null, afterMs: dueMs, passed: Passed.Skipped };
  switch (verdict.kind) {
    case TimerVerdictKind.Started:
      return { ...done, lastStart: { dueMs, processInstanceId: verdict.processInstanceId } };
    case TimerVerdictKind.Used:
      return { ...done, passed: released ? done.passed : Passed.Used, beforeHolds: [] };
    case TimerVerdictKind.Superseded:
      return { ...done, state: TimerDriverState.Replaced };
    case TimerVerdictKind.Undeployed:
      return { ...done, state: TimerDriverState.Stopped, stoppedBy: verdict.code, notMade: noted(done, TimerNotMadeReason.Refused, verdict.code, once(dueMs)) };
    case TimerVerdictKind.Gone:
      return { ...done, state: TimerDriverState.Stopped, stoppedBy: verdict.code, notMade: noted(done, TimerNotMadeReason.AnswerLost, null, once(dueMs)) };
    case TimerVerdictKind.Refused:
      return { ...done, notMade: noted(done, TimerNotMadeReason.Refused, verdict.code, once(dueMs)) };
    case TimerVerdictKind.AnswerLost:
      return { ...done, notMade: noted(done, TimerNotMadeReason.AnswerLost, null, once(dueMs)) };
  }
}

const once = (dueMs: number): PassedDates => ({ count: 1, atLeast: false, firstDueMs: dueMs, lastDueMs: dueMs });

/** The first whole second not before `epochMs`, at which Temporal's timers and the population's clock agree best. */
const wholeSecond = (epochMs: number): number => Math.ceil(epochMs / 1_000) * 1_000;

function noted({ notMade }: TimerDriver, reason: TimerNotMadeReason, refusal: string | null, dates: PassedDates): readonly TimerNotMade[] {
  const at = notMade.findIndex((entry) => entry.reason === reason && entry.refusal === refusal);
  const held = notMade[at];
  if (held === undefined) return [...notMade, { reason, refusal, ...dates }];
  return notMade.with(at, { ...held, ...together(held, dates) });
}

/** The count of both, `later` being the later dates. */
export function together(earlier: PassedDates, later: PassedDates): PassedDates {
  return { count: earlier.count + later.count, atLeast: earlier.atLeast || later.atLeast, firstDueMs: earlier.firstDueMs, lastDueMs: later.lastDueMs };
}
