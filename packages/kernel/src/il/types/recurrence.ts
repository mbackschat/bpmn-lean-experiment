/**
 * Timer recurrence, transcribed from `Kernel/IL/Types/Recurrence.lean`: how a repeating Timer recurs, as CIB keeps a
 * cycle on its timer job (`TimerEntity.repeat` and `repeatOffset`) and reads it again after each firing
 * (`DurationHelper.java:42-140`, `CycleBusinessCalendar`): one record, held by an armed Timer (`TimerDetail.recurrence`),
 * by a host's Timer start offer (`Resolved` in `il/timer.ts`) and produced by arming (`armAt`). The kernel computes only
 * the forms `classify` admits; the record carries every form CIB stores, so admitting another one later changes no
 * shape. Part of `il/types.ts`, which re-exports it.
 */

/** Calendar duration components; `PnW` is `7n` days. */
export interface Duration {
  readonly years: number;
  readonly months: number;
  readonly days: number;
  readonly hours: number;
  readonly minutes: number;
  readonly seconds: number;
  readonly millis: number;
}

/**
 * The milliseconds of the components after months, which add as exact time once the calendar steps are taken
 * (`DurationImpl.java:1790-1803`); `bigint`, as Lean's `Nat` is unbounded.
 */
export function durationExactMs(duration: Duration): bigint {
  return BigInt(duration.days) * 86_400_000n + BigInt(duration.hours) * 3_600_000n + BigInt(duration.minutes) * 60_000n +
    BigInt(duration.seconds) * 1000n + BigInt(duration.millis);
}

/**
 * An ISO 8601 repeating interval (`DurationHelper.java:61-90`): its calendar `period`, and the dated `start` and `finish`
 * anchors as epoch milliseconds when the lexeme writes them (`R/start/period`, `R/period/end`, or `R/start/end`, whose
 * period is `end - start`).
 */
export interface RecurrenceInterval {
  readonly period: Duration;
  readonly start: number | null;
  readonly finish: number | null;
}

export enum RecurrenceRuleTag { Interval = "interval", Cron = "cron" }

/** What a repeating Timer's next due time follows. */
export type RecurrenceRule =
  | { readonly tag: RecurrenceRuleTag.Interval; readonly value: RecurrenceInterval }
  /** A Cron expression: the next match after each firing. */
  | { readonly tag: RecurrenceRuleTag.Cron; readonly text: string };

/**
 * How a Timer repeats after it fires: its `rule`, the firings left including the open one (`remaining`, `null`
 * unbounded, PC-TIMER-02), and CIB's `repeatOffset`, the milliseconds by which a changed due date moved every later
 * occurrence (`DurationHelper#getDateAfterRepeat`, `TimerEntity.setRepeatOffset`). A cycle is captured once armed
 * (PC-TIMER-03).
 */
export interface TimerRecurrence {
  readonly rule: RecurrenceRule;
  readonly remaining: number | null;
  readonly repeatOffsetMs: number;
}
