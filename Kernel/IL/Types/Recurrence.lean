module

/-! # Timer recurrence

How a repeating Timer recurs, as CIB keeps a cycle on its timer job (`TimerEntity.repeat` and `repeatOffset`) and reads
it again after each firing (`DurationHelper.java:42-140`, `CycleBusinessCalendar`): one record, held by an armed Timer
(`TimerDetail.recurrence`), by a host's Timer start offer (`Kernel.Timer.Resolved.cycle`) and produced by arming
(`Kernel.Timer.armAt`). The kernel computes only the forms `Kernel.Timer.classify` admits; the record carries every
form CIB stores, so admitting another one later changes no shape. Part of `Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel.Timer

/-- Calendar duration components; `PnW` is `7n` days. -/
structure Duration where
  years : Nat := 0
  months : Nat := 0
  days : Nat := 0
  hours : Nat := 0
  minutes : Nat := 0
  seconds : Nat := 0
  millis : Nat := 0
  deriving DecidableEq

/-- The milliseconds of the components after months, which add as exact time once the calendar steps are taken
(`DurationImpl.java:1790-1803`). -/
def Duration.exactMs (duration : Duration) : Nat :=
  duration.days * 86400000 + duration.hours * 3600000 + duration.minutes * 60000 + duration.seconds * 1000 +
    duration.millis

end Kernel.Timer

namespace Kernel

/-- An ISO 8601 repeating interval (`DurationHelper.java:61-90`): its calendar `period`, and the dated `start` and
`finish` anchors as epoch milliseconds when the lexeme writes them (`R/start/period`, `R/period/end`, or `R/start/end`,
whose period is `end - start`). -/
structure RecurrenceInterval where
  period : Timer.Duration
  start : Option Nat := none
  finish : Option Nat := none
  deriving DecidableEq

/-- What a repeating Timer's next due time follows. -/
inductive RecurrenceRule where
  | interval (value : RecurrenceInterval)
  /-- A Cron expression: the next match after each firing. -/
  | cron (text : String)
  deriving DecidableEq

/-- How a Timer repeats after it fires: its `rule`, the firings left including the open one (`remaining`, `none`
unbounded, PC-TIMER-02), and CIB's `repeatOffset`, the milliseconds by which a changed due date moved every later
occurrence (`DurationHelper#getDateAfterRepeat`, `TimerEntity.setRepeatOffset`). A cycle is captured once armed
(PC-TIMER-03). -/
structure TimerRecurrence where
  rule : RecurrenceRule
  remaining : Option Nat := none
  repeatOffsetMs : Int := 0
  deriving DecidableEq

end Kernel
