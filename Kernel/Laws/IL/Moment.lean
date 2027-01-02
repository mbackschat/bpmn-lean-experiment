module

public import Kernel.IL.Moment
import all Kernel.IL.Moment

/-! # Laws of the calendar

What `Kernel.IL.Moment` computes, for the laws of the modules that read it. This is the one module that sees its bodies
(guard 5). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.IL

open Kernel

/-- An instant whose text has a year of four digits lies from the first instant of the year 1 to the last of 9999. -/
theorem withinYears_bounds {ms : Int} (within : Moment.withinYears ms = true) :
    -62135596800000 ≤ ms ∧ ms ≤ 253402300799999 := by
  simp only [Moment.withinYears, Bool.and_eq_true] at within
  exact ⟨of_decide_eq_true within.1, of_decide_eq_true within.2⟩

/-- A limit a decision table reads is a value a variable may hold. -/
theorem localDateTime_within {chars : List Char} {ms : Int} (read : Moment.localDateTime? chars = some ms) :
    Moment.withinYears ms = true := by
  unfold Moment.localDateTime? at read
  split at read
  · exact nomatch read
  · split at read
    · split at read
      · rename_i within
        exact Option.some.inj read ▸ within
      · exact nomatch read
    all_goals exact nomatch read

/-- A date a decision table gives is a value a variable may hold. -/
theorem zonedDateTime_within {chars : List Char} {ms : Int} (read : Moment.zonedDateTime? chars = some ms) :
    Moment.withinYears ms = true := by
  unfold Moment.zonedDateTime? at read
  split at read
  · exact nomatch read
  · split at read
    · split at read
      · rename_i within
        simp only [Bool.and_eq_true] at within
        exact Option.some.inj read ▸ within.2
      · exact nomatch read
    all_goals exact nomatch read

/-- A text a `date` column reads names a whole second of the Gregorian calendar, so `SimpleDateFormat`, which drops a
fraction and counts earlier days in the Julian calendar, gives the same instant. -/
theorem columnDateTime_exact {chars : List Char} {ms : Int} (read : Moment.columnDateTime? chars = some ms) :
    ms % 1000 = 0 ∧ Moment.gregorianStart ≤ ms ∧ Moment.withinYears ms = true := by
  unfold Moment.columnDateTime? at read
  split at read
  · rename_i found
    split at read
    · rename_i bounds
      obtain rfl := Option.some.inj read
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds
      exact ⟨bounds.1, bounds.2, localDateTime_within found⟩
    · exact nomatch read
  · exact nomatch read

end Kernel.Laws.IL
