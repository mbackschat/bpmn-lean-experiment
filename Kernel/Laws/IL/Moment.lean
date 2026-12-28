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

end Kernel.Laws.IL
