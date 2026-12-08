module

public import Kernel.Admission.MultiInstance
import all Kernel.Admission.MultiInstance

/-! # Laws of Multi-Instance admission: what a loop's readings say it does

KD4's bridge for the loop readings the closure walk takes from `Kernel.Admission.MultiInstance`
(`Kernel.AdmissionRegistry.reading`): a loop the law's walk lets run no instance (`Kernel.Laws.Flow.MayRunNone`), or
whose instance's completion may begin the next (`Kernel.Laws.Flow.NextInstance`), is one the readings mark so.
-/

public section

namespace Kernel.Laws.Admission.MultiInstance

open Kernel Kernel.Admission.MultiInstance

/-- A loop whose count is no literal positive integer may run no instance. -/
theorem mayRunNone_of {loop : MultiInstance}
    (none : ∀ count, loop.count = .cardinality (.literal (.int count)) → count ≤ 0) : mayRunNone loop = true := by
  unfold Kernel.Admission.MultiInstance.mayRunNone
  split
  · split
    · rename_i count counted
      exact decide_eq_true (none count counted)
    all_goals rfl
  all_goals rfl

/-- A sequential loop, and under `declarationDepthFirst` any, may begin its next instance as one completes. -/
theorem beginsNext_of {options : ProfileOptions} {loop : MultiInstance}
    (next : loop.mode ≠ .parallel ∨ options.branchSchedule = .declarationDepthFirst) :
    beginsNext options loop = true := by
  unfold Kernel.Admission.MultiInstance.beginsNext Kernel.Admission.MultiInstance.runsAtOnce
  rcases next with sequential | depthFirst
  · cases mode : loop.mode with
    | sequential => rfl
    | parallel => exact absurd mode sequential
  · simp only [depthFirst, Bool.or_true]

end Kernel.Laws.Admission.MultiInstance
