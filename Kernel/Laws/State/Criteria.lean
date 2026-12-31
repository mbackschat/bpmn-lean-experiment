module

public import Kernel.State.Criteria
import all Kernel.State.Criteria

/-! # Laws of the criteria a command may carry

What `criteriaRefusal` answers for a delivery that names no key, which the commit's check asks with
(`Step.keyRefusal?`). This is the one module that sees the body of `Kernel.State.Criteria`. Nothing executable imports
this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

/-- No reading refuses a command that carries no criterion. -/
theorem criteriaRefusal_nil (reading : MessageCorrelation) (startOnly : Bool) :
    criteriaRefusal [reading] startOnly [] = none := by
  cases reading <;> simp [criteriaRefusal, targetsRepeat]

end Kernel.Laws.State
