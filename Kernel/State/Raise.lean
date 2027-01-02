module

public import Kernel.State.Slots
public import Kernel.State.Fired

/-! # Raised events and instance failures

What a thrown event carries and where its search starts, and how a process instance fails. Part of `Kernel.State`,
which re-exports it.
-/

public section

namespace Kernel

/-- Guarded type: `Kernel.Feature.Propagation` owns matching on it; `Kernel.Feature.Subscriptions`' `catches` is the
cross-owner query. A thrown event that propagates to a catcher. -/
inductive Raised where
  | error (code : String) (message : Option String)
  | escalation (code : String)
  | cancel

def Raised.isCancel : Raised → Bool
  | .cancel => true
  | .error _ _ => false
  | .escalation _ => false

/-- Where a raised event starts its search: the throwing element, the scope occurrence it ran in, its activation and
`thrower`, the key of the occurrence that threw it, which the search reads to find the thrower, never its public
activation; `none` for a flow's take listener, whose source occurrence has left (R-18), which `role` names. `host` is the Activity occurrence that raised it, whose boundaries are searched first; `none` for a
throw Event. `patch` is the result an effect's business Error carries while `host` still runs, its mapped Error-path
outputs not yet written (`Propagation.raise`). `decided` is the catch an Error exit's re-raise takes as recorded at the
throw (`DecidedCatch`), searching nothing. `offers` are the writes a raising listener's micro-step left unoffered, which the
raise offers once its catch is decided, or hands to a catcher that begins at once (`State.raiseCarrying`, R-18's
witness 6); every other raise carries none. -/
structure Origin where
  element : ElementId
  scope : ScopeOccurrenceId
  activation : Issue
  thrower : Option OccurrenceId
  /-- The counter `activation` numbers on, which the thrower's public name carries (`Propagation.throwerRef`): a
  Multi-Instance body's for a take listener's raise on a flow the body left by (R-18), else the element's own. -/
  role : ActivationRole := .element
  host : Option OccurrenceId := none
  patch : List (String × Value) := []
  decided : Option DecidedCatch := none
  offers : List WriteEvent := []

/-- The failure of a process instance: the Error, the occurrence it surfaced at, and the named occurrences related to
it (a compensation failure names its trigger and handler). -/
structure InstanceFailure where
  code : String
  message : Option String
  occurrence : OccurrenceName
  related : List (String × OccurrenceName) := []

end Kernel
