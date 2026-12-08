module

public import Kernel.Admission.Subscriptions
import all Kernel.Admission.Subscriptions

/-! # Laws of subscription admission

What admission's readings of a subscription mean, for the proofs that take an admitted program as a premise (KD4): an
Event Sub-Process interrupts its parent as `Kernel.Admission.Subscriptions.startInterrupts` reads it, which exempts a
Compensation start declared interrupting (BPMN 2.0.2 Table 10.87).
-/

public section

namespace Kernel.Laws.Admission.Subscriptions

open Kernel Kernel.Admission.Subscriptions

/-- A start interrupts exactly when it is declared interrupting and is no Compensation start. -/
theorem startInterrupts_iff {start : Subscription} {declared : Bool} :
    startInterrupts start declared = true ↔ declared = true ∧ start.trigger ≠ .compensation := by
  unfold Admission.Subscriptions.startInterrupts Admission.Subscriptions.compensates Admission.Subscriptions.catchView
  cases start.trigger <;> simp

end Kernel.Laws.Admission.Subscriptions
