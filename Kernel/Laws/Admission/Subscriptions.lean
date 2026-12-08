module

public import Kernel.Admission.Subscriptions
public import Kernel.Laws.Flow.Walk
import all Kernel.Admission.Subscriptions

/-! # Laws of subscription admission

What admission's readings of a subscription mean, for the proofs that take an admitted program as a premise (KD4): the
closure walk's catch readings are the law's (`catchView_raised`, `compensates_iff`). An Event Sub-Process interrupts its
parent as `Kernel.Admission.Subscriptions.startInterrupts` reads it, and `Kernel.Laws.Flow.Interrupts` states exactly
that reading, so the closure walk's removals and admission's agree on a Compensation start declared interrupting
(BPMN 2.0.2 Table 10.87).
-/

public section

namespace Kernel.Laws.Admission.Subscriptions

open Kernel Kernel.Admission.Subscriptions

/-- A subscription the law's walk counts as catching a raise (`Laws.Flow.CatchesRaise`) is one `catchView` marks as
catching it: KD4's bridge for the registry's `catchesRaise` reading. -/
theorem catchView_raised {subscription : Subscription} (catches : Laws.Flow.CatchesRaise subscription) :
    (catchView subscription).raised = true := by
  rcases catches with ⟨trigger, same⟩ | ⟨trigger, same⟩ | same <;>
    simp only [Admission.Subscriptions.catchView, same]

/-- A subscription starts compensation exactly when its trigger is Compensation: KD4's bridge for the registry's
`compensationStart` reading. -/
theorem compensates_iff {subscription : Subscription} :
    compensates subscription = true ↔ subscription.trigger = .compensation := by
  unfold Admission.Subscriptions.compensates Admission.Subscriptions.catchView
  cases subscription.trigger <;> simp

/-- A start interrupts exactly when it is declared interrupting and is no Compensation start. -/
theorem startInterrupts_iff {start : Subscription} {declared : Bool} :
    startInterrupts start declared = true ↔ declared = true ∧ start.trigger ≠ .compensation := by
  unfold Admission.Subscriptions.startInterrupts Admission.Subscriptions.compensates Admission.Subscriptions.catchView
  cases start.trigger <;> simp

/-- `Laws.Flow.Interrupts` is admission's reading of an Event Sub-Process's interruption. -/
theorem interrupts_iff_startInterrupts {element : Element} :
    Laws.Flow.Interrupts element ↔ ∃ header payload start declared, element.scope? = some (header, payload) ∧
      payload.kind = .eventSubProcess start declared ∧ startInterrupts start declared = true := by
  simp only [Laws.Flow.Interrupts, startInterrupts_iff]

end Kernel.Laws.Admission.Subscriptions
