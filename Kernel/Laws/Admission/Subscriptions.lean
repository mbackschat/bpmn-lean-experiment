module

public import Kernel.Admission.Subscriptions
public import Kernel.Admission.Subscriptions.Starts
public import Kernel.Laws.Flow.Walk
public import Kernel.Laws.IL.Types
import all Kernel.Admission.Subscriptions
import all Kernel.Admission.Subscriptions.Starts

/-! # Laws of subscription admission

What admission's readings of a subscription mean, for the proofs that take an admitted program as a premise (KD4): the
closure walk's catch readings are the law's (`catchView_raised`, `compensates_iff`). An Event Sub-Process interrupts its
parent as `Kernel.Admission.Subscriptions.startInterrupts` reads it (`startInterrupts_iff`), and
`Kernel.Laws.Flow.Interrupts` states exactly that reading (`Kernel.Laws.AdmissionRegistry.interrupts_iff_startInterrupts`),
so the closure walk's removals and admission's agree on a Compensation start declared interrupting (BPMN 2.0.2 Table
10.87). An admitted Cancel boundary hangs on a Transaction and interrupts (`cancel_of_boundaries`).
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

/-- A subscription the reading says takes an Error of `code` surely takes it (`Laws.Flow.CatchesError`). -/
theorem catchesError_of {subscription : Subscription} {code : Option String} (listens : catchesError subscription code = true) :
    Laws.Flow.CatchesError subscription code := by
  unfold Admission.Subscriptions.catchesError Admission.Subscriptions.catchView at listens
  cases same : subscription.trigger with
  | error trigger =>
    refine ⟨trigger, same, ?_⟩
    cases named : trigger.code <;> simp_all
  | _ => simp_all

/-- A start interrupts exactly when it is declared interrupting and is no Compensation start. -/
theorem startInterrupts_iff {start : Subscription} {declared : Bool} :
    startInterrupts start declared = true ↔ declared = true ∧ start.trigger ≠ .compensation := by
  unfold Admission.Subscriptions.startInterrupts Admission.Subscriptions.compensates Admission.Subscriptions.catchView
  cases start.trigger <;> simp

/-- Every step of a fold `boundaries` admits succeeded on its boundary, from some host record. -/
theorem boundary_of_foldlM {options : ProfileOptions} {reading : Reading} {host : Host} :
    ∀ {list : List Boundary} {seen : Declared} {result : Declared},
      list.foldlM (boundary options reading host) seen = .ok result → ∀ entry ∈ list,
        ∃ earlier later, boundary options reading host earlier entry = .ok later
  | [], _, _, _, entry, member => absurd member List.not_mem_nil
  | first :: rest, seen, result, folded, entry, member => by
    rw [List.foldlM_cons] at folded
    cases step : boundary options reading host seen first with
    | error code => simp [step] at folded; cases folded
    | ok next =>
      rw [step] at folded
      rcases List.mem_cons.mp member with same | later
      · exact ⟨seen, next, same ▸ step⟩
      · exact boundary_of_foldlM folded entry later

/-- A Cancel boundary `boundaries` admits hangs on a Transaction (`boundary.cancel.host`) and interrupts
(`boundary.cancel.nonInterrupting`). -/
theorem cancel_of_boundaries {options : ProfileOptions} {reading : Reading} {host : Host} {list : List Boundary}
    (passed : boundaries options reading host list = none) {entry : Boundary} (member : entry ∈ list)
    (cancel : entry.subscription.trigger = .cancel) : host.transaction = true ∧ entry.interrupting = true := by
  unfold Kernel.Admission.Subscriptions.boundaries at passed
  cases folded : list.foldlM (boundary options reading host) {} with
  | error code => simp [folded] at passed
  | ok result =>
    obtain ⟨earlier, later, step⟩ := boundary_of_foldlM folded entry member
    unfold Kernel.Admission.Subscriptions.boundary at step
    split at step
    · cases step
    · simp only [cancel] at step
      cases transaction : host.transaction <;> cases interrupting : entry.interrupting <;>
        simp_all [bind, Except.bind]

/-- A start whose trigger `start` admits does not catch Cancel (`start.cancel`). -/
theorem catchView_cancel_of_start {options : ProfileOptions} {reading : Reading} {nested : Bool}
    {subscription : Subscription} (passed : start options reading nested subscription = none) :
    (catchView subscription).cancel = false := by
  unfold start triggered at passed
  unfold catchView
  cases trigger : subscription.trigger <;> simp_all

/-- An Event Sub-Process whose kind's start `eventSubProcessStartEvent` admits against `starts`, none of which catches
Cancel, does not start on Cancel: the comparison reads Cancel exactly, beside the `Repr`. -/
theorem cancel_of_eventSubProcessStartEvent {start : Subscription} {starts : List Subscription}
    (passed : eventSubProcessStartEvent start starts = none)
    (admitted : ∀ candidate ∈ starts, (catchView candidate).cancel = false) : start.trigger ≠ .cancel := by
  intro cancel
  unfold eventSubProcessStartEvent at passed
  split at passed
  · rename_i matched
    obtain ⟨candidate, member, same⟩ := List.any_eq_true.mp matched
    have kept := admitted candidate member
    have caught : (catchView start).cancel = true := by unfold catchView; simp only [cancel]
    simp only [Bool.and_eq_true, beq_iff_eq, kept, caught] at same
    exact Bool.false_ne_true same.1.1
  · cases passed

/-! ## No filter under `edge` -/

/-- A Condition `conditionRefusal` admits under `edge` carries no filter (`event.condition.filter`). -/
theorem unfiltered_of_condition {options : ProfileOptions} {reading : Reading} {trigger : ConditionTrigger}
    (edge : options.conditionalRetrigger = .edge) (passed : conditionRefusal options reading trigger = none) :
    trigger.variableName.isNone = true ∧ trigger.variableEvents.isEmpty = true := by
  unfold conditionRefusal at passed
  simp only [edge, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have filters := passed.1
  split at filters
  · cases filters
  · rename_i plain
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at plain
    exact ⟨by rw [← Option.not_isSome, plain.1]; rfl, plain.2⟩

theorem unfiltered_iff {subscription : Subscription} : unfiltered subscription = true ↔
    ∀ trigger, subscription.trigger.condition? = some trigger → trigger.variableName.isNone = true ∧ trigger.variableEvents.isEmpty = true := by
  unfold unfiltered
  cases subscription.trigger.condition? <;> simp

/-- A boundary `boundaries` admits under `edge` carries no Condition filter. -/
theorem unfiltered_of_boundaries {options : ProfileOptions} {reading : Reading} {host : Host} {list : List Boundary}
    (edge : options.conditionalRetrigger = .edge) (passed : boundaries options reading host list = none) {entry : Boundary}
    (member : entry ∈ list) : unfiltered entry.subscription = true := by
  unfold Kernel.Admission.Subscriptions.boundaries at passed
  cases folded : list.foldlM (boundary options reading host) {} with
  | error code => simp [folded] at passed
  | ok result =>
    obtain ⟨earlier, later, step⟩ := boundary_of_foldlM folded entry member
    unfold Kernel.Admission.Subscriptions.boundary at step
    split at step
    · cases step
    · refine unfiltered_iff.mpr fun trigger condition => ?_
      simp only [Laws.IL.condition?_some condition] at step
      split at step
      · cases step
      · rename_i free
        exact unfiltered_of_condition edge free

/-- A catch Event `catchEvent` admits under `edge` carries no Condition filter. -/
theorem unfiltered_of_catchEvent {options : ProfileOptions} {reading : Reading} {subscription : Subscription}
    (edge : options.conditionalRetrigger = .edge) (passed : catchEvent options reading subscription = none) :
    unfiltered subscription = true := by
  unfold catchEvent at passed
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have free := passed.2.2
  unfold caught at free
  refine unfiltered_iff.mpr fun trigger condition => ?_
  simp only [Laws.IL.condition?_some condition, ite_true] at free
  exact unfiltered_of_condition edge free

/-- An Event Sub-Process's start Event `start` admits under `edge` carries no Condition filter. -/
theorem unfiltered_of_start {options : ProfileOptions} {reading : Reading} {subscription : Subscription}
    (edge : options.conditionalRetrigger = .edge) (passed : start options reading true subscription = none) :
    unfiltered subscription = true := by
  unfold start at passed
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have free := passed.2.2
  unfold triggered at free
  refine unfiltered_iff.mpr fun trigger condition => ?_
  simp only [Laws.IL.condition?_some condition, ite_true] at free
  exact unfiltered_of_condition edge free

/-- An Event Sub-Process whose kind's start `eventSubProcessStartEvent` admits against `starts`, none of which carries a
filter, carries none: the comparison reads the filters exactly, beside the `Repr`. -/
theorem unfiltered_of_eventSubProcessStartEvent {start : Subscription} {starts : List Subscription}
    (passed : eventSubProcessStartEvent start starts = none) (admitted : ∀ candidate ∈ starts, unfiltered candidate = true) :
    unfiltered start = true := by
  unfold eventSubProcessStartEvent at passed
  split at passed
  · rename_i matched
    obtain ⟨candidate, member, same⟩ := List.any_eq_true.mp matched
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact same.1.2 ▸ admitted candidate member
  · cases passed

end Kernel.Laws.Admission.Subscriptions
