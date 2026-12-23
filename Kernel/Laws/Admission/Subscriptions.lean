module

public import Kernel.Admission.Subscriptions
public import Kernel.Admission.Subscriptions.Starts
public import Kernel.Laws.Flow.Walk
public import Kernel.Laws.IL.Types
import Kernel.Laws.Except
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
theorem uncancelled_of_start {options : ProfileOptions} {reading : Reading} {nested : Bool}
    {subscription : Subscription} (passed : start options reading nested subscription = none) : subscription.trigger ≠ .cancel := by
  intro cancel
  unfold start triggered at passed
  simp [cancel] at passed

/-- **An Event Sub-Process's own copy of its start is admitted where its start Events are**: the comparison reads what
admission answers exactly, beside the `Repr`. -/
theorem start_of_eventSubProcessStartEvent {refusal : ElementId → Subscription → Option String} {start : Subscription}
    {starts : List (ElementId × Subscription)} (passed : eventSubProcessStartEvent refusal start starts = none)
    (admitted : ∀ entry ∈ starts, refusal entry.1 entry.2 = none) : ∃ id, refusal id start = none := by
  unfold eventSubProcessStartEvent at passed
  split at passed
  · rename_i matched
    obtain ⟨⟨id, candidate⟩, member, same⟩ := List.any_eq_true.mp matched
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact ⟨id, same.1.symm.trans (admitted _ member)⟩
  · cases passed

/-! ## What admission says of a subscription, wherever it stands -/

/-- What an admitted subscription's trigger is under the standards readings: its Condition carries no filter under `edge`
(`event.condition.filter`) and is a Simple Boolean unless the profile reads JUEL (`event.condition.foreign`), and what it
catches sets no variable (`event.error.codeVariable`, `event.error.messageVariable`, `event.escalation.codeVariable`). -/
structure Read (options : ProfileOptions) (subscription : Subscription) : Prop where
  unfiltered : options.conditionalRetrigger = .edge → ∀ trigger, subscription.trigger.condition? = some trigger →
    trigger.variableName.isNone = true ∧ trigger.variableEvents.isEmpty = true
  boolean : options.evaluator = .simpleBoolean → ∀ trigger, subscription.trigger.condition? = some trigger →
    ∃ body, trigger.condition = .simpleBoolean body
  uncoded : options.errorCatchVariables = .refused → ∀ trigger, subscription.trigger = .error trigger →
    trigger.codeVariable = none ∧ trigger.messageVariable = none
  unescalated : options.errorCatchVariables = .refused → ∀ trigger, subscription.trigger = .escalation trigger →
    trigger.codeVariable = none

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

theorem boolean_of_condition {options : ProfileOptions} {reading : Reading} {trigger : ConditionTrigger}
    (simple : options.evaluator = .simpleBoolean) (passed : conditionRefusal options reading trigger = none) :
    ∃ body, trigger.condition = .simpleBoolean body := by
  unfold conditionRefusal at passed
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have predicate := passed.2
  split at predicate
  · exact ⟨_, ‹_›⟩
  · unfold eventsExpression at predicate
    rw [simple] at predicate
    split at predicate <;> simp at predicate

/-- A trigger whose Condition, Error and Escalation checks passed reads so. -/
theorem read_of_checks {options : ProfileOptions} {subscription : Subscription}
    (condition : ∀ trigger, subscription.trigger = .condition trigger → ∃ reading, conditionRefusal options reading trigger = none)
    (error : ∀ trigger, subscription.trigger = .error trigger → errorTrigger options.errorCatchVariables trigger = none)
    (escalation : ∀ trigger, subscription.trigger = .escalation trigger → escalationTrigger options.errorCatchVariables trigger = none) :
    Read options subscription where
  unfiltered edge trigger held := (condition trigger (Laws.IL.condition?_some held)).elim fun _ => unfiltered_of_condition edge
  boolean simple trigger held := (condition trigger (Laws.IL.condition?_some held)).elim fun _ => boolean_of_condition simple
  uncoded refused trigger held := by
    have passed := error trigger held
    simp only [errorTrigger, refused] at passed
    repeat' split at passed
    all_goals simp_all
  unescalated refused trigger held := by
    have passed := escalation trigger held
    simp only [escalationTrigger, refused] at passed
    split at passed <;> simp_all

/-- A boundary `boundaries` admits. -/
theorem read_of_boundaries {options : ProfileOptions} {reading : Reading} {host : Host} {list : List Boundary}
    (passed : boundaries options reading host list = none) {entry : Boundary} (member : entry ∈ list) : Read options entry.subscription := by
  unfold Kernel.Admission.Subscriptions.boundaries at passed
  cases folded : list.foldlM (boundary options reading host) {} with
  | error code => simp [folded] at passed
  | ok result =>
    obtain ⟨earlier, later, step⟩ := boundary_of_foldlM folded entry member
    unfold Kernel.Admission.Subscriptions.boundary at step
    split at step
    · cases step
    · refine read_of_checks (fun trigger held => ⟨reading, ?_⟩) (fun trigger held => ?_) fun trigger held => ?_ <;>
        simp only [held] at step
      · split at step
        · cases step
        · assumption
      · obtain ⟨_, checked, _⟩ := Laws.ok_bind step
        split at checked
        · cases checked
        · rename_i free
          simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
          exact free.2
      · obtain ⟨_, checked, _⟩ := Laws.ok_bind step
        split at checked
        · cases checked
        · rename_i free
          simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
          exact free.2

/-- A catch Event `catchEvent` admits. -/
theorem read_of_catchEvent {options : ProfileOptions} {reading : Reading} {subscription : Subscription}
    (passed : catchEvent options reading subscription = none) : Read options subscription := by
  unfold catchEvent at passed
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have free := passed.2.2
  unfold caught at free
  exact read_of_checks (fun trigger held => ⟨reading, by simpa only [held] using free⟩) (fun trigger held => by simp [held] at free)
    fun trigger held => by simp [held] at free

/-- An Event Sub-Process's start Event `start` admits. -/
theorem read_of_start {options : ProfileOptions} {reading : Reading} {subscription : Subscription}
    (passed : start options reading true subscription = none) : Read options subscription := by
  unfold start at passed
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have free := passed.2.2
  unfold triggered at free
  exact read_of_checks (fun trigger held => ⟨reading, by simpa [held] using free⟩) (fun trigger held => by simpa [held] using free)
    fun trigger held => by simpa [held] using free

end Kernel.Laws.Admission.Subscriptions
