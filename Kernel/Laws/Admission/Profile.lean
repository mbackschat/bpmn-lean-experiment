module

public import Kernel.Admission.Profile
import all Kernel.Admission.Profile

/-! # Laws of profile admission

The premise the order-invariance argument takes from admission (DC28): under `BranchSchedule.orderInvariant` an admitted
option set is the standards reading, every option `Kernel.Admission.Profile.orderClasses` lists at its default but
`abnormalScopeEnd` and `interruptedScopeEnd`, so the argument reads no other option value, whatever option set a program
carries.
-/

public section

namespace Kernel.Laws.Admission.Profile

open Kernel Kernel.Admission.Profile

/-- `selected` with every enumerated option but `abnormalScopeEnd` and `interruptedScopeEnd` at its standards reading: what
is left is data no option value names. -/
def standards (selected : ProfileOptions) : ProfileOptions :=
  { relations := selected.relations, scopeChainSubmissionBytes := selected.scopeChainSubmissionBytes, bounds := selected.bounds
    incidentProcessCancellation := selected.incidentProcessCancellation
    abnormalScopeEnd := selected.abnormalScopeEnd, interruptedScopeEnd := selected.interruptedScopeEnd, timerZone := selected.timerZone
    defaultRetryCycle := selected.defaultRetryCycle, defaultJobRetries := selected.defaultJobRetries
    inertExtensions := selected.inertExtensions }

/-- The standards loop binding and technical failure, for the proofs that read one option of an admitted `orderInvariant` program. -/
theorem standards_loopBinding (selected : ProfileOptions) : (standards selected).multiInstanceBinding = .dataAssociations := by rfl

theorem standards_technicalFailure (selected : ProfileOptions) : (standards selected).technicalFailure = .hostFailure := by rfl

theorem standards_scriptTask (selected : ProfileOptions) : (standards selected).scriptTask = .refused := by rfl

theorem standards_evaluator (selected : ProfileOptions) : (standards selected).evaluator = .simpleBoolean := by rfl

/-- A value that is not the one other its type has is `kept`. -/
theorem eq_of_ne_other {α : Type} {value other kept : α} (ne : ¬value = other) (only : ∀ value : α, value = other ∨ value = kept) :
    value = kept :=
  (only value).resolve_left ne

/-- An option set no value of which needs another schedule than `orderInvariant` is the standards reading. -/
theorem standards_of_orderDependent {selected : ProfileOptions} (admitted : orderDependent selected = none)
    (invariant : selected.branchSchedule = .orderInvariant) : selected = standards selected := by
  simp only [orderDependent, runsUnder, List.findSome?_eq_none_iff, orderClasses, unclaimed, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, invariant, true_and] at admitted
  rcases selected with ⟨⟩
  simp only [standards, ProfileOptions.mk.injEq, true_and, and_true]
  simp only [reduceCtorEq, ite_eq_right_iff, imp_false, Bool.not_false, Bool.and_true, beq_iff_eq] at admitted invariant
  repeat obtain ⟨_, admitted⟩ := admitted
  repeat' apply And.intro
  all_goals first
    | rfl
    | assumption
    | (apply eq_of_ne_other; assumption; intro value; cases value <;> simp; done)
    | (cases ‹CompensationHandlerFailure› <;> simp_all; done)

/-- **The profile premise (DC28).** Profile admission refuses every other option value under `orderInvariant`, so an
option set it admits with that schedule is the standards reading. -/
theorem standards_of_options {reach : Reach} {selected : ProfileOptions} (admitted : options reach selected = none)
    (invariant : selected.branchSchedule = .orderInvariant) : selected = standards selected := by
  refine standards_of_orderDependent ?_ invariant
  cases found : orderDependent selected with
  | none => trivial
  | some code => simp [options, found] at admitted

end Kernel.Laws.Admission.Profile
