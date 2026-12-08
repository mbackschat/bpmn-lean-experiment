module

public import Kernel.AdmissionRegistry
public import Kernel.Laws.Admission.Profile
import all Kernel.AdmissionRegistry

/-! # Laws of the admission registry

What every admitted program satisfies because admission refused the alternative, for the proofs that take it as a
premise rather than a guard over the profile catalog: a program carries its options as free IL data, so a forged option
set is caught here, whatever profile, if any, produced it.
-/

public section

namespace Kernel.Laws.AdmissionRegistry

open Kernel Kernel.AdmissionRegistry Kernel.Laws.Admission.Profile

/-- A report with no refusal ran every check, and each found nothing: no check is skipped unless one refused. -/
theorem findings_nil_of_runChecks {program : Program} :
    ∀ {checks : List Check}, (runChecks program checks []).refusals = [] → ∀ check ∈ checks, check.findings program = []
  | [], _ => by simp
  | check :: rest, empty => by
    have none : check.prerequisites.any ([] : List Check).contains = false := by simp
    simp only [runChecks, none, Bool.false_eq_true, ite_false] at empty
    cases found : check.findings program with
    | nil =>
      simp only [found, List.isEmpty_nil, ite_true, List.nil_append] at empty
      intro other member
      rcases List.mem_cons.mp member with same | later
      · exact same ▸ found
      · exact findings_nil_of_runChecks empty other later
    | cons first more => simp [found] at empty

/-- An admitted program passed every check (`admitAll`). -/
theorem findings_nil_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ∀ check ∈ Check.sequence, check.findings program = [] := by
  apply findings_nil_of_runChecks
  simp only [AdmissionRegistry.admit, admitLocated, Option.map_eq_none_iff, List.head?_eq_none_iff] at admitted
  exact admitted

/-- **The order premise (DC28).** An admitted program whose options select `BranchSchedule.orderInvariant` selects the
order-free value of every option whose meaning depends on run order. -/
theorem orderFree_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) : OrderFree program.options := by
  let reach : Admission.Profile.Reach :=
    { abnormalScope := abnormalScope program, loops := loops program, errorExit := errorExit program
      loopedHandler := loopedHandler program }
  refine orderFree_of_options (reach := reach) ?_ invariant
  have passed := findings_nil_of_admit admitted .options (by simp [Check.sequence])
  cases found : Admission.Profile.options reach program.options with
  | none => trivial
  | some code => simp [Check.findings, unlocated, reach, found] at passed

end Kernel.Laws.AdmissionRegistry
