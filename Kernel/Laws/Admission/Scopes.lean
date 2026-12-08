module

public import Kernel.Admission.Scopes
public import Kernel.Laws.Flow.Walk
import all Kernel.Admission.Scopes

/-! # Laws of Scope admission: every admitted parent chain ends

`Kernel.Admission.Scopes.membership` refuses a program one of whose parent chains does not reach the process level within
fewer elements than the program holds (`rooted`), a parent cycle among them. `rooted` decides the law's `ChainEnds`
(`rooted_iff`), so an admitted program's chains all end (`membership_chainEnds`), which bounds the admission readers that
climb or descend a parent chain on a fuel bound of the element count (`Kernel.Laws.Admission.Flow.ancestors_settled`,
`declaredIn_admitted`).
-/

public section

namespace Kernel.Laws.Admission.Scopes

open Kernel Kernel.Admission.Scopes

/-- `rooted` decides whether a parent chain ends within its fuel. -/
theorem rooted_iff {program : Program} :
    ∀ {fuel : Nat} {parent : Option ElementId}, rooted program fuel parent = true ↔ Laws.Flow.ChainEnds program fuel parent := by
  intro fuel
  induction fuel with
  | zero =>
    intro parent
    cases parent with
    | none => simp only [rooted, true_iff]; exact .top
    | some id => simp only [rooted, Bool.false_eq_true, false_iff]; intro ends; cases ends
  | succ smaller ih =>
    intro parent
    cases parent with
    | none => simp only [rooted, true_iff]; exact .top
    | some id =>
      simp only [rooted, Option.any_eq_true]
      constructor
      · rintro ⟨element, found, ended⟩
        exact .up found (ih.mp ended)
      · intro ends
        cases ends with
        | up found ended => exact ⟨_, found, ih.mpr ended⟩

/-- On an admitted program every element's parent chain reaches the process level within fewer elements than the
program holds. -/
theorem membership_chainEnds {program : Program} (admitted : membership program = none) :
    ∀ element ∈ program.elements, Laws.Flow.ChainEnds program (program.elements.length - 1) element.header.parent := by
  unfold membership at admitted
  dsimp only at admitted
  split at admitted
  · rename_i holds
    simp only [Bool.and_eq_true, List.all_eq_true] at holds
    exact fun element seated => rooted_iff.mp (holds.2 element seated)
  · cases admitted

end Kernel.Laws.Admission.Scopes
