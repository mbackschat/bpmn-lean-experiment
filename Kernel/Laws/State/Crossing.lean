module

public import Kernel.State.Crossing
import all Kernel.State.Crossing

/-! # Laws of crossing a transaction boundary inside an input

What `Kernel.State.Crossing` reads: a program none of whose elements carries a mark no job stands for (`Unmarked`) gives
every key no mark (`boundaryMarks_unmarked`, `marks_unmarked`) and no occurrence a boundary behind it (`behind_unmarked`), so no input crosses a
boundary (`crossed_unmarked`). Admission establishes it under
`BranchSchedule.orderInvariant` (`Laws.AdmissionRegistry.unmarked_of_admit`, root decision OD-1 2026-12-09), so there
`Step.deferred` and `Ctx.recordedIssuer` read no run order. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

/-- **cross-cone premise (guard 15).** No element of `program` carries an `asyncBefore` or `asyncAfter` mark no job stands
for, in the terms `marks` reads: a looping element's envelope and loop carry none, and a non-looping element's
`asyncBefore` has its job (`Element.jobBefore`) and an incoming flow, its `asyncAfter` its jobs (`Element.jobAfter`) and
an outgoing flow. `Laws.AdmissionRegistry.unmarked_of_admit` discharges it for every admitted `orderInvariant` program. -/
@[expose] def Unmarked (program : Program) : Prop :=
  ∀ {id : ElementId} {element : Element} {envelope : Envelope}, program.element? id = some element →
    element.envelope? = some envelope →
    (envelope.multiInstance.isSome → envelope.asyncBefore = false ∧ envelope.asyncAfter = false) ∧
    (∀ loop, envelope.multiInstance = some loop → loop.asyncBefore = false ∧ loop.asyncAfter = false) ∧
    (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false ∧
    (envelope.asyncAfter && !(element.jobAfter && !element.outgoing.isEmpty)) = false

/-- In a program with no mark no job stands for, no occurrence's key carries one, nor is an instance its body's job
begins. -/
theorem boundaryMarks_unmarked {program : Program} (unmarked : Unmarked program) (key : OccurrenceKey) :
    boundaryMarks program key = .none := by
  unfold boundaryMarks
  split
  next => rfl
  next element found =>
    split
    next => rfl
    next envelope enveloped =>
      obtain ⟨body, instances, before, after⟩ := unmarked found enveloped
      split <;> simp_all [BoundaryMarks.none]

/-- In a program with no mark no job stands for, no occurrence's key carries one. -/
theorem marks_unmarked {program : Program} (unmarked : Unmarked program) (key : OccurrenceKey) :
    marks program key = (false, false) := by
  simp [marks, boundaryMarks_unmarked unmarked, BoundaryMarks.none]

/-- In a program with no mark no job stands for, no occurrence runs past a boundary that begins it. -/
theorem behind_unmarked {program : Program} (unmarked : Unmarked program) (key : OccurrenceKey) :
    behind program key = false := by
  simp [behind, boundaryMarks_unmarked unmarked, BoundaryMarks.none]

/-- A predicate false of every entry holds of none. -/
private theorem any_false {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] (t : Std.ExtTreeMap α β cmp) :
    t.any (fun _ _ => false) = false := by
  rcases t with ⟨⟨q⟩⟩
  induction q using Quotient.ind with
  | _ m =>
    show Std.DTreeMap.Internal.Impl.any m.inner _ = false
    unfold Std.DTreeMap.Internal.Impl.any
    simp only [Bool.false_eq_true, ite_false, ForIn.forIn]
    rw [Std.DTreeMap.Internal.Impl.forIn_eq_forIn_toListModel]
    induction m.inner.toListModel <;> simp_all

/-- In a program with no mark no job stands for, no input crosses a transaction boundary. -/
theorem crossed_unmarked {program : Program} (unmarked : Unmarked program) (state : State) :
    crossed program state = false := by
  have none : ∀ {γ : Type} (list : List γ), list.any (fun _ => false) = false := fun list => by
    induction list <;> simp_all
  simp only [crossed, marks_unmarked unmarked, Bool.and_false, Bool.or_false, none, any_false]

end Kernel.Laws.State
