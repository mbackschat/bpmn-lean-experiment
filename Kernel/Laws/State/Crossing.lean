module

public import Kernel.State.Crossing
import Kernel.Laws.IL.Reads
import Kernel.Laws.State.CallDepth
import all Kernel.State.Crossing

/-! # Laws of crossing a transaction boundary inside an input

What `Kernel.State.Crossing` reads. Under every profile admission leaves an effect host's `asyncBefore` the only mark no
job stands for (`EffectHostMarked`, `Laws.AdmissionRegistry.effectHostMarked_of_admit`): no key carries an `asyncAfter`
mark, and a key carries an `asyncBefore` mark only as an occurrence of an effect host (`boundaryMarks_effectHostMarked`),
whose effect's wait stands for CIB's job. Under `BranchSchedule.orderInvariant` admission refuses that one too
(`Unmarked`, `Laws.AdmissionRegistry.unmarked_of_admit`, root decision OD-1 2026-12-09): every key carries no mark
(`boundaryMarks_unmarked`, `marks_unmarked`) and no occurrence a boundary behind it (`behind_unmarked`), so no input
crosses a boundary (`crossed_unmarked`) and `Step.deferred` and `Ctx.recordedIssuer` read no run order there. Nothing
executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

/-- No intermediate or End Event of `program` carries a mark no job stands for, in the terms `marks` reads: its
`asyncBefore` has its job and an incoming flow, its `asyncAfter` its jobs (`Element.jobBefore`, `Element.jobAfter`).
`Laws.AdmissionRegistry.unmarked_of_admit` and `Laws.AdmissionRegistry.effectHostMarked_of_admit` discharge it for every
admitted program, whatever its schedule. -/
@[expose] def EventsMarkedByJobs (program : Program) : Prop :=
  ∀ {id : ElementId} {element : Element} {header : Header} {payload : EventPayload}, program.element? id = some element →
    element.event? = some (header, payload) →
    (payload.envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false ∧
    (payload.envelope.asyncAfter && !element.jobAfter) = false

/-- **cross-cone premise (guard 15).** No element of `program` carries an `asyncBefore` or `asyncAfter` mark no job stands
for, in the terms `marks` reads: its loop's `asyncBefore` stands each instance's own job (`Element.instanceStanding`),
its loop's `asyncAfter` each instance's job (R-04, which `marks` never reads as a mark), and an element's `asyncBefore` has its job (`Element.jobBefore`, its body's for a
looping element) and an incoming flow, or is a Compensation Event Sub-Process's, which stands in its handler context
(`Element.standsHandler`, R-07), its `asyncAfter` its jobs (`Element.jobAfter`, its body's for a looping element).
`Laws.AdmissionRegistry.unmarked_of_admit` discharges it for every admitted `orderInvariant` program. -/
@[expose] def Unmarked (program : Program) : Prop :=
  (∀ {id : ElementId} {element : Element} {envelope : Envelope}, program.element? id = some element →
    element.envelope? = some envelope →
    (∀ loop, envelope.multiInstance = some loop → (loop.asyncBefore && !element.instanceStanding) = false) ∧
    (envelope.multiInstance.isSome → (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false) ∧
    (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty) && !element.standsHandler &&
      !element.standsParent) = false ∧
    (envelope.asyncAfter && !element.jobAfter) = false) ∧
  EventsMarkedByJobs program

/-- **The crossed-mark premise of every profile.** Every element of `program` other than a compensation handler, whose
marks `boundaryMarks` reads as none, carries no mark no job stands for but an effect host's `asyncBefore`
(`Element.effectHost`), its own or its loop's: a looping element's `asyncBefore` has
its body's job and an incoming flow, an `asyncAfter` has its jobs (`Element.jobAfter`, its body's for a looping
element), and an `asyncBefore` with neither, a Compensation Event Sub-Process's aside (`Element.standsHandler`, R-07), or
a loop's that stands no instance's own job (`Element.instanceStanding`), is an effect host's.
`Laws.AdmissionRegistry.effectHostMarked_of_admit` discharges it for every admitted program. -/
@[expose] def EffectHostMarked (program : Program) : Prop :=
  (∀ {id : ElementId} {element : Element} {envelope : Envelope}, program.element? id = some element →
    element.envelope? = some envelope → element.isCompensationActivity = false →
    (envelope.multiInstance.isSome → (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false) ∧
    (∀ loop, envelope.multiInstance = some loop →
      (loop.asyncBefore && !element.instanceStanding) = true → element.effectHost = true) ∧
    ((envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty) && !element.standsHandler &&
      !element.standsParent) = true →
      element.effectHost = true) ∧
    (envelope.asyncAfter && !element.jobAfter) = false) ∧
  EventsMarkedByJobs program

/-- **No crossed mark but an effect host's.** In a program whose only mark no job stands for is an effect host's
`asyncBefore`, no key carries an `asyncAfter` mark, and a key carrying an `asyncBefore` mark is an element occurrence of
an effect host, so the input that crosses it runs the effect's wait past it and nothing else. -/
theorem boundaryMarks_effectHostMarked {program : Program} (marked : EffectHostMarked program) (key : OccurrenceKey) :
    (boundaryMarks program key).after = false ∧
      ((boundaryMarks program key).before = true →
        key.role.isElement = true ∧ ∃ element, program.element? key.element = some element ∧ element.effectHost = true) := by
  unfold boundaryMarks
  split
  next => simp [BoundaryMarks.none]
  next element found =>
    unfold roleMarks
    split
    next isElement =>
      have role := isElement
      split
      next =>
        split
        next _ payload evented =>
          obtain ⟨before, after⟩ := marked.2 found evented
          simp_all
        next => simp [BoundaryMarks.none]
      next envelope enveloped =>
        split
        next => simp [BoundaryMarks.none]
        next handler =>
          obtain ⟨body, instances, before, after⟩ := marked.1 found enveloped (by simpa using handler)
          split <;> simp_all
    next =>
      split
      next =>
        split
        next => simp [BoundaryMarks.none]
        next envelope enveloped =>
          split
          next => simp [BoundaryMarks.none]
          next handler =>
            obtain ⟨body, instances, before, after⟩ := marked.1 found enveloped (by simpa using handler)
            split <;> simp_all [BoundaryMarks.none]
      next => simp [BoundaryMarks.none]

/-- In a program with no mark no job stands for, no occurrence's key carries one. -/
theorem boundaryMarks_unmarked {program : Program} (unmarked : Unmarked program) (key : OccurrenceKey) :
    boundaryMarks program key = .none := by
  unfold boundaryMarks
  split
  next => rfl
  next element found =>
    unfold roleMarks
    split
    next =>
      split
      next =>
        split
        next _ payload evented =>
          obtain ⟨before, after⟩ := unmarked.2 found evented
          simp_all [BoundaryMarks.none]
        next => rfl
      next envelope enveloped =>
        obtain ⟨instances, body, before, after⟩ := unmarked.1 found enveloped
        split
        next => rfl
        next => split <;> simp_all [BoundaryMarks.none]
    next =>
      split
      next =>
        split
        next => rfl
        next envelope enveloped =>
          obtain ⟨instances, body, before, after⟩ := unmarked.1 found enveloped
          split
          next => rfl
          next => split <;> simp_all [BoundaryMarks.none]
      next => rfl

/-- In a program with no mark no job stands for, no occurrence's key carries one. -/
theorem marks_unmarked {program : Program} (unmarked : Unmarked program) (key : OccurrenceKey) :
    marks program key = (false, false) := by
  simp [marks, boundaryMarks_unmarked unmarked, BoundaryMarks.none]

/-- In a program with no mark no job stands for, no occurrence runs past a boundary that begins it. -/
theorem behind_unmarked {program : Program} (unmarked : Unmarked program) (key : OccurrenceKey) :
    behind program key = false := by
  simp [behind, boundaryMarks_unmarked unmarked, BoundaryMarks.none]

/-- The crossing numbers CIB's job of an occurrence's crossed `asyncBefore`, unless it is an instance's, and changes
nothing else. -/
theorem crossJob_eq (program : Program) (state : State) (occurrence : Occurrence) :
    state.crossJob program occurrence =
      if behind program (state.keyOf occurrence) &&
          !((program.element? occurrence.element).bind (·.envelope?)).any (·.multiInstance.isSome) then
        (state.activate (state.instanceOf occurrence.scope) occurrence.element .job).1
      else state := by
  simp only [State.crossJob]

/-- In a program with no mark no job stands for, a crossing numbers nothing. -/
theorem crossJob_unmarked {program : Program} (unmarked : Unmarked program) (state : State) (occurrence : Occurrence) :
    state.crossJob program occurrence = state := by
  simp [State.crossJob, behind_unmarked unmarked]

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

/-- A key carrying a mark is one of a program an occurrence of which could carry one. -/
theorem crossable_of_marked {program : Program} {key : OccurrenceKey}
    (carries : (marks program key).1 = true ∨ (marks program key).2 = true) : crossable program = true := by
  unfold marks boundaryMarks at carries
  split at carries
  next => simp [BoundaryMarks.none] at carries
  next element found =>
    refine List.any_eq_true.mpr ⟨element, Laws.IL.element?_mem found, ?_⟩
    generalize key.role = role at carries
    cases role with
    | element => exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr carries))
    | multiInstanceBody => exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr carries))
    | job => simp [roleMarks, BoundaryMarks.none] at carries
    | errorExit => simp [roleMarks, BoundaryMarks.none] at carries

/-- **`crossed` answers what its scan of the closure would**: a program no occurrence of which could carry a mark has none
to find. -/
theorem crossed_scans (program : Program) (state : State) :
    let crosses (started : List StartedFact) (ended : List (OccurrenceKey × Terminal)) :=
      started.any (fun fact => (marks program fact.occurrence).1) ||
        ended.any fun (key, terminal) => terminal == .completed && (marks program key).2
    crossed program state = (state.transitions.any (fun _ transition => crosses transition.started transition.ended) ||
      crosses state.draft.started state.draft.ended) := by
  intro crosses
  unfold crossed
  cases able : crossable program with
  | true => rfl
  | false =>
    have unmarked : ∀ key, marks program key = (false, false) := fun key => Prod.ext
      (Bool.eq_false_iff.mpr fun one => by rw [crossable_of_marked (.inl one)] at able; cases able)
      (Bool.eq_false_iff.mpr fun two => by rw [crossable_of_marked (.inr two)] at able; cases able)
    have none : ∀ {γ : Type} (list : List γ), list.any (fun _ => false) = false := fun list => by
      induction list <;> simp_all
    simp only [crosses, unmarked, Bool.and_false, Bool.or_false, none, any_false]

/-- In a program with no mark no job stands for, no input crosses a transaction boundary. -/
theorem crossed_unmarked {program : Program} (unmarked : Unmarked program) (state : State) :
    crossed program state = false := by
  have none : ∀ {γ : Type} (list : List γ), list.any (fun _ => false) = false := fun list => by
    induction list <;> simp_all
  simp only [crossed, marks_unmarked unmarked, Bool.and_false, Bool.or_false, none, any_false]

end Kernel.Laws.State
