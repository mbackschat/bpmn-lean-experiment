module

public import Kernel.Laws.State.Nested
public import Kernel.Laws.Compensation.Runs
public import Kernel.Laws.Flow.Sources
public import Kernel.Laws.Step.Contract
public import Kernel.Laws.IL.Types
import all Kernel.IL.Types
import all Kernel.Laws.State.Nested

/-! Trial 2: does the placement of a reservation still to be made pass through Compensation on the facts its contracts
already carry, and what does its one producer owe? -/

public section
namespace K5bResume
open Kernel Kernel.Laws.State

variable {program : Program}

/-- A reservation of `element` in `scope` still to be made: a queued `occur`, the resume of a queued compensation, or a
stored run's (`Laws.Step.OccurPending`, with its scope occurrence). -/
def PendingAt (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  (∃ leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s) ∨
    (∃ at_ activity trigger leave resumed,
      Signal.compensate at_ activity trigger leave (some (.occur element scope resumed)) ∈ allSignals s) ∨
    ∃ run ∈ s.slots.compensation.runs, ∃ leave, run.resume = some (.occur element scope leave)

/-- The clause in place of `ScopePlaced.occurs`. -/
def PendingPlaced (program : Program) (s : State) : Prop :=
  ∀ element scope, PendingAt s element scope → PlacedAt program s scope element

/-- It widens the clause that stands. -/
theorem PendingPlaced.occurs {s : State} (placed : PendingPlaced program s) :
    ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
      PlacedAt program s scope element :=
  fun element scope leave writes rule offers queued => placed element scope (.inl ⟨leave, writes, rule, offers, queued⟩)

/-- **Leg 1, a queued compensation becomes a run**: what `Laws.Compensation.ResumeQueued` says of the resume suffices. -/
theorem stored {inv : State → Prop} (implies : ∀ s, inv s → PendingPlaced program s) {state : State}
    {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave}
    (queued : Laws.Compensation.ResumeQueued inv state (.occur element scope leave)) : PlacedAt program state scope element := by
  obtain ⟨queue, holds, -, resumes, scopes, -⟩ := queued
  have pending : PendingAt queue element scope := by
    obtain ⟨signal, inside, same⟩ := List.mem_filterMap.mp resumes
    cases signal <;> simp at same
    subst same
    exact .inr (.inl ⟨_, _, _, _, _, inside⟩)
  exact (implies queue holds element scope pending).shrink fun entry inside => scopes ▸ inside

/-- **Leg 2, a run's end queues the reservation**: what `Laws.Flow.ResumedBy` says of it suffices. -/
theorem resumed {inv : State → Prop} (implies : ∀ s, inv s → PendingPlaced program s) {state : State}
    {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave}
    (by_ : Laws.Flow.ResumedBy inv state element scope leave) : PlacedAt program state scope element := by
  obtain ⟨held, holds, -, scopes, -, run, member, resume⟩ := by_
  exact (implies held holds element scope (.inr (.inr ⟨run, member, leave, resume⟩))).shrink scopes

/-- **The producer**: the boundary `boundary` of the element a scope occurrence `child` was entered for lies in `holder`,
the one around it, wherever the element itself lies there directly and not as `holder`'s own element or in a called
process. -/
theorem boundary_lies {holder : ScopeOccurrence} {id boundary : ElementId} {found : Element × Boundary}
    (unnamed : program.element? boundary = none) (hosted : program.boundary? boundary = some found)
    (host : ilParent program id = found.1.header.parent)
    (lies : LiesIn program holder id) (own : holder.element ≠ some id) (uncalled : holder.calledInstance = none)
    (rootless : holder.element = none → ilParent program id = none) :
    LiesIn program holder boundary := by
  have same : ilParent program boundary = ilParent program id := by
    rw [host]; simp only [ilParent, unnamed, hosted]; rfl
  cases lies with
  | root none_ parent _ => exact .root none_ (same.trans parent) fun _ named => by rw [unnamed] at named; cases named
  | top none_ _ => exact .root none_ (same.trans (rootless none_)) fun _ named => by rw [unnamed] at named; cases named
  | inside held parent => exact .inside held (same.trans parent)
  | self held => exact absurd held own
  | called isCalled => rw [uncalled] at isCalled; cases isCalled

end K5bResume

#print axioms K5bResume.stored
#print axioms K5bResume.resumed
#print axioms K5bResume.boundary_lies
