module

public import Both
public import Kernel.Proofs.Compensation.Roots

/-! Scratch (K5b, checkpoint, second part): the frame every feature's hooks keep says nothing of queued readiness work, so what `ReadinessHooks` asks of
the registered hooks cannot be carried beside `WellFormed` until `Clause` names that work. -/

@[expose] public section

namespace K5bNoClause

open Kernel Kernel.Proofs.Frame Kernel.Proofs.Compensation
open Kernel.Laws.State (allSignals)

/-- Queuing readiness work is, for the frame, no change at all. -/
theorem unmoved_ready (s : State) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) :
    Unmoved s (s.signal (.compensationReady scope trigger ordinal)) := by
  rw [Laws.State.signal_eq]
  refine .same (begins := ?_) (triggers := ?_) (resumes := ?_) (pending := ?_) (placings := ?_)
  · rw [Laws.Step.beginsOf_append]; simp [Laws.Step.beginsOf]
  · rw [Laws.State.allSignals_append, Laws.Step.triggersOf_append]; simp [Laws.Step.triggersOf]
  · rw [Laws.State.allSignals_append, Laws.Step.resumesOf_append]; simp [Laws.Step.resumesOf]
  · intro element waits
    simpa [Laws.Step.OccurPending, Laws.State.allSignals_append] using waits
  · intro signal inside places
    rw [Laws.State.allSignals_append] at inside
    rcases List.mem_append.mp inside with old | new
    · exact old
    · rw [List.mem_singleton.mp new] at places; cases places

/-- **No property that keeps the queued readiness work apart is carried by the frame**: the frame lets the same work be queued twice. -/
theorem none_carries {program : Program} {rel : State → Prop} (apart : ∀ s, rel s → (readied s).Nodup) (frame : FrameAlongside program rel)
    (scope : ScopeOccurrenceId) (trigger : OccurrenceName) : ∀ s, ¬ rel s := fun s held => by
  have twice := apart _ (frame.frame _ _ (unmoved_ready _ scope trigger 0) (frame.frame _ _ (unmoved_ready s scope trigger 0) held))
  simp [readied, Laws.State.signal_eq, Laws.State.allSignals_append, List.filterMap_append, List.nodup_append] at twice

end K5bNoClause
