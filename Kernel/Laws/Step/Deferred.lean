module

public import Kernel.Step.Deferred
public import Kernel.Laws.State
import all Kernel.Step.Deferred

/-! # Laws of deferred actions

A deferred action (`Token.deferred`) runs as `Step.runDeferred`, which refuses each, so none commits. Under
`BranchSchedule.orderInvariant` no state queues one (`NoDeferred`, which `Proofs.Step.reaches_noDeferred`
carries through the registered hooks), so a statement about that schedule never reads what one does. Nothing executable imports this
module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- A deferred action is refused, so it commits no state. -/
theorem runDeferred_refused {action : DeferredAction} {after : State} : runDeferred action ≠ .ok after := by
  cases action <;> simp [runDeferred]

/-- Under `BranchSchedule.orderInvariant` no deferred action is queued. -/
@[expose] def NoDeferred (program : Program) (s : State) : Prop :=
  program.options.branchSchedule = .orderInvariant → ∀ scope action, Token.deferred scope action ∉ Laws.State.allQueuedTokens s

/-- A state whose queued tokens, the deferred begins aside, are some of `s`'s keeps `NoDeferred`. -/
theorem NoDeferred.shrink {program : Program} {s t : State} (held : NoDeferred program s)
    (fewer : ∀ token ∈ Laws.State.allQueuedTokens t, (∀ request, token ≠ .begin request) → token ∈ Laws.State.allQueuedTokens s) :
    NoDeferred program t :=
  fun schedule scope action inside => held schedule scope action (fewer _ inside fun _ same => by cases same)

end Kernel.Laws.Step
