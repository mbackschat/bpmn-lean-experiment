module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.MultiInstance.Entering
public import Kernel.Proofs.Step

/-! Scratch (K5b Q4 calibration, the root's follow-up, item 2): the `BeginAnchored` gap's second measured point, on a
non-Scopes record. Multi-Instance's `begin` and `defer` (`Laws.MultiInstance.MultiInstanceOps`) for
`Laws.Step.NestedInv`, from the `WellFormed` fill (`Proofs.Step.multiInstanceOps`) and `signal_nests`/`deferBegins_nests`,
each with the IL-level placement premise (`BeginPlaced`) beside the record's coarse `BeginAnchored`; and what their one
applier, `Laws.MultiInstance.queueInstances_keeps`, can supply from its own feature's facts (`Laws.MultiInstance.Entering`):
an instance's begin lies in its instance scope occurrence as that occurrence's own element (`LiesIn.self`). Ported to
reason C (2026-12-22): `self` now needs `selfReason`, an instance continuation of a looping element; `Entering` gives
the continuation, not that the element loops, which stays a premise (`looped`). -/

@[expose] public section

namespace K5bQ4.MultiInstanceNested

open Kernel Kernel.Laws.State
open Kernel.Laws.Step (NestedInv)

variable {program : Program}

/-- **Multi-Instance's `begin`** for `NestedInv`, with `BeginPlaced` beside `BeginAnchored`. -/
theorem begin {state : State} {request : BeginRequest} (holds : NestedInv program state) (bare : names request = [])
    (stands : request.scope ∈ scopeIds state)
    (body : ∃ body, request.continuation = .multiInstance body ∧ Settled state body)
    (unheld : program.stagesInstances request.element = false)
    (anchored : Laws.Flow.BeginAnchored (NestedInv program) program state request)
    (placed : BeginPlaced program state request) :
    NestedInv program (state.signal (.begin request)) ∧ ∀ id, Settled state id → Settled (state.signal (.begin request)) id :=
  have kept := (Proofs.Step.multiInstanceOps (program := program)).begin state request holds.1 bare stands body unheld
    (anchored.mono fun _ => And.left)
  ⟨⟨kept.1, signal_nests holds.2 (fun _ same => by cases same; exact placed) fun _ _ _ _ _ _ same => by cases same⟩, kept.2⟩

/-- **Multi-Instance's `defer`** for `NestedInv`, likewise. -/
theorem defer {state : State} {requests : List BeginRequest} (holds : NestedInv program state)
    (each : ∀ request ∈ requests, names request = [] ∧ request.scope ∈ scopeIds state ∧
      (∃ body, request.continuation = .multiInstance body ∧ Settled state body) ∧
      program.stagesInstances request.element = false)
    (anchored : ∀ request ∈ requests, Laws.Flow.BeginAnchored (NestedInv program) program state request)
    (placed : ∀ request ∈ requests, BeginPlaced program state request) :
    NestedInv program (state.deferBegins requests) ∧ ∀ id, Settled state id → Settled (state.deferBegins requests) id :=
  have kept := (Proofs.Step.multiInstanceOps (program := program)).defer state requests holds.1 each
    fun request member => (anchored request member).mono fun _ => And.left
  ⟨⟨kept.1, deferBegins_nests holds.2 placed⟩, kept.2⟩

/-- **What `queueInstances_keeps` can supply** (`Entering`'s request clause, Multi-Instance's own): a bare begin whose scope
occurrence was entered for its element lies there as that occurrence's own element, given an instance continuation of
an element that loops (reason C). -/
theorem instance_placed {state : State} {request : BeginRequest} (formed : WellFormed program state)
    (bare : names request = []) (bodied : request.continuation.body?.isSome = true)
    (looped : loops program request.element = true)
    (entered : ∃ entry ∈ state.scopes, entry.id = request.scope ∧ entry.element = some request.element) :
    BeginPlaced program state request := by
  obtain ⟨entry, member, named, element⟩ := entered
  have unreserved : request.reserved = none := by
    cases reserved : request.reserved with
    | none => rfl
    | some id => simp [names, reserved] at bare
  refine ⟨fun holder held at_ => ?_, fun _ _ same => by rw [unreserved] at same; cases same⟩
  have same : holder = entry := nodup_map_eq formed.distinct.scopes held member (at_.trans named.symm)
  subst same
  exact .lies (.self element (by simp [selfReason, bodied, looped]))

/-- The supply at `queueInstances_keeps`' requests, read off `Entering` as it stands there. -/
theorem entering_placed {inv : State → Prop} {settled : State → OccurrenceId → Prop} {run : MultiInstanceRun}
    {state : State} {instances : List Iteration} {requests : List BeginRequest} (formed : WellFormed program state)
    (entering : Laws.MultiInstance.Entering inv settled run state instances requests)
    (looped : ∀ request ∈ requests, loops program request.element = true) :
    ∀ request ∈ requests, BeginPlaced program state request := fun request member =>
  have ⟨bare, _, _, continued, entry, inside, named, element, _⟩ := entering.2.2.2.2.1 request member
  instance_placed formed bare (by rw [continued, Continuation.body?_multiInstance]; rfl) (looped request member) ⟨entry, inside, named, element⟩

end K5bQ4.MultiInstanceNested
