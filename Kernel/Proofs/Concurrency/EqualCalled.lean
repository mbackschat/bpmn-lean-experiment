module

public import Kernel.Proofs.Concurrency.EqualEffect
public import Kernel.Proofs.Step

/-! # Spike: no called instance stands twice

`CalledOnce` is the lane of called instances' `IdentitiesApart`, read over the scope map. Its two lanes hold whichever enabled
unit runs, so it holds at every state the closure relation reaches. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State

theorem calledOnce_of {s : State} (keyed : ScopesKeyed s.scopeMap) (apart : Former.IdentitiesApart s) : CalledOnce s := fun x y one two name first second called called' => by
  have stands : ∀ {k : ScopeOccurrenceId} {entry : ScopeOccurrence}, s.scopeMap[k]? = some entry → entry ∈ s.scopes ∧ entry.id = k := fun found => by
    rw [scopes_eq]; exact ⟨mem_scopeList.mpr ⟨_, found⟩, keyed _ _ found⟩
  rw [← (stands first).2, ← (stands second).2]
  exact apart one (stands first).1 two (stands second).1 (by rw [called]; rfl) (called.trans called'.symm)

/-- The lanes of the called instances and of the placement hold at every state the closure relation reaches. -/
theorem reaches_called {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (between : Laws.Step.Between state)
    (references : Laws.IL.ReferencesPlaced ctx.program) (apart : Former.PublicIdsApart ctx.program)
    (formed : Laws.State.WellFormed ctx.program state) (calls : Former.CallsFormed ctx.program state)
    (placed : Former.PlacedLane ctx.program state) : CalledOnce after := by
  have called := (Concurrency.reaches_carries Proofs.Step.formed_contract (Former.formed_phases Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps Proofs.Step.formed_contract (Former.formed_phases Proofs.Step.phases).toBodyPhases
      (Former.callsFormed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach ⟨formed, calls⟩ between).1
  have phases := Proofs.Frame.phases_alongside Proofs.Step.phases Former.placedStepAlongside Former.placing_reissue
  have seated := (Concurrency.reaches_carries Proofs.Step.placed_contract phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps Proofs.Step.placed_contract phases.toBodyPhases (Former.placed_pipelinePhases Proofs.Step.pipelinePhases)
      Proofs.State.stateFacts) Proofs.Step.registered_framing (fun _ _ held => held.1) reach ⟨formed, fun _ => placed⟩ between).1.2 references
  exact calledOnce_of called.1.distinct.scopesKeyed (Former.identitiesApart_of called.1 called.2 (Former.ownersPlaced_of called.1 called.2 seated.placed apart))

/-- **One step that creates a called instance** keeps the lane, whatever stood before. -/
theorem enterCalled_calledOnce {program : Program} {s : State} (formed : WellFormed program s) (calls : Former.CallsFormed program s)
    {call : Occurrence} (member : call ∈ s.occurrences) (role : call.role = .element)
    (activity : ((program.element? call.element).bind (·.activity?)).isSome)
    (unowned : ∀ root ∈ s.scopes, root.calledInstance.isSome → root.occurrence ≠ some call.id)
    (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String)
    (after : WellFormed program (s.enterCalled program call variables definition businessKey).1)
    (placed : Former.Placed program (s.enterCalled program call variables definition businessKey).1)
    (apart : Former.PublicIdsApart program) : CalledOnce (s.enterCalled program call variables definition businessKey).1 :=
  have called := calls.enterCalled formed member role activity unowned variables definition businessKey
  calledOnce_of after.distinct.scopesKeyed (Former.identitiesApart_of after called (Former.ownersPlaced_of after called placed apart))

end Kernel.Proofs.Concurrency.Equal
