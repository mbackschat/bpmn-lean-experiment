module
public import Kernel.Laws.Scopes
public import Kernel.Laws.State.Enter
import Kernel.Laws.Hooks
import all Kernel.Feature.Scopes
public section
namespace K5bFresh
open Kernel Kernel.Laws.State

/-- A Scope's entry leaves the scope occurrence it entered without an open item: its key was never issued, and every
item lies in a scope occurrence that stands. -/
theorem enter_empty {ctx : Ctx} {header : Header} {payload : ScopePayload} {occurrence : Occurrence}
    {unavailable : Except Failure (State × Option ScopeOccurrenceId)} {state after : State} {scope : ScopeOccurrenceId}
    (formed : WellFormed ctx.program state) (none_ : ∀ after result, unavailable = .ok (after, result) → result = none)
    (ran : Feature.Scopes.enter ctx header payload occurrence unavailable state = .ok (after, some scope)) :
    ∀ item ∈ itemList after.openItems, item.scope ≠ scope := by
  unfold Feature.Scopes.enter at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  split at ran
  rotate_right
  · exact absurd (none_ _ _ ran) (by simp)
  rename_i locals _
  obtain ⟨facts, shown⟩ : ∃ facts, state.recordOwned occurrence locals = state.recordWrites facts := ⟨_, rfl⟩
  rw [shown, enterScope_eq, recordWrites_eq] at ran
  cases ran
  intro item inside lies
  obtain ⟨entry, stands, named⟩ := List.mem_map.mp (formed.owned.itemScopes item inside)
  exact scopes_fresh formed entry stands (named.trans lies)

/-- `Hooks.enterSubProcess` leaves the scope occurrence it entered without an open item. -/
theorem enterSubProcess_empty {ctx : Ctx} (ops : Laws.Scopes.ScopesOps ctx.program (WellFormed ctx.program)) {header : Header}
    {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry} {state after : State} {scope : ScopeOccurrenceId}
    (formed : WellFormed ctx.program state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (ready : ∀ id ∈ entry.inner.toList, Beginnable state occurrence.scope id ∧
      Unclaimed state id ∧ ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope)
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry state = .ok (after, some scope)) :
    ∀ item ∈ itemList after.openItems, item.scope ≠ scope := by
  unfold Feature.Scopes.enterSubProcess at ran
  split at ran
  · exact enter_empty formed (fun _ _ same => by cases same; rfl) ran
  · exact enter_empty formed (fun _ _ same => by cases same; rfl) ran
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · rename_i interrupting _
        dsimp only at ran
        cases clears : (interrupting && !ctx.program.standsParent header.id)
        · rw [clears] at ran
          exact enter_empty formed (fun _ _ same => by cases same; rfl) ran
        · rw [clears] at ran
          rw [Laws.Hooks.interruptInside_eq] at ran
          dsimp only at ran
          obtain ⟨wHolds, wMember, wReady, -⟩ := Laws.Scopes.withdrawHost_keeps (scope := occurrence.scope) ops formed member begun ready
          obtain ⟨cleared, -, -⟩ := ops.clear ctx.positionLe _ occurrence entry.inner wHolds wMember begun wReady
          obtain ⟨marked, -, -⟩ := Laws.Scopes.interrupt_keeps ops cleared ctx.interruptedEnds occurrence.scope
          obtain ⟨recorded, -, -⟩ := Laws.Scopes.handling_keeps ops marked (ctx.interruptionEndsInstance occurrence.scope) entry.handled
          exact enter_empty recorded (fun _ _ same => by cases same; rfl) ran

/-- A Call leaves the called root it entered without an open item. -/
theorem enterCalled_empty {program called : Program} {state : State} (formed : WellFormed program state) (call : Occurrence)
    (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    ∀ item ∈ itemList (state.enterCalled called call variables definition businessKey).1.openItems,
      item.scope ≠ (state.enterCalled called call variables definition businessKey).2 := by
  rw [enterCalled_eq]
  intro item inside lies
  obtain ⟨entry, stands, named⟩ := List.mem_map.mp (formed.owned.itemScopes item inside)
  exact scopes_fresh formed entry stands (named.trans lies)
end K5bFresh
#print axioms K5bFresh.enterCalled_empty
#print axioms K5bFresh.enterSubProcess_empty
