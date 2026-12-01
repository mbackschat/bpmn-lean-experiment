module

public import Kernel.State.Summarized
import all Kernel.State.Summarized

/-! # Laws of the kernel state: the owner primitives of the summarized fields

What each primitive of `Kernel.State.Summarized` writes: its one field, as the update the feature made before the
primitive owned it, so every law stated over that update reads the primitive through these equations. The one module that
sees `Kernel.State.Summarized`'s bodies. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

theorem takeToken_eq (state : State) (unit : UnitKey) :
    state.takeToken unit = { state with
      queuedTokens := state.queuedTokens.erase unit
      busyCount := busyUnmark state.busyCount ((state.queuedTokens[unit]?).toList.map (·.busyScope))
      idled := idleReport state.idled unit ((state.queuedTokens[unit]?).toList.map (·.busyScope))
      tokensIn := tokensReplaced state.tokensIn ((state.queuedTokens[unit]?).map (·.busyScope)) unit
      reachIn := reachUnmark state.reachIn ((state.queuedTokens[unit]?).toList.flatMap Token.flowReach) } := by
  simp only [State.takeToken]

theorem tokensOf_eq (state : State) (scope : ScopeOccurrenceId) : state.tokensOf scope =
    (state.tokensIn.getD scope ∅).keys.filterMap (state.queuedTokens[·]?) ++ state.batchTokens.filter (·.busyScope == scope) := by
  simp only [State.tokensOf]

theorem tokensBusy_def (state : State) (scope : ScopeOccurrenceId) :
    state.tokensBusy scope = (!(state.tokensIn.getD scope ∅).isEmpty || state.batchTokens.any (·.busyScope == scope)) := by
  simp only [State.tokensBusy]

/-- Taking a token off the queue commutes with setting the issuer. -/
theorem takeToken_issuing (state : State) (unit issuing : UnitKey) (next : Nat) :
    { state.takeToken unit with issuing, issueNext := next } = { state with issuing, issueNext := next }.takeToken unit := by
  simp only [State.takeToken]

theorem rekindItem_eq (state : State) (id : ItemKey) (kind : OpenKind) :
    state.rekindItem id kind =
      { state with openItems := state.openItems.map fun _ item => if item.id == id then { item with kind } else item } := by
  unfold State.rekindItem; rfl

theorem park_eq (state : State) (waiting : Parked) :
    state.park waiting = { state with
      slots := { state.slots with parkedMap := state.slots.parkedMap.insert waiting.occurrence waiting.flow }
      busyCount := busyUnmark (busyMark state.busyCount [waiting.occurrence.scope])
        ((state.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
      idled := idleReport state.idled state.issuing
        ((state.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
      reachIn := reachUnmark (reachMark state.reachIn waiting.reach)
        ((state.slots.parkedMap[waiting.occurrence]?).toList.flatMap fun flow => Parked.reach { occurrence := waiting.occurrence, flow }) } := by
  unfold State.park; rfl

theorem unpark_eq (state : State) (consumed : List Parked) :
    state.unpark consumed =
      { state with
        slots := { state.slots with
          parkedMap := state.slots.parkedMap.filter fun occurrence flow => !consumed.contains { occurrence, flow } }
        busyCount := busyUnmark state.busyCount ((state.slots.parked.filter (consumed.contains ·)).map (·.occurrence.scope))
        idled := idleReport state.idled state.issuing ((state.slots.parked.filter (consumed.contains ·)).map (·.occurrence.scope))
        reachIn := reachUnmark state.reachIn ((state.slots.parked.filter (consumed.contains ·)).flatMap Parked.reach) } := by
  unfold State.unpark; rfl

theorem putHeld_eq (state : State) (occurrence : Occurrence) :
    state.putHeld occurrence =
      { state with
        slots := { state.slots with heldMap := state.slots.heldMap.insert occurrence.id occurrence.scope }
        busyCount := busyUnmark (busyMark state.busyCount [occurrence.scope]) (state.slots.heldMap[occurrence.id]?).toList
        idled := idleReport state.idled state.issuing (state.slots.heldMap[occurrence.id]?).toList
        reachIn := reachUnmark (reachMark state.reachIn (Held.reach { occurrence := occurrence.id, scope := occurrence.scope }))
          ((state.slots.heldMap[occurrence.id]?).toList.flatMap fun scope => Held.reach { occurrence := occurrence.id, scope }) } := by
  unfold State.putHeld; rfl

theorem retain_eq (state : State) (retained : List Compensable) :
    state.retain retained =
      { state with slots := { state.slots with compensation := { state.slots.compensation with retained } } } := by
  unfold State.retain; rfl

theorem storeRun_eq (state : State) (run : CompensationRun) :
    state.storeRun run = { state with slots := { state.slots with compensation := state.slots.compensation.putRun run } } := by
  unfold State.storeRun; rfl

theorem startRun_eq (state : State) (kept : List Compensable) (run : CompensationRun) :
    state.startRun kept run =
      { state with slots := { state.slots with compensation := { state.slots.compensation.putRun run with retained := kept } } } := by
  unfold State.startRun; rfl

theorem eraseRun_eq (state : State) (key : RunKey) :
    state.eraseRun key = { state with slots := { state.slots with compensation := state.slots.compensation.removeRun key } } := by
  unfold State.eraseRun; rfl

theorem unholdRun_eq (state : State) (key : RunKey) (context : ScopeOccurrenceId) :
    state.unholdRun key context =
      { state with slots := { state.slots with compensation := state.slots.compensation.unholdContext key context } } := by
  unfold State.unholdRun; rfl

theorem dropRuns_eq (state : State) (inside : List ScopeOccurrenceId) :
    state.dropRuns inside = { state with slots := { state.slots with compensation := state.slots.compensation.dropScopes inside } } := by
  unfold State.dropRuns; rfl

end Kernel.Laws.State
