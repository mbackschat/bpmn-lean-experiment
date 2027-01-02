module

public import Kernel.Laws.Step.Idle
public import Kernel.Proofs.Former.PlacedFrame

/-! # Proofs: the scope occurrence a begin enters stands

Which of `Step.requireScope`'s guards (`begin-into-missing-scope`) a well-formed state passes, read from what queued the
work and the stale gate before it (`Step.stale`), never from the order the closure runs its units in: a queued begin
names an issued scope occurrence (`ReservationsClaimed.scopesIssued`), and so does a queued `occur` under the placement
lane (`Former.PlacedLane.issued`), which the stale gate refuses once it is gone; a flow token's scope occurrence stands
while it is queued (`Owned.tokenScopes`), and the root stands in every well-formed state (`Rooted`). Past the guard, an
`occur`'s reservation is found where `Step.complete` looks (`queued-work-occurrence-gone`). Nothing executable imports
this module.
-/

@[expose] public section

namespace Kernel.Proofs.Step

variable {program : Program}

open Kernel Kernel.Step

/-- An issue history reads only the scope occurrences, their counters and the issue table, so a state that agrees with
`s` on those has issued what `s` has. -/
theorem scopeIssued_congr {s t : State} {scope : ScopeOccurrenceId} (issued : Laws.State.ScopeIssued s scope)
    (scopes : t.scopeMap = s.scopeMap) (ordinals : t.scopeOrdinals = s.scopeOrdinals) (table : t.issued = s.issued) :
    Laws.State.ScopeIssued t scope := by
  obtain ⟨H, history, held⟩ := issued
  refine ⟨H, ?_, held⟩
  simpa [Laws.State.ScopeHistory, State.scopes, scopes, ordinals, table] using history

/-- **A queued begin passes its begin's guard** (`Step.begin`, `begin-into-missing-scope`): its scope occurrence was
issued when it was queued, and the run that takes it off the queue changes no scope occurrence, counter or issue
before its work runs, so its work is refused as stale (`Step.stale`, CIB-LIM-0055) or finds the scope occurrence
standing. The same holds for a begin deferred as a token (`Step.moveToken`). -/
theorem queuedBegin_requireScope {s t : State} (formed : Laws.State.WellFormed program s) {request : BeginRequest}
    (queued : Laws.State.Queued s request) (scopes : t.scopeMap = s.scopeMap) (ordinals : t.scopeOrdinals = s.scopeOrdinals)
    (table : t.issued = s.issued) {hooks : Hooks} {ctx : Ctx}
    (fresh : stale t (signalWork hooks ctx (.begin request)) = false) : requireScope t request.scope = .ok () := by
  have issued := scopeIssued_congr (formed.claimed.scopesIssued request queued) scopes ordinals table
  obtain ⟨entry, inside, named⟩ :=
    Laws.Step.scope_of_fresh fresh (by rw [Laws.Step.beginWork_scopes]; exact List.mem_singleton_self _) issued
  apply Laws.Step.requireScope_of_stands
  have keyed : Laws.State.ScopesKeyed t.scopeMap := scopes ▸ formed.distinct.scopesKeyed
  exact named ▸ Laws.State.stands_of_mem keyed inside

/-- **A queued `occur` passes its guard** (`Step.signalWork`'s `occur`, `begin-into-missing-scope`): under the placement
lane's model premise, a queued reservation's scope occurrence was issued (`Former.PlacedLane.issued`), which the stale
gate refuses once it is gone, as `queuedBegin_requireScope` reads a begin's. -/
theorem queuedOccur_requireScope {s t : State} (formed : Former.PlacedForm program s) (refs : Laws.IL.ReferencesPlaced program)
    {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} {writes : List (String × Value)} {rule : WriteRule}
    {offers : List WriteEvent} (queued : Signal.occur element scope leave writes rule offers ∈ Laws.State.allSignals s)
    (scopes : t.scopeMap = s.scopeMap) (ordinals : t.scopeOrdinals = s.scopeOrdinals) (table : t.issued = s.issued)
    {hooks : Hooks} {ctx : Ctx} (fresh : stale t (signalWork hooks ctx (.occur element scope leave writes rule offers)) = false) :
    requireScope t scope = .ok () := by
  have issued := scopeIssued_congr ((formed.2 refs).issued scope (.inl ⟨element, leave, .inl ⟨writes, rule, offers, queued⟩⟩))
    scopes ordinals table
  obtain ⟨entry, inside, named⟩ :=
    Laws.Step.scope_of_fresh fresh (by rw [Laws.Step.occurWork_scopes]; exact List.mem_singleton_self _) issued
  apply Laws.Step.requireScope_of_stands
  have keyed : Laws.State.ScopesKeyed t.scopeMap := scopes ▸ formed.1.distinct.scopesKeyed
  exact named ▸ Laws.State.stands_of_mem keyed inside

/-- **An `occur` completes what it reserved** (`Step.signalWork`'s `occur`, `queued-work-occurrence-gone` in `Step.complete`):
past `requireScope` the scope occurrence stands, so the reservation's key was never issued (`Laws.State.Reserves.fresh`) and
the reservation is inserted under it, where `Step.complete` finds it. -/
theorem occur_reserved {s : State} (formed : Laws.State.WellFormed program s) {element : ElementId} {scope : ScopeOccurrenceId}
    (required : requireScope s scope = .ok ()) :
    (s.reserve element scope).1.occurrence? (s.reserve element scope).2.id = some (s.reserve element scope).2 := by
  have reserves := Laws.State.reserve_reserves s element scope
  obtain ⟨entry, inside, named⟩ := Laws.Step.requireScope_stands required
  have stands : (s.reserve element scope).2.scope ∈ Laws.State.standingKeys s := by
    rw [reserves.placed]; exact List.mem_map.mpr ⟨entry, inside, named⟩
  have above : ∀ o ∈ s.occurrences, o.id ≠ (s.reserve element scope).2.id := fun o member same =>
    reserves.fresh formed.issuer stands (same ▸ formed.issued.occurrences o member)
  exact Laws.State.occurrence?_of_mem (reserves.occurrencesKeyed formed.distinct.occurrencesKeyed)
    (reserves.reserved_mem formed.distinct.occurrencesKeyed above)

/-- **A flow token passes its arrival's first guard** (`Step.takeFlow`, `begin-into-missing-scope`): its scope occurrence
stands while it is queued (`Owned.tokenScopes`), and taking it off the queue removes no scope occurrence. -/
theorem flowToken_requireScope {s t : State} (formed : Laws.State.WellFormed program s) {flow : FlowId}
    {scope : ScopeOccurrenceId} {source : Option FlowSource} (queued : Token.flow flow scope source ∈ Laws.State.allQueuedTokens s)
    (scopes : t.scopeMap = s.scopeMap) : requireScope t scope = .ok () := by
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.tokenScopes _ queued)
  apply Laws.Step.requireScope_of_stands
  have keyed : Laws.State.ScopesKeyed t.scopeMap := scopes ▸ formed.distinct.scopesKeyed
  have standing := Laws.State.stands_of_mem keyed (show entry ∈ t.scopes by simpa [State.scopes, scopes] using inside)
  rw [named] at standing
  rwa [Laws.State.busyScope_flow] at standing

/-- **A root start passes its guard** (`Step.openRootStart`, `begin-into-missing-scope`): the root stands in every
well-formed state (`Rooted`). -/
theorem root_requireScope {s : State} (formed : Laws.State.WellFormed program s) : requireScope s State.root = .ok () := by
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp formed.rooted.1
  apply Laws.Step.requireScope_of_stands
  exact named ▸ Laws.State.stands_of_mem formed.distinct.scopesKeyed inside

/-- **An arrival that goes on passes its later guards** (`Step.arrive`'s `before` job and `Step.begin`,
`begin-into-missing-scope`): the token's scope occurrence stood at the take, the take's listeners and the offer of their
writes keep every scope occurrence where none raised (`HookContract.take`, `HookContract.evaluateTaken`, through
`BeginFrame.scopes`), and marking the writes offered touches the draft alone. -/
theorem tookTo_requireScope {hooks : Hooks} {writes : Laws.Step.PipelineWrites}
    (contract : Laws.Step.HookContract hooks writes Laws.State.WellFormed) {ctx : Ctx} {flow : FlowId}
    {scope : ScopeOccurrenceId} {source : Option FlowSource} {target : ElementId} {state taken : State}
    (formed : Laws.State.WellFormed ctx.program state) (found : ctx.program.target? flow = some target)
    (queue : Laws.Step.TakenFlow (Laws.State.WellFormed ctx.program) ctx.program flow scope source state)
    (took : Laws.Step.TookTo hooks ctx flow scope source state taken true) : requireScope taken scope = .ok () := by
  obtain ⟨stands, cases⟩ := took
  have kept : ∀ {after : State}, Laws.State.ScopesKeyed after.scopeMap → after.scopes = state.scopes →
      requireScope after scope = .ok () := fun {after} keyed same => by
    obtain ⟨entry, inside, named⟩ := stands
    apply Laws.Step.requireScope_of_stands
    exact named ▸ Laws.State.stands_of_mem keyed (same ▸ inside)
  rcases cases with ⟨-, never⟩ | ⟨ran, -⟩ | ⟨heard, evaluated, interrupted, rest⟩
  · cases never
  · obtain ⟨later, frame⟩ := contract.take _ _ _ _ _ _ _ _ formed stands found queue ran
    exact kept later.distinct.scopesKeyed (frame (by decide +kernel)).scopes
  · obtain ⟨ran, offered, rfl, -⟩ := rest
    obtain ⟨heardFormed, heardFrame⟩ := contract.take _ _ _ _ _ _ _ _ formed stands found queue ran
    obtain ⟨evaluatedFormed, evaluatedFrame⟩ := contract.evaluateTaken _ _ _ _ _ _ heardFormed offered
    rw [Laws.Step.markOffered_ran]
    exact kept evaluatedFormed.distinct.scopesKeyed (evaluatedFrame.scopes.trans (heardFrame (by decide +kernel)).scopes)

/-- **A root start's begin passes its guard** (`Step.beginRoot`, `begin-into-missing-scope`): what the start runs before
its start Event begins keeps `WellFormed` (`Laws.Step.rootOpened_keeps`, `Laws.Step.openInstance_keeps`), where the root
stands (`root_requireScope`). -/
theorem rootBegin_requireScope {hooks : Hooks} {writes : Laws.Step.PipelineWrites} {pick : Laws.Step.Pick}
    (contract : Laws.Step.HookContract hooks writes Laws.State.WellFormed)
    (phases : Laws.Step.BodyPhases Laws.State.WellFormed pick) {ctx : Ctx} {payload : StartPayload}
    {trigger : StartTrigger} {state opened started : State} {interrupted : Bool}
    (formed : Laws.State.WellFormed ctx.program state)
    (opening : openRootStart hooks ctx payload trigger state = .ok opened)
    (entered : openInstance hooks ctx State.root opened = .ok (started, interrupted)) :
    requireScope started State.root = .ok () := by
  obtain ⟨stands, ran⟩ := Laws.Step.openRootStart_ok opening
  have openedFormed := (Laws.Step.rootOpened_keeps contract phases formed stands ran).1
  exact root_requireScope (Laws.Step.openInstance_keeps contract phases openedFormed entered).1

end Kernel.Proofs.Step
