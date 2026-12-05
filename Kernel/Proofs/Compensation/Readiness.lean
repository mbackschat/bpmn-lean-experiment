module

public import Kernel.Laws.Compensation

/-! # Proofs of compensation: what the readiness work keeps

What `Hooks.handlerCompleted` and `Signal.compensationReady` (DC30) keep, from `Kernel.Laws.Compensation`'s spec lemmas
and fuel induction (`runs_keep`), without the feature's bodies. Nothing executable imports this module.
-/

public section

namespace Kernel.Proofs.Compensation

open Kernel
open Kernel.Laws.Compensation (RunsOps Follows ready_spec handlerCompleted_spec holdEnd_keeps runs_keep unhold_keeps
  isRun_iff unhold_eq put_resumes putRun_pending held_pending)

/-- `Hooks.handlerCompleted` keeps what a release keeps (`ReleaseKeeps`) of a context that stands, also when it leaves
the context and queues the run's end instead (`holdEnd`, DC30). -/
theorem handlerCompleted_keep {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (ctx : Ctx) {occurrence : Occurrence} {state after : State} (holds : inv state)
    (stands : occurrence.scope ∈ state.scopes.map (·.id))
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) : inv after ∧ Follows settled state after := by
  rcases handlerCompleted_spec ran with ⟨owner, found, rfl⟩ | released
  · exact holdEnd_keeps ops ctx holds stands found
  · exact (runs_keep ops ctx _).2.1 _ _ _ holds stands released

/-- `Signal.compensationReady` keeps `inv` and follows when the run's scope occurrence stands: a join's readiness
begins the join as `BeginKeeps` keeps, the run's end keeps what an advance keeps (`AdvanceKeeps`). -/
theorem ready_keep {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (ctx : Ctx) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {state after : State} (holds : inv state) (stands : scope ∈ state.scopes.map (·.id))
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) :
    inv after ∧ Follows settled state after := by
  rcases ready_spec ran with rfl | ⟨owner, _, ended⟩ | ⟨owner, record, join, begins⟩
  · exact ⟨holds, .refl _⟩
  · obtain ⟨context, _, _, advanced⟩ := ended
    have trimmed := unhold_keeps ops context owner holds
    obtain ⟨kept, follows, -⟩ := (runs_keep ops ctx _).1 _ _ _ _ trimmed.1
      (by rw [unhold_eq, Laws.State.unholdRun_eq]; exact stands) advanced
    exact ⟨kept, trimmed.2.trans follows⟩
  · obtain ⟨began, context, begun, rfl⟩ := begins
    have found := join.found
    have member := List.mem_of_find?_eq_some found
    have own : owner.scope = scope := by
      exact ((isRun_iff scope trigger owner).1 (List.find?_some found)).1
    have fits := ops.fits state owner holds member
    obtain ⟨keptBegun, followsBegun, -, rest⟩ := (runs_keep ops ctx _).2.2 _ _ _ _ _ _ holds stands
      ⟨owner, member, own, rfl, List.mem_of_find?_eq_some join.pending⟩ begun
    obtain ⟨bounds, placed, runsBegun⟩ := rest
    have ownerBegun := runsBegun owner member (own ▸ stands)
    rw [Laws.State.storeRun_eq]
    refine ⟨(ops.store began _ _ keptBegun ?fit ?contexts ?resumes ?stored
        (fun indexed => Laws.State.putRun_indexed indexed _) (fun counted => Laws.State.putRun_resumes counted _)
        (fun counted => Laws.State.putRun_triggers counted _) ?tabled (·.put _) (.putRun _ _)).1,
      followsBegun.trans (.same (ops.store began _ _ keptBegun ?fit ?contexts ?resumes ?stored
        (fun indexed => Laws.State.putRun_indexed indexed _) (fun counted => Laws.State.putRun_resumes counted _)
        (fun counted => Laws.State.putRun_triggers counted _) ?tabled (·.put _) (.putRun _ _)).2 rfl (.refl _) rfl (.refl _))⟩
    case fit =>
      intro other inside
      rcases Laws.State.mem_putRun_or inside with old | new
      · exact .inl old
      · rw [new]
        refine .inr ⟨⟨fun occurrence leave resumes => followsBegun.2.2.1 _ (fits.1 occurrence leave resumes), fits.2.1,
          fun entered running => ?_⟩, ops.stands began owner keptBegun ownerBegun⟩
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at running
        rcases running with old | rfl
        · obtain ⟨oldBelow, oldPlaced⟩ := fits.2.2 entered old
          refine ⟨followsBegun.grows.issued oldBelow, fun entry inside named => ?_⟩
          rcases followsBegun.2.1 entry inside with kept | fresh
          · exact oldPlaced entry kept named
          · exact absurd oldBelow (named ▸ fresh)
        · exact ⟨bounds.2, own ▸ placed⟩
    case tabled =>
      have tabled := ops.tabled began keptBegun
      refine tabled.put (fun waiting inside => ?_) (fun held running => ?_) (tabled.leaves owner ownerBegun)
      · simp only [List.mem_filter] at inside
        exact tabled.pending owner ownerBegun waiting inside.1
      · rcases List.mem_append.mp running with old | here
        · exact tabled.running owner ownerBegun held old
        · rw [List.mem_singleton.mp here]
          exact tabled.pending owner ownerBegun _ (List.mem_of_find?_eq_some join.pending)
    case contexts =>
      intro other inside entered running
      rcases Laws.State.mem_putRun_or inside with old | new
      · exact .inl ⟨other, old, running⟩
      · rw [new] at running
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at running
        rcases running with old | rfl
        · exact .inl ⟨owner, ownerBegun, old⟩
        · refine .inr fun body inside active => ?_
          exact bounds.1 (ops.slotsIssued state holds body (followsBegun.2.2.2.1 body inside) _ active)
    case resumes =>
      exact putRun_pending keptBegun (fun _ old => old) fun _ _ _ resumed => held_pending holds member resumed
    case stored =>
      refine .held (fun _ member => by simpa only [Laws.State.putRun_retained] using member) fun other inside => ?_
      rcases Laws.State.mem_putRun_or inside with old | new
      · exact ⟨other, old, rfl, rfl, fun _ => id⟩
      · rw [new]
        refine ⟨owner, ownerBegun, rfl, rfl, fun record waiting => ?_⟩
        simp only [List.mem_filter] at waiting
        exact waiting.1

end Kernel.Proofs.Compensation
