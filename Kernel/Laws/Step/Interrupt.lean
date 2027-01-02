module

public import Kernel.Laws.Hooks
public import Kernel.Laws.State.Begin
public import Kernel.Laws.State.RemovalKeeps

/-! # Laws of the step function: a queued interruption's clearing

`Step.interruptBehind` clears the scope occurrence an Event Sub-Process marked `asyncBefore` interrupted and keeps the
jobs it stands there (R-06). The jobs are read from the state, so that the clearing may keep them follows from
`Laws.State.WellFormed` alone, with no premise on what the queue holds: a job's occurrence lies in the cleared scope
occurrence itself, and an item hanging on an occurrence shares its reservation with no other
(`ReservationsClaimed.attached`), a job's among them. What an invariant beside `WellFormed` keeps of the clearing then
follows from what it keeps of the State operations the clearing is made of (`interruptInside_jobs`): Scopes' record says
so once for them all (`Laws.Scopes.ScopesOps.clearFired`, `Proofs.Cancellation.scopesOps_alongside`), and the hooks'
contract hands it to the closure (`Laws.Step.HookContract.interrupt`), so a new invariant fills nothing for it. Nothing
executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel
open Kernel.Laws.State

variable {program : Program}

/-- A standing job is an open item of its scope occurrence that hangs on no occurrence. -/
theorem mem_standingJobs {s : State} {element : ElementId} {scope : ScopeOccurrenceId} {job : OpenItem}
    (listed : job ∈ s.standingJobs element scope) :
    job ∈ itemList s.openItems ∧ job.scope = scope ∧ job.attachedTo = none := by
  rw [standingJobs_def, List.mem_filter, itemsIn_def] at listed
  obtain ⟨inside, reads⟩ := listed
  obtain ⟨key, -, found⟩ := List.mem_filterMap.mp inside
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at reads
  exact ⟨mem_itemList.mpr ⟨key, (Option.filter_eq_some_iff.mp found).1⟩, reads.1.1, reads.2⟩

/-- What a clearing of `scope` may keep and what it may leave hanging (`clearInside_wellFormed`), of the jobs an element
stands there in `s`, in any well-formed state `t` whose items and occurrences `s` holds. -/
theorem standingJobs_keepable {s t : State} (formed : WellFormed program s) (element : ElementId) (scope : ScopeOccurrenceId)
    (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) :
    (∀ occurrence ∈ t.occurrences, occurrence.id ∈ (s.standingJobs element scope).map (·.id.occurrence) →
      ¬ StrictlyWithin t occurrence.scope scope) ∧
    ∀ item ∈ itemList t.openItems,
      (¬ Within t item.scope scope ∨ item.id.occurrence ∈ (s.standingJobs element scope).map (·.id.occurrence)) →
      ∀ host, item.attachedTo = some host → ∀ occurrence ∈ t.occurrences, occurrence.id = host →
        ¬ Within t occurrence.scope scope ∨ host ∈ (s.standingJobs element scope).map (·.id.occurrence) := by
  refine ⟨fun occurrence member kept strict => ?_, fun item member placement host hangs found standing named => ?_⟩
  · obtain ⟨job, listed, same⟩ := List.mem_map.mp kept
    obtain ⟨inside, lies, -⟩ := mem_standingJobs listed
    obtain ⟨anchor, anchorIn, anchorId, anchored⟩ := formed.owned.itemOccurrences job inside
    obtain rfl := nodup_map_eq formed.distinct.occurrences (occurrences _ member) anchorIn (same.symm.trans anchorId.symm)
    exact strict.2 (anchored.2.trans lies)
  · obtain ⟨anchored, anchoredIn, anchoredId, facts⟩ := formed.owned.attachments item (items _ member) host hangs
    obtain rfl := nodup_map_eq formed.distinct.occurrences (occurrences _ standing) anchoredIn (named.trans anchoredId.symm)
    rcases placement with outside | kept
    · exact .inl (facts.2 ▸ outside)
    · obtain ⟨job, listed, same⟩ := List.mem_map.mp kept
      obtain ⟨inside, -, free⟩ := mem_standingJobs listed
      obtain ⟨anchor, anchorIn, anchorId, -⟩ := formed.owned.itemOccurrences item (items _ member)
      have unbegun := formed.attachedReserved item (items _ member) (by simp [hangs]) anchor anchorIn anchorId
      have single := formed.claimed.attached item (items _ member) (by simp [hangs])
        ⟨anchor, anchorIn, anchorId, unbegun⟩ job inside same
      subst single
      rw [free] at hangs
      cases hangs

/-- **A queued interruption's clearing keeps a property carried beside `WellFormed`** that disarming, clearing and the
two marks an interruption leaves keep: it clears a scope occurrence that stands and keeps the handler's jobs there. -/
theorem interruptInside_jobs {rel : State → Prop} {ctx : Ctx} {s : State} {element : ElementId}
    {scope : ScopeOccurrenceId} (formed : WellFormed ctx.program s) (holds : rel s)
    (stands : ∃ entry ∈ s.scopes, entry.id = scope)
    (disarm : ∀ host, rel (s.disarm host))
    (clear : ∀ t, WellFormed ctx.program t → scope ∈ scopeIds t →
      (∀ occurrence ∈ t.occurrences, occurrence.id ∈ (s.standingJobs element scope).map (·.id.occurrence) →
        ¬ StrictlyWithin t occurrence.scope scope) → rel t →
      rel (t.clearInside ctx.positionLe scope ((s.standingJobs element scope).map (·.id.occurrence))))
    (interrupted : ∀ t interrupted, rel t → rel { t with interrupted })
    (handled : ∀ t handledError, rel t → rel { t with handledError }) :
    WellFormed ctx.program (ctx.interruptInside scope ((s.standingJobs element scope).map (·.id.occurrence)) none s) ∧
      rel (ctx.interruptInside scope ((s.standingJobs element scope).map (·.id.occurrence)) none s) := by
  have present : scope ∈ scopeIds s := List.mem_map.mpr stands
  have cleared : WellFormed ctx.program ((s.withdrawHost scope).clearInside ctx.positionLe scope
      ((s.standingJobs element scope).map (·.id.occurrence))) ∧ rel ((s.withdrawHost scope).clearInside ctx.positionLe scope
      ((s.standingJobs element scope).map (·.id.occurrence))) := by
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · have keepable := standingJobs_keepable formed element scope (fun _ => id) fun _ => id
      exact ⟨clearInside_wellFormed formed present keepable.1 keepable.2, clear s formed present keepable.1 holds⟩
    · have disarmed := disarm_wellFormed formed host
      have still : scope ∈ scopeIds (s.disarm host) := by
        rw [scopeIds, scopes_congr (by rw [disarm_def])]; exact present
      have keepable := standingJobs_keepable (t := s.disarm host) formed element scope
        (fun _ member => disarm_items s host member) fun _ member => (disarm_occurrences s host).subset member
      exact ⟨clearInside_wellFormed disarmed still keepable.1 keepable.2, clear _ disarmed still keepable.1 (disarm host)⟩
  rw [Laws.Hooks.interruptInside_eq]
  simp only [handling_eq, interrupt_eq]
  split <;> split
  · exact ⟨handling_wellFormed (interrupt_wellFormed cleared.1 _) _, handled _ _ (interrupted _ _ cleared.2)⟩
  · exact ⟨handling_wellFormed cleared.1 _, handled _ _ cleared.2⟩
  · exact ⟨interrupt_wellFormed cleared.1 _, interrupted _ _ cleared.2⟩
  · exact cleared

/-- A queued interruption's clearing keeps `WellFormed`. -/
theorem interruptInside_wellFormed {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : ∃ entry ∈ s.scopes, entry.id = scope) :
    WellFormed ctx.program (ctx.interruptInside scope ((s.standingJobs element scope).map (·.id.occurrence)) none s) :=
  (interruptInside_jobs (rel := fun _ => True) formed trivial stands (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) fun _ _ _ => trivial).1

end Kernel.Laws.Step
