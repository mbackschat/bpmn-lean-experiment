module

public import Kernel.Laws.Work
public import Kernel.Laws.State.Variables
public import Kernel.Proofs.Step.Queue
import Kernel.Laws.State.Nested

/-! # Proofs: Work's operations record of `WellFormed`

`Laws.Work.WorkOps` filled for `Laws.State.WellFormed`, which `Kernel.Proofs.Step` composes with the other feature
records; split from it along that record (guard 10). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Step

variable {program : Program}

open Kernel

/-- An item that waits on an effect or an incident is no subscription's: a subscription's kind and a job await a trigger
(`Laws.State.AwaitsTrigger`), and a User Task's is none. `OpenKind`'s cases are told apart here, its dispatch owner. -/
theorem work_unsubscribed {kind : OpenKind} (work : kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true) :
    ¬ Laws.State.Subscribed kind := by
  have awaits {kind : OpenKind} (awaiting : Laws.State.AwaitsTrigger kind)
      (work : kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true) : False := by
    rw [awaiting.1, awaiting.2] at work
    simp at work
  cases kind with
  | userTask detail => exact Laws.State.userTask_unsubscribed detail
  | message detail => exact (awaits (Laws.State.triggers_await.2.1 detail) work).elim
  | signal detail => exact (awaits (Laws.State.triggers_await.2.2.1 detail) work).elim
  | conditional detail => exact (awaits (Laws.State.triggers_await.2.2.2 detail) work).elim
  | timer detail => exact (awaits (Laws.State.triggers_await.1 detail) work).elim
  | effect detail => exact Laws.State.effect_unsubscribed detail
  | incident detail => exact Laws.State.incident_unsubscribed detail
  | job detail => exact (awaits (Laws.State.job_awaits detail) work).elim

/-- An item that waits for a User Task waits for no firing (`Laws.State.FiredFits`): every other kind's view holds no
User Task. `OpenKind`'s cases are told apart here, its dispatch owner. -/
theorem task_unfired {kind : OpenKind} (task : kind.view.userTask.isSome = true) (fired : Fired) :
    ¬ Laws.State.FiredFits fired kind := by
  have untasked {kind : OpenKind} (none_ : kind.view.userTask = none) (task : kind.view.userTask.isSome = true) : False := by
    rw [none_] at task; cases task
  cases kind with
  | userTask detail => exact Laws.State.userTask_unfired detail fired
  | message detail => exact (untasked (Laws.State.others_untasked.1 detail) task).elim
  | signal detail => exact (untasked (Laws.State.others_untasked.2.1 detail) task).elim
  | conditional detail => exact (untasked (Laws.State.others_untasked.2.2.1 detail) task).elim
  | timer detail => exact (untasked (Laws.State.others_untasked.2.2.2.1 detail) task).elim
  | effect detail => exact (untasked (Laws.State.others_untasked.2.2.2.2.1 detail) task).elim
  | incident detail => exact (untasked (Laws.State.others_untasked.2.2.2.2.2 detail) task).elim
  | job detail => exact (untasked (Laws.State.job_unworked detail).1 task).elim

/-- No firing fits an item that waits on an effect or an incident (`Laws.State.FiredFits`): a subscription's kind and
a job await a trigger. `OpenKind`'s cases are told apart here, its dispatch owner. -/
theorem work_unfired {kind : OpenKind} (work : kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true)
    (fired : Fired) : ¬ Laws.State.FiredFits fired kind := by
  have awaits {kind : OpenKind} (awaiting : Laws.State.AwaitsTrigger kind)
      (work : kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true) : False := by
    rw [awaiting.1, awaiting.2] at work
    simp at work
  cases kind with
  | userTask detail => exact Laws.State.userTask_unfired detail fired
  | message detail => exact (awaits (Laws.State.triggers_await.2.1 detail) work).elim
  | signal detail => exact (awaits (Laws.State.triggers_await.2.2.1 detail) work).elim
  | conditional detail => exact (awaits (Laws.State.triggers_await.2.2.2 detail) work).elim
  | timer detail => exact (awaits (Laws.State.triggers_await.1 detail) work).elim
  | effect detail => exact Laws.State.effect_unfired detail fired
  | incident detail => exact Laws.State.incident_unfired detail fired
  | job detail => exact (awaits (Laws.State.job_awaits detail) work).elim

/-- Work's operations record (`Laws.Work.WorkOps`) of `WellFormed`. -/
theorem workOps : Laws.Work.WorkOps program (Laws.State.WellFormed program) where
  write _ scope writes rule formed := queueWrite_wellFormed formed scope writes rule
  complete _ _ leave writes rule formed member kind unstarted _ :=
    waited_wellFormed formed member unstarted (Laws.State.kind_unstaged formed member kind) leave writes rule
  completeOwner _ _ _ leave writes rule formed member owned link _ :=
    complete_wellFormed formed owned (owner_begun formed member owned link) leave writes rule
  raise _ _ _ code message patch formed member effect inside same :=
    effectRaise_wellFormed formed member effect code message patch inside same
  cancel _ formed := queue_wellFormed formed (by simp [Queueable, Laws.State.cancelled_ne_failed])
  decide _ fact formed := Laws.State.recordDecision_wellFormed formed fact
  rekindEffect _ id detail formed only := Laws.State.rekindItem_wellFormed formed id (.effect detail)
    (fun item member same waits => by rcases only item member same with work | work <;> simp [waits.1, waits.2] at work)
    (fun item member same =>
      have sited := Laws.State.effect_sited detail ((formed.sited item member).1.work (only item member same))
      ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩) (fun timer => by simp at timer)
    (fun item member same => Laws.State.SiteFits.rekindEffect (formed.sited item member).2.2.2 (only item member same) detail)
    fun item member same fired fits => absurd fits (work_unfired (only item member same) fired)
  rekindIncident _ id detail formed only := Laws.State.rekindItem_wellFormed formed id (.incident detail)
    (fun item member same waits => by rcases only item member same with work | work <;> simp [waits.1, waits.2] at work)
    (fun item member same =>
      have sited := Laws.State.incident_sited detail ((formed.sited item member).1.work (only item member same))
      ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩) (fun timer => by simp at timer)
    (fun item member same => Laws.State.SiteFits.rekindIncident (formed.sited item member).2.2.2 (only item member same) detail)
    fun item member same fired fits => absurd fits (work_unfired (only item member same) fired)
  rekindUserTask _ id detail formed only := Laws.State.rekindItem_wellFormed formed id (.userTask detail)
    (fun _ _ _ _ => Laws.State.userTask_awaits detail)
    (fun item member same =>
      have sited := Laws.State.userTask_sited detail ((formed.sited item member).1.userTask (only item member same))
      ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩) (fun timer => by simp at timer)
    (fun item member same => Laws.State.SiteFits.rekindUserTask (formed.sited item member).2.2.2 (only item member same) detail)
    fun item member same fired fits => absurd fits (task_unfired (only item member same) fired)
  workKind _ item formed member waits := by
    cases start : (program.element? item.element).bind (·.start?) with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, _, ⟨effect, incident⟩⟩ := formed.typed item member (by rw [start]; rfl)
      rw [effect, incident] at waits
      simp at waits
  activity element _ _ typed := by
    cases known : program.element? element with
    | none => rfl
    | some found =>
      rw [known] at typed
      cases found with
      | activity header payload => exact Laws.IL.start?_activity header payload
      | scope header payload => exact Laws.IL.start?_scope header payload
      | event header payload => exact Laws.IL.start?_event header payload
      | gateway header payload => exact Laws.IL.start?_gateway header payload
      | start header payload => simp [Laws.IL.activity?_start] at typed
  distinct _ formed item member other inside same :=
    formed.distinct.items.eq_of_id (member) (inside) same
  queued state signal := by rw [Laws.State.signal_eq]
  kept _ _ := ⟨by rw [Laws.State.signal_eq], by rw [Laws.State.signal_eq]⟩
  completeBegun _ _ leave writes rule formed member begun _ := complete_wellFormed formed member begun leave writes rule
  housed _ _ formed member := housed_of formed member
  recordWrites _ facts formed := Laws.State.recordWrites_wellFormed formed facts
  hold _ _ formed member _ := hold_wellFormed formed member
  bind _ _ occurrence formed member := Laws.State.bindLocals_wellFormed formed (formed.owned.occurrenceScopes occurrence member)
  enter _ element locals _ formed member begun _ _ unowned :=
    ⟨Laws.State.enterScope_wellFormed formed element (formed.owned.occurrenceScopes _ member) locals
      fun _ named => ⟨_, member, Option.some.inj named, begun, rfl⟩, by rw [Laws.State.enterScope_eq],
      (fun entry inside owns => by
        rw [Laws.State.enterScope_eq] at inside
        rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
        · exact absurd owns (unowned entry old)
        · exact ⟨rfl, rfl⟩), Laws.State.enterScope_stages formed element locals member begun⟩
  openUserTask _ detail _ formed member begun unstarted role activity :=
    have sited := Laws.State.userTask_sited detail activity
    ⟨Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inl activity,
      by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]⟩
  openTimeout state detail occurrence listener formed member begun declared :=
    have fits := Laws.State.timeout_fits (task := occurrence.id) detail declared
    have timesOut := fits.timesOut
    have sited := Laws.State.timer_sited detail (.inr timesOut) fun _ => .inr (.inr timesOut)
    ⟨Laws.State.openSubscription_wellFormed formed (.timer detail) occurrence.element
      (formed.owned.occurrenceScopes occurrence member) (site := .timeout occurrence.id listener)
      (fun id hung => ⟨occurrence, member, by simpa using hung, begun, rfl⟩) (Laws.State.triggers_await.1 detail) sited.1
      (jobStands := fun _ found => by rw [sited.2] at found; cases found)
      (timedRole := fun _ => .inr ⟨_, _, rfl⟩) (fits := fits),
      by
        rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
        exact (Laws.State.reserve_reserves state occurrence.element occurrence.scope _).mem_of member⟩
  closeTimeout _ _ formed member timed :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_complete closed fired (Laws.State.timer_unstaged formed member timed) (.flows []) (.values []) .outward
  followTimeout _ item next formed member timed := by
    obtain ⟨timer, found, recurs⟩ := timed
    have isTimer : item.kind.view.timer.isSome = true := by rw [found]; rfl
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨reservable, repeating⟩ := (formed.sited item member).1.timer found
    have sited := Laws.State.timer_sited next reservable fun _ => repeating recurs
    obtain ⟨opened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer next) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 next) sited.1 sited.2
      (fun _ => (formed.sited item member).2.2.1 isTimer)
      (Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 isTimer next)
    exact fired_complete opened kept (Laws.State.timer_unstaged formed member isTimer) (.flows []) (.values []) .outward
  openMessage _ detail _ formed member begun unstarted role activity :=
    have sited := Laws.State.message_sited detail (.inl activity)
    ⟨Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inl activity,
      by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]⟩
  openEffect _ detail _ formed member begun unstarted role activity :=
    have sited := Laws.State.effect_sited detail (.inl activity)
    ⟨Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inl activity,
      by rw [Laws.State.openItem_eq, Laws.State.putItem_eq]⟩
  crossJob state occurrence formed _ := by
    rw [Laws.State.crossJob_eq]
    split
    · rw [Laws.State.activate_eq, Laws.State.issue_eq]
      exact Laws.State.issue_wellFormed formed _ fun _ same => by
        cases same; exact Laws.State.instanceOf_tabled formed.issued _
    · exact formed
  enterCalled _ _ variables definition businessKey formed member begun _ _ _ := by
    refine ⟨Laws.State.enterCalled_wellFormed formed program member begun variables definition businessKey, ?_, ?_⟩ <;>
      rw [Laws.State.enterCalled_eq _ _ _ _ _]
    exact ⟨_, Laws.State.mem_scopeList_insert_self, rfl⟩
  begin _ _ _ formed stands _ := by
    obtain ⟨entry, inside, named⟩ := stands
    exact bareBegin_wellFormed formed (by simp [Laws.State.names]) (List.mem_map.mpr ⟨entry, inside, named⟩) .flow

/-- **A raised Call's local map lands in a scope occurrence that stands** (`raised-call-locals-without-scope`): the
search passes the Call's outputs at a called root it found standing (`Laws.Propagation.SearchHooks.callOutputs`), and the
map lands in the Call's frame, which a lookup found, or the root's parent, which stands in a rooted state
(`Laws.State.parent_mem`). -/
theorem raisedCallLocals_stand {s : State} (formed : Laws.State.WellFormed program s) {ctx : Ctx} {root : ScopeOccurrence}
    {own : List (String × Value)} {target : ScopeOccurrenceId} (present : root ∈ s.scopes)
    (ran : Feature.Work.raisedLocalTarget ctx root own s = .ok (some target)) : (s.scopeOf? target).isSome := by
  have stands : ∃ entry ∈ s.scopes, entry.id = target := by
    rcases Laws.Work.raisedLocalTarget_some ran with ⟨_, -, found⟩ | parent
    · exact Laws.State.localScope?_stands found
    · exact List.mem_map.mp (Laws.State.parent_mem formed.rooted present parent)
  obtain ⟨entry, member, rfl⟩ := stands
  rw [Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed member]
  rfl

end Kernel.Proofs.Step
