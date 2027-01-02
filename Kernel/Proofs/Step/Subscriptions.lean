module

public import Kernel.Laws.Subscriptions
public import Kernel.Proofs.Step.Queue

/-! # Proofs: Subscriptions' operations record of `WellFormed`

`Laws.Subscriptions.SubscriptionsOps` filled for `Laws.State.WellFormed`, which `Kernel.Proofs.Step` composes with the
other feature records; split from it along that record (guard 10). Each opener and rekind discharges where its item
stands (`Laws.State.Sited`, `Laws.State.SiteFits`) from its own field's premises. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Step

variable {program : Program}

open Kernel

/-- Only a Timer's fire fits a job or a Timer, and only a Conditional's firing a Conditional (`Laws.State.FiredFits`), so a
rekind that keeps a job a job, a Timer a Timer or a Conditional a Conditional keeps what fits it. `OpenKind`'s cases are
told apart here, its dispatch owner. -/
theorem fits_timer {kind : OpenKind} {fired : Fired}
    (timed : kind.view.job.isSome = true ∨ kind.view.timer.isSome = true) (fits : Laws.State.FiredFits fired kind) :
    ∃ at_, fired = .timer at_ := by
  have clocked : Laws.State.FiredFits (.timer 0) kind := timed.symm
  cases kind with
  | job _ => exact Laws.State.job_fired fits
  | timer _ => exact Laws.State.timer_fired fits
  | userTask detail => exact (Laws.State.userTask_unfired detail _ clocked).elim
  | message _ => obtain ⟨_, other⟩ := Laws.State.message_fired clocked; cases other
  | signal _ => obtain ⟨_, other⟩ := Laws.State.signal_fired clocked; cases other
  | conditional _ => obtain ⟨_, other⟩ := Laws.State.conditional_fired clocked; cases other
  | effect detail => exact (Laws.State.effect_unfired detail _ clocked).elim
  | incident detail => exact (Laws.State.incident_unfired detail _ clocked).elim

theorem fits_conditional {kind : OpenKind} {fired : Fired} (conditional : kind.view.conditional.isSome = true)
    (fits : Laws.State.FiredFits fired kind) : ∃ write, fired = .condition write := by
  have conditioned : Laws.State.FiredFits (.condition none) kind := conditional
  cases kind with
  | conditional _ => exact Laws.State.conditional_fired fits
  | userTask detail => exact (Laws.State.userTask_unfired detail _ conditioned).elim
  | message _ => obtain ⟨_, other⟩ := Laws.State.message_fired conditioned; cases other
  | signal _ => obtain ⟨_, other⟩ := Laws.State.signal_fired conditioned; cases other
  | timer _ => obtain ⟨_, other⟩ := Laws.State.timer_fired conditioned; cases other
  | job _ => obtain ⟨_, other⟩ := Laws.State.job_fired conditioned; cases other
  | effect detail => exact (Laws.State.effect_unfired detail _ conditioned).elim
  | incident detail => exact (Laws.State.incident_unfired detail _ conditioned).elim

/-- A fired Timer's item closed and its cycle reopened keeps a state well-formed, as `reopenComplete` reopens it. -/
private theorem reopened_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) {detail : TimerDetail} (timed : item.kind.view.timer.isSome = true)
    (role : item.site.role = .element) (reservable : Laws.IL.Reservable program item.element)
    (repeatable : Laws.State.Repeatable program item.element) :
    Laws.State.WellFormed program ((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1 := by
  obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
  have sited := Laws.State.timer_sited detail (.inl reservable) fun _ => repeatable
  exact (Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
    (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
    (fun _ => .inl ⟨role, reservable⟩)
    (Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed detail)).1

/-- The subscription hooks' operations record (`Laws.Subscriptions.SubscriptionsOps`) of `WellFormed`. -/
theorem subscriptionsOps : Laws.Subscriptions.SubscriptionsOps program (Laws.State.WellFormed program) where
  fire _ _ _ formed fireable :=
    have ⟨_, member, same, conditional⟩ := fireable
    same ▸ queue_wellFormed formed ⟨fireSound_of_open formed member conditional, fun _ => nofun⟩
  recordDropped _ facts formed := Laws.State.recordDropped_wellFormed formed facts
  rekindJob _ item detail formed member phased :=
    Laws.State.rekindItem_wellFormed formed item.id (.job detail) (fun _ _ _ _ => Laws.State.job_awaits detail)
      (fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, kept⟩ := phased
        refine ⟨Laws.State.job_sited _ detail, fun job found => ?_⟩
        rw [Laws.State.job_view] at found
        cases found
        exact ⟨was, held, kept⟩)
      (fun timer => by simp at timer)
      (fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, kept⟩ := phased
        refine Laws.State.SiteFits.rekindJob (formed.sited item member).2.2.2 (by rw [held]; rfl) detail fun job same => ?_
        rw [same, Laws.State.job_view] at held
        cases held
        exact kept.symm)
      fun other inside same _ fits => by
        rw [formed.distinct.items.eq_of_id inside member same] at fits
        obtain ⟨was, held, _⟩ := phased
        obtain ⟨_, rfl⟩ := fits_timer (.inl (by rw [held]; rfl)) fits
        exact Laws.State.job_fits_fired detail _
  rekindTimer _ item detail formed member kept :=
    Laws.State.rekindItem_wellFormed formed item.id (.timer detail) (fun _ _ _ _ => Laws.State.triggers_await.1 detail)
      (fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, recurrence⟩ := kept
        obtain ⟨reservable, repeating⟩ := (formed.sited item member).1.timer held
        have sited := Laws.State.timer_sited detail reservable fun recurs => repeating (recurrence ▸ recurs)
        exact ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩)
      (fun _ other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, _⟩ := kept
        rw [held]; rfl)
      (fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, _⟩ := kept
        exact Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 (by rw [held]; rfl) detail)
      fun other inside same _ fits => by
        rw [formed.distinct.items.eq_of_id inside member same] at fits
        obtain ⟨was, held, _⟩ := kept
        obtain ⟨_, rfl⟩ := fits_timer (.inr (by rw [held]; rfl)) fits
        exact Laws.State.timer_fits_fired detail _
  rekindConditional _ id detail formed stored :=
    have ⟨item, member, same, conditional⟩ := stored
    Laws.State.rekindItem_wellFormed formed id (.conditional detail) (fun _ _ _ _ => Laws.State.triggers_await.2.2.2 detail)
      (fun item _ _ =>
        have sited := Laws.State.conditional_sited (program := program) item.element detail
        ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩) (fun timer => by simp at timer)
      (fun other inside named => by
        rw [formed.distinct.items.eq_of_id inside member (named.trans same.symm)]
        exact Laws.State.SiteFits.rekindConditional (formed.sited item member).2.2.2 conditional detail)
      fun other inside named _ fits => by
        rw [formed.distinct.items.eq_of_id inside member (named.trans same.symm)] at fits
        obtain ⟨_, rfl⟩ := fits_conditional conditional fits
        exact Laws.State.conditional_fits_fired detail _
  disarm _ host formed := Laws.State.disarm_wellFormed formed host
  openTimer _ detail _ formed member begun unstarted role reservable caught repeating :=
    have sited := Laws.State.timer_sited detail (.inl reservable) repeating
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 (fun _ => .inr caught) fun _ => reservable
  openMessage _ detail _ formed member begun unstarted role reservable caught :=
    have sited := Laws.State.message_sited detail (.inr reservable)
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  openSignal _ detail _ formed member begun unstarted role reservable caught :=
    have sited := Laws.State.signal_sited detail reservable
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  openConditional _ detail occurrence formed member begun unstarted role caught :=
    have sited := Laws.State.conditional_sited (program := program) occurrence.element detail
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  subscribeTimer _ detail element _ _ formed role stands hangs reservable declared repeating _ placed := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.timer_sited detail (.inl reservable) repeating
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.1 detail) sited.1 (jobStands := fun _ found => by rw [sited.2] at found; cases found)
      (timedRole := fun _ => .inl ⟨role, reservable⟩) (fits := Laws.State.timer_fits detail declared) (placed := placed)
  subscribeMessage _ detail element _ _ formed role stands hangs reservable declared _ placed := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.message_sited detail (.inr reservable)
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.1 detail) sited.1 (jobStands := fun _ found => by rw [sited.2] at found; cases found)
      (timedRole := by simp) (fits := Laws.State.message_fits detail declared) (placed := placed)
  subscribeSignal _ detail element _ _ formed role unwaited stands hangs reservable declared _ placed := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.signal_sited detail reservable
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.2.1 detail) sited.1 (jobStands := fun _ found => by rw [sited.2] at found; cases found)
      (timedRole := by simp) (fits := Laws.State.signal_fits detail declared) (unwaited := fun waited => absurd waited unwaited)
      (placed := placed)
  subscribeConditional _ detail element _ _ formed role stands hangs _ declared _ placed := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.conditional_sited (program := program) element detail
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.2.2 detail) sited.1 (jobStands := fun _ found => by rw [sited.2] at found; cases found)
      (timedRole := by simp) (fits := Laws.State.conditional_fits detail declared) (placed := placed)
  follow _ item next failed formed member recurring := by
    obtain ⟨timer, found, recurs⟩ := recurring
    have timed : item.kind.view.timer.isSome = true := by rw [found]; rfl
    obtain ⟨reservable, repeating⟩ := (formed.sited item member).1.timer found
    have sited := Laws.State.timer_sited next reservable fun _ => repeating recurs
    have stands := formed.owned.itemScopes item member
    have opened := Laws.State.openSubscription_wellFormed formed (.timer next) item.element stands
      (site := item.site) (fun id hung => formed.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def]))
      (Laws.State.triggers_await.1 next) sited.1
      (jobStands := fun _ found => by rw [sited.2] at found; cases found)
      (timedRole := fun _ => (formed.sited item member).2.2.1 timed)
      (fits := Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed next)
      (placed := formed.startsPlaced item member)
    have inside := Laws.State.openSubscription_mem formed member (.timer next) item.element stands item.site
    have kept := Laws.State.timer_sited failed reservable fun _ => repeating recurs
    exact Laws.State.rekindItem_wellFormed opened item.id (.timer failed)
      (fun _ _ _ _ => Laws.State.triggers_await.1 failed) (fun other present same => by
        rw [opened.distinct.items.eq_of_id present inside same]
        exact ⟨kept.1, fun _ found => by rw [kept.2] at found; cases found⟩)
      (fun _ other present same => by rw [opened.distinct.items.eq_of_id present inside same]; exact timed)
      (fun other present same => by
        rw [opened.distinct.items.eq_of_id present inside same]
        exact Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed failed)
      fun other present same _ fits => by
        rw [opened.distinct.items.eq_of_id present inside same] at fits
        obtain ⟨_, rfl⟩ := fits_timer (.inr timed) fits
        exact Laws.State.timer_fits_fired failed _
  subscribed state kind element scope site _ := by
    have reserves := Laws.State.reserve_reserves state element scope site.role
    rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
    exact ⟨reserves.scopes, fun occurrence member => reserves.mem_of member, by rw [Laws.State.reserve_slots (role := _)]⟩
  closeComplete _ _ leave writes formed member unstaged _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_complete closed fired unstaged leave writes .outward
  gatewayComplete state item gateway leave writes formed member attached _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨host, present, named, ⟨begun, _⟩⟩ := formed.owned.attachments item member gateway attached
    have disarmed := Laws.State.disarm_wellFormed closed gateway
    have kept : host ∈ ((state.closeItem item.id).disarm gateway).occurrences := by
      refine Laws.State.disarm_keeps_begun _ gateway ?_ begun
      rw [Laws.State.closeItem_eq]; exact present
    refine fired_complete (named ▸ complete_wellFormed disarmed kept begun _ _ _)
      ((Laws.State.disarm_fired fired gateway).signal (fun _ same => by simp at same) (fun _ _ _ same => ?_)
        (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same)
      (fun staged => by rw [Laws.State.openItem_attachedTo_def, staged, Laws.State.host?_staged] at attached; cases attached) leave writes .outward
    obtain ⟨rfl, -⟩ := Signal.complete.inj same
    have := formed.attachedReserved item member (by rw [attached]; rfl) host present named
    rw [begun] at this
    cases this
  interruptComplete _ _ host leave writes formed member unstaged _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawOccurrence_fired closed fired host
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeldOf_fired withdrawn kept host
    exact fired_complete (queue_wellFormed (signal := .cancel host) withdrawn trivial) (kept.signal (fun _ same => by simp at same)
      (fun _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same) unstaged
      leave writes .outward
  reopenComplete _ item detail leave writes formed member timed role reservable repeatable _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have sited := Laws.State.timer_sited detail (.inl reservable) fun _ => repeatable
    obtain ⟨reopened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
      (fun _ => .inl ⟨role, reservable⟩)
      (Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed detail)
    refine fired_complete reopened kept (fun staged => ?_) leave writes .outward
    have fits := (formed.sited item member).2.2.2
    rw [staged] at fits
    obtain ⟨job, kind, _⟩ := fits
    rw [kind, Laws.State.job_untimed] at timed
    cases timed
  occur _ _ _ _ _ formed _ _ _ _ := queue_wellFormed formed trivial
  insideBegin state item element writes _ formed member site start _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have hosted : Laws.State.WellFormed program ((state.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((state.closeItem item.id).withdrawHost item.scope) item := by
      rcases Laws.State.withdrawHost_cases (state.closeItem item.id) item.scope with same | ⟨host, same⟩ <;> rw [same]
      · exact ⟨closed, fired⟩
      · exact ⟨Laws.State.disarm_wellFormed closed host, Laws.State.disarm_fired fired host⟩
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawInside_fired hosted.1 hosted.2 item.scope
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeld_fired withdrawn kept item.scope
    exact fired_begin withdrawn kept site start element writes
  insideStand state item _ _ _ formed member _ _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have hosted : Laws.State.WellFormed program ((state.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((state.closeItem item.id).withdrawHost item.scope) item := by
      rcases Laws.State.withdrawHost_cases (state.closeItem item.id) item.scope with same | ⟨host, same⟩ <;> rw [same]
      · exact ⟨closed, fired⟩
      · exact ⟨Laws.State.disarm_wellFormed closed host, Laws.State.disarm_fired fired host⟩
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawInside_fired hosted.1 hosted.2 item.scope
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeld_fired withdrawn kept item.scope
    exact bareBegin_wellFormed withdrawn rfl kept.1 .flow
  insideInterrupt state item _ values writer formed member := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have hosted : Laws.State.WellFormed program ((state.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((state.closeItem item.id).withdrawHost item.scope) item := by
      rcases Laws.State.withdrawHost_cases (state.closeItem item.id) item.scope with same | ⟨host, same⟩ <;> rw [same]
      · exact ⟨closed, fired⟩
      · exact ⟨Laws.State.disarm_wellFormed closed host, Laws.State.disarm_fired fired host⟩
    exact queue_wellFormed (queue_wellFormed (signal := .write item.scope values writer) (Laws.State.withdrawHeld_wellFormed
      (Laws.State.withdrawInside_fired hosted.1 hosted.2 item.scope).1 item.scope) trivial) trivial
  closeBegin _ _ element writes _ formed member site start _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_begin closed fired site start element writes
  reopenBegin _ item detail element writes _ formed member timed site start reservable repeatable _ := by
    have role : item.site.role = .element := by rw [site, Laws.State.role_start]
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have sited := Laws.State.timer_sited detail (.inl reservable) fun _ => repeatable
    obtain ⟨reopened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
      (fun _ => .inl ⟨role, reservable⟩)
      (Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed detail)
    exact fired_begin reopened kept site start element writes
  bareBegin _ item _ _ _ formed member _ := bareBegin_wellFormed formed rfl (formed.owned.itemScopes item member) .flow
  jobRelease _ _ _ formed member site present named first := released_wellFormed formed member site present named first
  jobBegin _ item _ formed member site _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    bareBegin_wellFormed (fired_complete closed fired (Laws.State.job_unstaged site) (.flows []) (.values []) .outward) rfl
      (by rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact formed.owned.itemScopes item member) .flow
  jobOccur _ item _ _ formed member site _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    queue_wellFormed (fired_complete closed fired (Laws.State.job_unstaged site) (.flows []) (.values []) .outward) trivial
  withdrawCancel state host formed := by
    have withdrawn : Laws.State.WellFormed program (state.withdrawOccurrence host) := by
      rw [Laws.State.withdrawOccurrence_eq formed.owners]
      exact (Laws.State.withdrawAll _ _
        (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed formed host) host)).1
    exact queue_wellFormed (signal := .cancel host) (Laws.State.withdrawHeldOf_induction (Laws.State.WellFormed program)
      (fun _ scope kept => Laws.State.withdrawHeld_wellFormed kept scope) _ host withdrawn) trivial
  write _ _ _ _ formed := queue_wellFormed formed trivial
  closeCancel _ item formed member := queue_wellFormed (signal := .cancel item.id.occurrence) (Laws.State.closeItem_fired formed member).1 trivial
  reopenCancel _ item detail formed member timed role reservable repeatable :=
    queue_wellFormed (signal := .cancel item.id.occurrence) (reopened_wellFormed (detail := detail) formed member timed role
      reservable repeatable) trivial
  closeCancelBegin _ item _ _ _ formed member _ _ :=
    bareBegin_wellFormed (queue_wellFormed (signal := .cancel item.id.occurrence) (Laws.State.closeItem_fired formed member).1 trivial) rfl
      (by rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact formed.owned.itemScopes item member) .flow
  reopenCancelBegin _ item detail _ _ _ formed member timed site reservable repeatable _ :=
    bareBegin_wellFormed (queue_wellFormed (signal := .cancel item.id.occurrence) (reopened_wellFormed (detail := detail)
      formed member timed (by rw [site, Laws.State.role_start]) reservable repeatable) trivial) rfl
      (by
        rw [Laws.State.signal_eq, Laws.State.openSubscription_eq, Laws.State.putItem_eq]
        rw [show ∀ t : State, Laws.State.scopeIds t = t.scopes.map (·.id) from fun _ => rfl,
          (Laws.State.reserve_reserves _ _ _ _).scopes, Laws.State.closeItem_eq]
        exact formed.owned.itemScopes item member) .flow
  jobHandler state item _ _ formed member site parented published :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.itemScopes item member)
    have kept : Laws.State.ScopeGrows state
        ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)) := by
      rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact .of_same rfl rfl (.refl _)
    bareBegin_wellFormed (fired_complete closed fired (Laws.State.job_unstaged site) (.flows []) (.values []) .outward) rfl
      (by rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact formed.owned.itemScopes item member)
      (.compensation (kept.issued (by
        rcases published with rfl | stands
        · exact (named ▸ formed.issued.scopes entry inside).of_parent? parented
        · obtain ⟨home, standsIn, rfl⟩ := Laws.State.mem_of_stands stands
          exact formed.issued.scopes home standsIn)))
  schedule _ item held detail formed member phase present begun placed :=
    Laws.State.openSubscription_wellFormed formed (.job detail) item.element (formed.owned.itemScopes item member)
      (site := .delivery held.id) (fun _ hung => ⟨held, present, by simpa using hung, begun, placed⟩)
      (Laws.State.job_awaits detail) (Laws.State.job_sited _ detail)
      (jobStands := fun job found => by
        rw [Laws.State.job_view] at found
        cases found
        rw [phase]
        exact Laws.State.stands_delivery.mpr (by simp [Laws.State.placeFor]))
      (fits := ⟨detail, rfl, phase⟩)
  deliver state item host target address formed member site present signalled := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have completed := fired_complete closed fired (fun staged => by rw [site] at staged; cases staged) (.flows [])
      (.values []) .outward
    have apart : target.id ≠ item.id := fun same => by
      rw [formed.distinct.items.eq_of_id present member same] at signalled
      obtain ⟨job, kind, _⟩ := site ▸ (formed.sited item member).2.2.2
      rw [kind, Laws.State.job_unsignalled] at signalled
      cases signalled
    have open_ : target ∈ itemList ((state.closeItem item.id).signal
        (.complete item.id.occurrence (.flows []) (.values []) .outward)).openItems := by
      rw [Laws.State.signal_eq, Laws.State.closeItem_eq]
      exact (Laws.State.mem_itemList_erase formed.distinct.items).mpr ⟨present, apart⟩
    exact queue_wellFormed completed ⟨fireSound_of_open completed open_ ⟨signalled, _, _, rfl⟩, fun _ => nofun⟩

/-- Only a Timer's view names a deadline (`Laws.State.undated`), so an item a deadline names is a subscription's.
`OpenKind`'s cases are told apart here, its dispatch owner. -/
theorem dated_subscribed {kind : OpenKind} (dated : kind.view.deadlineMs.isSome = true) : Laws.State.Subscribed kind := by
  cases kind with
  | timer detail => exact Laws.State.timer_subscribed detail
  | userTask detail => rw [Laws.State.undated.1 detail] at dated; cases dated
  | message detail => rw [Laws.State.undated.2.1 detail] at dated; cases dated
  | signal detail => rw [Laws.State.undated.2.2.1 detail] at dated; cases dated
  | conditional detail => rw [Laws.State.undated.2.2.2.1 detail] at dated; cases dated
  | effect detail => rw [Laws.State.undated.2.2.2.2.1 detail] at dated; cases dated
  | incident detail => rw [Laws.State.undated.2.2.2.2.2.1 detail] at dated; cases dated
  | job detail => rw [Laws.State.undated.2.2.2.2.2.2 detail] at dated; cases dated

/-- A Timer's fire on an item no job, whose Timer's incident is not open, finds its deadline: with
`Laws.Subscriptions.unexhausted_timer` and `Laws.State.SiteFits.unjobbed`, `Feature.Subscriptions.admitFiring` takes
`Laws.Subscriptions.admitFiring_timer`'s arm for every fitted Timer's fire `trigger` admits, so `not-a-timer` is
unreachable from a well-formed state. `OpenKind`'s cases are told apart here, its dispatch owner. -/
theorem fits_dated {kind : OpenKind} {at_ : Nat} (fits : Laws.State.FiredFits (.timer at_) kind)
    (unjobbed : kind.view.job = none) (live : ∀ timer, kind.view.timer = some timer → timer.incidentOpen = false) :
    ∃ deadlineMs, kind.view.deadlineMs = some deadlineMs := by
  cases kind with
  | timer detail => exact ⟨_, Laws.State.timer_dated (live detail (Laws.State.timer_view detail))⟩
  | job detail => rw [Laws.State.job_view] at unjobbed; cases unjobbed
  | userTask detail => exact (Laws.State.userTask_unfired detail _ fits).elim
  | message _ => obtain ⟨_, other⟩ := Laws.State.message_fired fits; cases other
  | signal _ => obtain ⟨_, other⟩ := Laws.State.signal_fired fits; cases other
  | conditional _ => obtain ⟨_, other⟩ := Laws.State.conditional_fired fits; cases other
  | effect detail => exact (Laws.State.effect_unfired detail _ fits).elim
  | incident detail => exact (Laws.State.incident_unfired detail _ fits).elim

/-- The work a wait asks its host for is its own item's: a Timer's or a job's names the run its item stands before, and only
while its incident is closed, and an effect's is the item's detail. A host that starts, holds or releases work by `closing`
therefore never acts for a run that is over, nor for one only a command may allow. -/
theorem closing_own (kind : OpenKind) :
    (∀ firing, kind.view.closing = .timer firing →
      ∃ detail, kind = .timer detail ∧ detail.incidentOpen = false ∧ detail.firing = firing) ∧
    (∀ firing, kind.view.closing = .job firing →
      ∃ detail, kind = .job detail ∧ detail.incidentOpen = false ∧ detail.firing = firing) ∧
    ∀ detail, kind.view.closing = .effect detail → kind = .effect detail := by
  cases kind with
  | userTask detail => simp [Laws.State.userTask_closing]
  | message detail => simp [Laws.State.message_closing]
  | signal detail => simp [Laws.State.signal_closing]
  | conditional detail => simp [Laws.State.conditional_closing]
  | effect detail => simp [Laws.State.effect_closing]
  | incident detail => simp [Laws.State.incident_closing]
  | timer detail => cases open_ : detail.incidentOpen <;> simp [Laws.State.timer_closing, open_]
  | job detail => cases open_ : detail.incidentOpen <;> simp [Laws.State.job_closing, open_]

/-- The item a Timer input fires (`Step.step`'s `.timerFire`, `Step.timerItem?`) is open and waits for a Timer's fire:
one its deadline names is a Timer (`dated_subscribed`'s cases), one its job or Timer names a job or a Timer. -/
theorem timerFire_fits {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {item : OpenItem} (at_ : Nat)
    (found : ((item? ctx state occurrence (·.deadlineMs) <|> item? ctx state occurrence (·.job)) <|>
      item? ctx state occurrence (·.timer)) = some item) :
    item ∈ itemList state.openItems ∧ Laws.State.FiredFits (.timer at_) item.kind := by
  cases dated : item? ctx state occurrence (·.deadlineMs) with
  | some dated' =>
    rw [dated] at found
    cases found
    refine ⟨Laws.Hooks.item?_mem dated, ?_⟩
    have named := Laws.Hooks.item?_view dated
    cases kind : item.kind with
    | timer detail => exact Laws.State.timer_fits_fired detail at_
    | userTask detail => rw [kind, Laws.State.undated.1 detail] at named; cases named
    | message detail => rw [kind, Laws.State.undated.2.1 detail] at named; cases named
    | signal detail => rw [kind, Laws.State.undated.2.2.1 detail] at named; cases named
    | conditional detail => rw [kind, Laws.State.undated.2.2.2.1 detail] at named; cases named
    | effect detail => rw [kind, Laws.State.undated.2.2.2.2.1 detail] at named; cases named
    | incident detail => rw [kind, Laws.State.undated.2.2.2.2.2.1 detail] at named; cases named
    | job detail => rw [kind, Laws.State.undated.2.2.2.2.2.2 detail] at named; cases named
  | none =>
    rw [dated] at found
    cases jobbed : item? ctx state occurrence (·.job) with
    | some jobbed' =>
      rw [jobbed] at found
      cases found
      exact ⟨Laws.Hooks.item?_mem jobbed, .inr (Laws.Hooks.item?_view jobbed)⟩
    | none =>
      rw [jobbed] at found
      exact ⟨Laws.Hooks.item?_mem found, .inl (Laws.Hooks.item?_view found)⟩

/-- The item a Timer input fires (`Step.step`'s `.timerFire`) at a wait is open and of a subscription's kind: one its
deadline or Timer names is a Timer, and a job stands at no wait (`Laws.State.SiteFits`). With `fireItem_wait` and
`trigger_wait` (`Kernel.Laws.Subscriptions.Sites`), the `.wait` arm finds its catch Event on the Timer input's path. -/
theorem timerFire_subscribed {ctx : Ctx} {state : State} {occurrence : OccurrenceRef} {item : OpenItem}
    (formed : Laws.State.WellFormed ctx.program state)
    (found : ((item? ctx state occurrence (·.deadlineMs) <|> item? ctx state occurrence (·.job)) <|>
      item? ctx state occurrence (·.timer)) = some item) (site : item.site = .wait) :
    item ∈ itemList state.openItems ∧ Laws.State.Subscribed item.kind := by
  cases dated : item? ctx state occurrence (·.deadlineMs) with
  | some dated' =>
    rw [dated] at found
    cases found
    exact ⟨Laws.Hooks.item?_mem dated, dated_subscribed (Laws.Hooks.item?_view dated)⟩
  | none =>
    rw [dated] at found
    cases jobbed : item? ctx state occurrence (·.job) with
    | some jobbed' =>
      rw [jobbed] at found
      cases found
      have member := Laws.Hooks.item?_mem jobbed
      have fits := (formed.sited _ member).2.2.2
      rw [site] at fits
      have job := Laws.Hooks.item?_view jobbed
      simp only [fits.1] at job
      cases job
    | none =>
      rw [jobbed] at found
      exact ⟨Laws.Hooks.item?_mem found, .inr (.inr (.inl (Laws.Hooks.item?_view found)))⟩

end Kernel.Proofs.Step
