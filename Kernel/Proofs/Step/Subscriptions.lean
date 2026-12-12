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

/-- A fired item's scope occurrence stands, and so does its host, if any, begun there. -/
theorem fired_hangs {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) : ∀ id, item.site.host? = some id → ∃ occurrence ∈ (state.closeItem item.id).occurrences,
      occurrence.id = id ∧ occurrence.begun = true ∧ occurrence.scope = item.scope := by
  rw [Laws.State.closeItem_eq]
  exact fun id hung => formed.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def])

/-- The subscription hooks' operations record (`Laws.Subscriptions.SubscriptionsOps`) of `WellFormed`. -/
theorem subscriptionsOps : Laws.Subscriptions.SubscriptionsOps program (Laws.State.WellFormed program) where
  fire _ _ _ formed fireable :=
    have ⟨_, member, same, conditional⟩ := fireable
    same ▸ queue_wellFormed formed (fireSound_of_open formed member (.inr (.inr (.inr conditional))))
  rekindJob _ item detail formed member phased :=
    Laws.State.rekindItem_wellFormed formed item.id (.job detail) (fun _ _ _ _ => Laws.State.job_awaits detail)
      (fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, kept⟩ := phased
        obtain ⟨anchorable, before, finish⟩ := (formed.sited item member).1.job held
        refine ⟨Laws.State.job_sited detail anchorable (fun incoming phase => before incoming (kept.trans phase))
          (fun phase => finish (kept.trans phase)), fun job found => ?_⟩
        rw [Laws.State.job_view] at found
        cases found
        exact ⟨was, held, kept⟩)
      (fun timer => by simp at timer)
      (fun other inside same => by
        rw [formed.distinct.items.eq_of_id inside member same]
        obtain ⟨was, held, _⟩ := phased
        exact Laws.State.SiteFits.rekindJob (formed.sited item member).2.2.2 (by rw [held]; rfl) detail)
      fun other inside same waits _ => by
        rw [formed.distinct.items.eq_of_id inside member same] at waits
        have fits := (formed.sited item member).2.2.2
        rw [waits] at fits
        obtain ⟨was, held, _⟩ := phased
        rw [fits.1] at held
        cases held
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
      fun _ _ _ _ _ => Laws.State.timer_subscribed detail
  rekindConditional _ id detail formed stored :=
    have ⟨item, member, same, conditional⟩ := stored
    Laws.State.rekindItem_wellFormed formed id (.conditional detail) (fun _ _ _ _ => Laws.State.triggers_await.2.2.2 detail)
      (fun item _ _ =>
        have sited := Laws.State.conditional_sited (program := program) item.element detail
        ⟨sited.1, fun _ found => by rw [sited.2] at found; cases found⟩) (fun timer => by simp at timer)
      (fun other inside named => by
        rw [formed.distinct.items.eq_of_id inside member (named.trans same.symm)]
        exact Laws.State.SiteFits.rekindConditional (formed.sited item member).2.2.2 conditional detail)
      fun _ _ _ _ _ => Laws.State.conditional_subscribed detail
  disarm _ host formed := Laws.State.disarm_wellFormed formed host
  openTimer _ detail _ formed member begun unstarted role reservable caught repeating :=
    have sited := Laws.State.timer_sited detail reservable repeating
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  openMessage _ detail _ formed member begun unstarted role reservable caught :=
    have sited := Laws.State.message_sited detail (.inr reservable)
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  openSignal _ detail _ formed member begun unstarted role reservable caught :=
    have sited := Laws.State.signal_sited detail reservable
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  openConditional _ detail occurrence formed member begun unstarted role caught :=
    have sited := Laws.State.conditional_sited (program := program) occurrence.element detail
    Laws.State.openItem_wellFormed formed _ member begun unstarted role sited.1 sited.2 fun _ => .inr caught
  subscribeTimer _ detail element _ _ formed role stands hangs reservable declared repeating _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.timer_sited detail reservable repeating
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.1 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
      (timedRole := fun _ => role) (fits := Laws.State.timer_fits detail declared)
  subscribeMessage _ detail element _ _ formed role stands hangs reservable declared _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.message_sited detail (.inr reservable)
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.1 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
      (timedRole := fun _ => role) (fits := Laws.State.message_fits detail declared)
  subscribeSignal _ detail element _ _ formed role stands hangs reservable declared _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.signal_sited detail reservable
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.2.1 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
      (timedRole := fun _ => role) (fits := Laws.State.signal_fits detail declared)
  subscribeConditional _ detail element _ _ formed role stands hangs _ declared _ := by
    obtain ⟨entry, inside, named⟩ := stands
    have sited := Laws.State.conditional_sited (program := program) element detail
    exact Laws.State.openSubscription_wellFormed formed _ element (List.mem_map.mpr ⟨entry, inside, named⟩) hangs
      (Laws.State.triggers_await.2.2.2 detail) sited.1 (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role))
      (timedRole := fun _ => role) (fits := Laws.State.conditional_fits detail declared)
  follow _ item next failed formed member timed reservable repeatable := by
    have role := (formed.sited item member).2.2.1 timed
    have sited := Laws.State.timer_sited next reservable fun _ => repeatable
    have stands := formed.owned.itemScopes item member
    have opened := Laws.State.openSubscription_wellFormed formed (.timer next) item.element stands
      (site := item.site) (fun id hung => formed.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def]))
      (Laws.State.triggers_await.1 next) sited.1
      (jobRole := fun _ found => by rw [sited.2] at found; cases found)
      (unstarted := fun job => absurd job (Laws.State.role_element_ne_job role)) (timedRole := fun _ => role)
      (fits := Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed next)
    have inside := Laws.State.openSubscription_mem formed member (.timer next) item.element stands item.site
    have kept := Laws.State.timer_sited failed reservable fun _ => repeatable
    exact Laws.State.rekindItem_wellFormed opened item.id (.timer failed)
      (fun _ _ _ _ => Laws.State.triggers_await.1 failed) (fun other present same => by
        rw [opened.distinct.items.eq_of_id present inside same]
        exact ⟨kept.1, fun _ found => by rw [kept.2] at found; cases found⟩)
      (fun _ other present same => by rw [opened.distinct.items.eq_of_id present inside same]; exact timed)
      (fun other present same => by
        rw [opened.distinct.items.eq_of_id present inside same]
        exact Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed failed)
      fun _ _ _ _ _ => Laws.State.timer_subscribed failed
  subscribed state kind element scope site _ := by
    have reserves := Laws.State.reserve_reserves state element scope site.role
    rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
    exact ⟨reserves.scopes, fun occurrence member => reserves.mem_of member, by rw [Laws.State.reserve_slots (role := _)]⟩
  closeComplete _ _ leave writes formed member _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_complete closed fired leave writes .outward
  gatewayComplete state item gateway leave writes formed member attached _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨host, present, named, ⟨begun, _⟩⟩ := formed.owned.attachments item member gateway attached
    have disarmed := Laws.State.disarm_wellFormed closed gateway
    have kept : host ∈ ((state.closeItem item.id).disarm gateway).occurrences := by
      refine Laws.State.disarm_keeps_begun _ gateway ?_ begun
      rw [Laws.State.closeItem_eq]; exact present
    refine fired_complete (named ▸ complete_wellFormed disarmed kept begun _ _ _)
      ((Laws.State.disarm_fired fired gateway).signal (fun _ same => by simp at same) (fun _ _ _ same => ?_)
        (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same) leave writes .outward
    obtain ⟨rfl, -⟩ := Signal.complete.inj same
    have := formed.attachedReserved item member (by rw [attached]; rfl) host present named
    rw [begun] at this
    cases this
  interruptComplete _ _ host leave writes formed member _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawOccurrence_fired closed fired host
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeldOf_fired withdrawn kept host
    exact fired_complete (queue_wellFormed (signal := .cancel host) withdrawn trivial) (kept.signal (fun _ same => by simp at same)
      (fun _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same) leave
      writes .outward
  reopenComplete _ item detail leave writes formed member timed role reservable repeatable _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have sited := Laws.State.timer_sited detail reservable fun _ => repeatable
    obtain ⟨reopened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
      (fun job => absurd job (Laws.State.role_element_ne_job role)) (fun _ => role)
      (Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed detail)
    exact fired_complete reopened kept leave writes .outward
  occur _ _ _ _ _ formed _ _ _ _ := queue_wellFormed formed trivial
  insideBegin state item element writes formed member start _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have hosted : Laws.State.WellFormed program ((state.closeItem item.id).withdrawHost item.scope) ∧
        Laws.State.Fired program ((state.closeItem item.id).withdrawHost item.scope) item := by
      rcases Laws.State.withdrawHost_cases (state.closeItem item.id) item.scope with same | ⟨host, same⟩ <;> rw [same]
      · exact ⟨closed, fired⟩
      · exact ⟨Laws.State.disarm_wellFormed closed host, Laws.State.disarm_fired fired host⟩
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawInside_fired hosted.1 hosted.2 item.scope
    obtain ⟨withdrawn, kept⟩ := Laws.State.withdrawHeld_fired withdrawn kept item.scope
    exact fired_begin withdrawn kept start element writes
  closeBegin _ _ element writes formed member start _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    fired_begin closed fired start element writes
  reopenBegin _ item detail element writes formed member timed role start reservable repeatable _ := by
    obtain ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    have sited := Laws.State.timer_sited detail reservable fun _ => repeatable
    obtain ⟨reopened, kept⟩ := Laws.State.openSubscription_fired closed fired (.timer detail) item.element fired.1
      (fired_hangs formed member) (Laws.State.triggers_await.1 detail) sited.1 sited.2
      (fun job => absurd job (Laws.State.role_element_ne_job role)) (fun _ => role)
      (Laws.State.SiteFits.rekindTimer (formed.sited item member).2.2.2 timed detail)
    exact fired_begin reopened kept start element writes
  bareBegin _ item _ _ formed member _ := bareBegin_wellFormed formed rfl (formed.owned.itemScopes item member) .flow
  jobBegin _ item _ formed member _ :=
    have ⟨closed, fired⟩ := Laws.State.closeItem_fired formed member
    bareBegin_wellFormed (fired_complete closed fired (.flows []) [] .outward) rfl
      (by rw [Laws.State.signal_eq, Laws.State.closeItem_eq]; exact formed.owned.itemScopes item member) .flow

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
