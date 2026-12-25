module

public import Kernel.Hooks
public import Kernel.Laws.Hooks
import Kernel.Laws.State.Attached
import Kernel.Laws.Hooks.Refs
public import Kernel.Laws.State.Parts
public import Kernel.Laws.State.Subtree
public import Kernel.Laws.Except
import Kernel.Laws.Step.Elements
import Kernel.Laws.IL.Types.Work
public import Kernel.Laws.Subscriptions.Placed
public import Kernel.Laws.Subscriptions.Rules
public import Kernel.Laws.Subscriptions.Timers
public import Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions
public import Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Subscriptions.Conditions
public import Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Subscriptions.Delivery

/-! # Laws of subscriptions: the hooks

What `Kernel.Feature.Subscriptions`' hooks do and keep of an invariant, under the operations record
`SubscriptionsOps`, and that a write is offered by index to the items a scan would offer it to (`offered_eq`). The rules of the subscriptions semantics over open items and their non-vacuity witnesses are
`Kernel.Laws.Subscriptions.Rules`', the Timer lexeme laws, which read no state,
`Kernel.Laws.Subscriptions.Timers`', and where an armed subscription stands, read off no body,
`Kernel.Laws.Subscriptions.Placed`'. Nothing executable imports this module.
-/

-- guard-exception(10): the laws read `Feature.Subscriptions`' bodies, which only this module and namesake submodules may
-- open (guard 5); 2026-12-12: split-off `Laws.Subscriptions.Sites` and `.Contests` drew two guard-5 and four guard-15
-- findings, and a split-off module lies outside the feature's rebuild cone.

@[expose] public section

namespace Kernel.Laws.Subscriptions

open Laws.Step (ArmFrame openSubscription_armFrame)

variable {program : Program}

open Kernel
open Kernel.Laws.State (Within scopeIds occurrenceIds AwaitsTrigger)

/-! ## The state invariant under Subscriptions' hooks

Subscriptions' share of the proof wave's state-invariant lane (P2): `Hooks.delivered`, a query, picks the open item a
delivery names. -/

/-- `Hooks.delivered` finds the item through `item?`, by the Message channel or the Signal its delivery carries. -/
theorem delivered_found {ctx : Ctx} {data : DeliveryInput} {state : State} {item : OpenItem} {fired : Fired}
    (ran : Feature.Subscriptions.delivered ctx data state = .ok (item, fired)) :
    item? ctx state data.occurrence (·.channel) = some item ∨ item? ctx state data.occurrence (·.signal) = some item := by
  unfold Feature.Subscriptions.delivered at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact .inl ‹_› | exact .inr ‹_›

/-! ## Preservation

What the subscription hooks keep of an invariant: a completing occurrence's leaving disarms it, and an offered write
records a Conditional item's last value and queues the firings its contests resolve to. -/

/-- What the subscription hooks need of the state operations they apply, for an invariant `inv` of an instance that
runs `program`. A firing (`Hooks.trigger`) closes the item it fires, may withdraw, disarm or reopen, and then completes
what the item waited on or begins an Event Sub-Process with a start Event's reservation: one obligation per shape the
firing takes, each from the state the item is open in, of an element the program declares a start Event or none, as the
firing tells by the program. -/
structure SubscriptionsOps (program : Program) (inv : State → Prop) : Prop where
  /-- A Conditional item's firing (`Conditions.fireAll`), of a key an open Conditional item holds: a Conditional's
  firing, the one kind this field queues (hub class H4). -/
  fire : ∀ state id write, inv state →
    (∃ item ∈ itemList state.openItems, item.id = id ∧ item.kind.view.conditional.isSome = true) →
    inv (state.signal (.fire id (.condition write)))
  /-- The journal's records of firings an interruption overtook (`Conditions.settleOvertaken`). -/
  recordDropped : ∀ state facts, inv state → inv (state.recordDropped facts)
  /-- What an open job waits for replaced (`State.rekindItem`, `Feature.Subscriptions.setJobRetries`), its phase kept.
  Each rekind and opener field is stated over one kind's payload (opener reshape P, owner 2026-12-11), so a clause indexed
  by kind holds of what it opens by that kind alone (`Laws.State.Sited`). -/
  rekindJob : ∀ state item (detail : JobDetail), inv state → item ∈ itemList state.openItems →
    (∃ was, item.kind.view.job = some was ∧ was.phase = detail.phase) → inv (state.rekindItem item.id (.job detail))
  /-- What an open Timer waits for replaced, its recurrence kept. -/
  rekindTimer : ∀ state item (detail : TimerDetail), inv state → item ∈ itemList state.openItems →
    (∃ was, item.kind.view.timer = some was ∧ was.recurrence = detail.recurrence) →
    inv (state.rekindItem item.id (.timer detail))
  /-- What the open Conditional item under `id` waits for replaced by its last value (`evaluateItem`). -/
  rekindConditional : ∀ state id (detail : ConditionalWaitDetail), inv state →
    (∃ item ∈ itemList state.openItems, item.id = id ∧ item.kind.view.conditional.isSome = true) →
    inv (state.rekindItem id (.conditional detail))
  disarm : ∀ state host, inv state → inv (state.disarm host)
  /-- A catch Event's Timer item (`Hooks.openCatch`) for a begun occurrence that stands, of an element the program
  declares no start Event, on a catching element without an envelope (`Laws.IL.Reservable`), repeating only where a
  Timer may (`Laws.State.Repeatable`), numbered under its element's counter. -/
  openTimer : ∀ state (detail : TimerDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none → occurrence.role = .element →
    Laws.IL.Reservable program occurrence.element → Laws.State.Declares program .wait occurrence.element →
    (detail.recurrence.isSome = true → Laws.State.Repeatable program occurrence.element) →
    inv (state.openItem (.timer detail) occurrence)
  /-- A catch Event's Message item, as `openTimer`. -/
  openMessage : ∀ state (detail : MessageWaitDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none → occurrence.role = .element →
    Laws.IL.Reservable program occurrence.element → Laws.State.Declares program .wait occurrence.element →
    inv (state.openItem (.message detail) occurrence)
  /-- A catch Event's Signal item, as `openTimer`. -/
  openSignal : ∀ state (detail : SignalWaitDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none → occurrence.role = .element →
    Laws.IL.Reservable program occurrence.element → Laws.State.Declares program .wait occurrence.element →
    inv (state.openItem (.signal detail) occurrence)
  /-- A catch Event's Conditional item, as `openTimer`. -/
  openConditional : ∀ state (detail : ConditionalWaitDetail) occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (program.element? occurrence.element).bind (·.start?) = none → occurrence.role = .element →
    Laws.State.Declares program .wait occurrence.element → inv (state.openItem (.conditional detail) occurrence)
  /-- A Timer subscription opened in a scope occurrence that stands, hanging, if at all, on a begun occurrence there whose
  element declares it (`Laws.State.HangsOn`), on a boundary or a catching element without an envelope (`Laws.IL.Reservable`), repeating only where a Timer may
  (`Laws.State.Repeatable`), anchored there (`Laws.Flow.Anchored`), an Event Sub-Process's start among the children the scope
  occurrence declares (`Laws.State.StartsUnder`, where `Feature.Subscriptions.openStarts` finds it). -/
  subscribeTimer : ∀ state (detail : TimerDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope ∧ Laws.State.HangsOn program site occurrence.element element) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    (detail.recurrence.isSome = true → Laws.State.Repeatable program element) →
    Laws.Flow.Anchored inv program state element scope → (site = .start →
      ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id) →
    inv (state.openSubscription (.timer detail) element scope site).1
  /-- A Message subscription, as `subscribeTimer`. -/
  subscribeMessage : ∀ state (detail : MessageWaitDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope ∧ Laws.State.HangsOn program site occurrence.element element) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored inv program state element scope → (site = .start →
      ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id) →
    inv (state.openSubscription (.message detail) element scope site).1
  /-- A Signal subscription, as `subscribeTimer`, never at a catch Event's own wait, which `openSignal` opens for its begun
  occurrence (`Laws.State.Worked`). -/
  subscribeSignal : ∀ state (detail : SignalWaitDetail) element scope site, inv state → site.role = .element → site ≠ .wait →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope ∧ Laws.State.HangsOn program site occurrence.element element) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored inv program state element scope → (site = .start →
      ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id) →
    inv (state.openSubscription (.signal detail) element scope site).1
  /-- A Conditional subscription, as `subscribeTimer`. -/
  subscribeConditional : ∀ state (detail : ConditionalWaitDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope ∧ Laws.State.HangsOn program site occurrence.element element) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored inv program state element scope → (site = .start →
      ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id) →
    inv (state.openSubscription (.conditional detail) element scope site).1
  /-- A cycle Timer's first failure (`Feature.Subscriptions.setJobRetries`): its next occurrence armed beside it, at its
  own site, which says where a repeating Timer stands (`Laws.State.ItemsSited`), then the failed Timer rekinded. -/
  follow : ∀ state item (next failed : TimerDetail), inv state → item ∈ itemList state.openItems →
    (∃ timer, item.kind.view.timer = some timer ∧ timer.recurrence.isSome = true) →
    inv ((state.openSubscription (.timer next) item.element item.scope item.site).1.rekindItem item.id
      (.timer failed))
  /-- Opening a subscription keeps the scope occurrences, every occurrence and the instance entries. -/
  subscribed : ∀ state kind element scope site, inv state →
    (state.openSubscription kind element scope site).1.scopes = state.scopes ∧
      (∀ occurrence ∈ state.occurrences,
        occurrence ∈ (state.openSubscription kind element scope site).1.occurrences) ∧
      (state.openSubscription kind element scope site).1.slots.instances = state.slots.instances
  /-- A fired item closed, then what it waited on completed, by flows its element lists; an Event-Based Gateway's arm
  disarms and completes its Gateway first, an interrupting boundary withdraws and cancels its host first, a cycle Timer
  reopens first. -/
  closeComplete : ∀ state item leave writes, inv state → item ∈ itemList state.openItems → item.site ≠ .staged →
    (∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) →
    inv ((state.closeItem item.id).signal (.complete item.id.occurrence leave writes .outward))
  gatewayComplete : ∀ state item gateway leave writes, inv state → item ∈ itemList state.openItems →
    item.attachedTo = some gateway →
    (∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) →
    inv ((((state.closeItem item.id).disarm gateway).signal
      (.complete gateway (.flows []) (.values []) .outward)).signal (.complete item.id.occurrence leave writes .outward))
  interruptComplete : ∀ state item host leave writes, inv state → item ∈ itemList state.openItems → item.site ≠ .staged →
    (∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) →
    inv (((((state.closeItem item.id).withdrawOccurrence host).withdrawHeldOf host).signal (.cancel host)).signal
      (.complete item.id.occurrence leave writes .outward))
  reopenComplete : ∀ state item detail leave writes, inv state → item ∈ itemList state.openItems →
    item.kind.view.timer.isSome = true → item.site.role = .element → Laws.IL.Reservable program item.element → Laws.State.Repeatable program item.element → (∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) →
    inv (((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1.signal (.complete item.id.occurrence leave writes .outward))
  /-- A fresh occurrence of the item's boundary in the item's scope occurrence, of a subscription that stays open,
  leaving by flows the boundary lists. -/
  occur : ∀ state item element leave writes, inv state → item ∈ itemList state.openItems → Laws.IL.BoundaryOf program element →
    element = item.element →
    (∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) →
    inv (state.signal (.occur element item.scope leave writes .outward []))
  /-- A start Event's item closed, then its Event Sub-Process, the start's parent (`Laws.Flow.Linked`), begun with the
  item's reservation; an interrupting start withdraws the boundaries of the Sub-Process it interrupts and the items of
  its scope occurrence first (CIB-INT-0044), a cycle Timer reopens first. -/
  insideBegin : ∀ state item element writes locals, inv state → item ∈ itemList state.openItems →
    item.site = .start → ((program.element? item.element).bind (·.start?)).isSome = true → Laws.Flow.Linked program item.element element →
    inv (((((state.closeItem item.id).withdrawHost item.scope).withdrawInside item.scope).withdrawHeld item.scope).signal
      (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence, locals }))
  /-- An interrupting start that stands its `asyncBefore` as a job (R-37), as `insideBegin`, its Event Sub-Process begun
  with no reservation: the start's goes with the scope occurrence the begin clears, as it lies there. -/
  insideStand : ∀ state item element writes locals, inv state → item ∈ itemList state.openItems →
    item.site = .start → Laws.Flow.Linked program item.element element →
    inv (((((state.closeItem item.id).withdrawHost item.scope).withdrawInside item.scope).withdrawHeld item.scope).signal
      (.begin { element, scope := item.scope, writes, locals }))
  closeBegin : ∀ state item element writes locals, inv state → item ∈ itemList state.openItems →
    item.site = .start → ((program.element? item.element).bind (·.start?)).isSome = true → Laws.Flow.Linked program item.element element →
    inv ((state.closeItem item.id).signal (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence, locals }))
  reopenBegin : ∀ state item detail element writes locals, inv state → item ∈ itemList state.openItems →
    item.kind.view.timer.isSome = true → item.site = .start → ((program.element? item.element).bind (·.start?)).isSome = true →
    Laws.IL.Reservable program item.element →
    Laws.State.Repeatable program item.element → Laws.Flow.Linked program item.element element →
    inv (((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1.signal (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence, locals }))
  /-- An Event Sub-Process, the start's parent, begun without a reservation in the item's scope occurrence, with the
  values a Message delivery set on its triggered scope (`BeginRequest.locals`). -/
  bareBegin : ∀ state item element writes locals, inv state → item ∈ itemList state.openItems →
    Laws.Flow.Linked program item.element element →
    inv (state.signal (.begin { element, scope := item.scope, writes, locals }))
  /-- An instance's job closed and its staged reservation begun where it stands (R-01), as the input's first work. -/
  jobRelease : ∀ state item (held : Occurrence), inv state → item ∈ itemList state.openItems → item.site = .staged →
    held ∈ state.occurrences → held.id = item.id.occurrence → Laws.State.InputStart state →
    inv ((state.closeItem item.id).signal (.begin
      { element := item.element, scope := item.scope, continuation := held.continuation, reserved := some held.id }))
  /-- A job whose run begins its element ran at its site (`Feature.Subscriptions.fireJob`): its item closed, its anchor
  completed by no flow, and its element begun afresh in the item's scope occurrence, arriving by the flow the job names,
  if any, which ends there. -/
  jobBegin : ∀ state item incoming, inv state → item ∈ itemList state.openItems → item.site = .job →
    (∀ flow, incoming = some flow → program.target? flow = some item.element) →
    inv (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
      (.begin { element := item.element, scope := item.scope, incoming }))
  /-- A Compensation Event Sub-Process's job (R-07) ran at its site (`Feature.Subscriptions.fireJob`): its item closed, its
  anchor completed by no flow, and the handler begun afresh in the item's context, published in the run's scope
  occurrence, whose child key that context has, or in one that stands (`Laws.State.publishedIn_from`). -/
  jobHandler : ∀ state item run home, inv state → item ∈ itemList state.openItems → item.site = .job →
    item.scope.parent? = some run → (home = run ∨ state.stands home = true) →
    inv (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
      (.begin { element := item.element, scope := item.scope, continuation := .compensation home }))
  /-- A marked boundary's job ran (R-37, `Feature.Subscriptions.fireJob`): its item closed, its anchor completed by no flow,
  and a fresh occurrence of the boundary in the item's scope occurrence, leaving by the boundary's flows. -/
  jobOccur : ∀ state item (host : Element) (boundary : Boundary), inv state → item ∈ itemList state.openItems →
    item.site = .job → program.boundary? item.element = some (host, boundary) →
    inv ((((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
      (.occur item.element item.scope (.flows boundary.outgoing) [] .outward [])))
  /-- A marked interrupting boundary's firing (R-37, `Feature.Subscriptions.standBoundary`): its host's items and
  subscriptions withdrawn, the fired item with them, and its host's cancellation queued. -/
  withdrawCancel : ∀ state host, inv state →
    inv (((state.withdrawOccurrence host).withdrawHeldOf host).signal (.cancel host))
  /-- A marked non-interrupting Timer boundary's firing (R-37, `Feature.Subscriptions.standBoundary`): its item closed and
  its reservation, which no begin takes since the job's run begins the boundary afresh, cancelled. -/
  closeCancel : ∀ state item, inv state → item ∈ itemList state.openItems →
    inv ((state.closeItem item.id).signal (.cancel item.id.occurrence))
  /-- `closeCancel` of a cycle Timer, reopened first, as `reopenComplete`. -/
  reopenCancel : ∀ state item detail, inv state → item ∈ itemList state.openItems →
    item.kind.view.timer.isSome = true → item.site.role = .element → Laws.IL.Reservable program item.element →
    Laws.State.Repeatable program item.element →
    inv (((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1.signal
      (.cancel item.id.occurrence))
  /-- A marked non-interrupting Timer start's firing (R-37, `Feature.Subscriptions.fireEventStart`): `closeCancel`, then its
  Event Sub-Process, the start's parent (`Laws.Flow.Linked`), begun without a reservation. -/
  closeCancelBegin : ∀ state item element writes locals, inv state → item ∈ itemList state.openItems → item.site = .start →
    Laws.Flow.Linked program item.element element →
    inv (((state.closeItem item.id).signal (.cancel item.id.occurrence)).signal (.begin { element, scope := item.scope, writes, locals }))
  /-- `closeCancelBegin` of a cycle Timer, reopened first, as `reopenBegin`. -/
  reopenCancelBegin : ∀ state item detail element writes locals, inv state → item ∈ itemList state.openItems →
    item.kind.view.timer.isSome = true → item.site = .start → Laws.IL.Reservable program item.element →
    Laws.State.Repeatable program item.element → Laws.Flow.Linked program item.element element →
    inv ((((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1.signal
      (.cancel item.id.occurrence)).signal (.begin { element, scope := item.scope, writes, locals }))
  /-- A marked boundary's values, written outward from its item's scope occurrence (R-37). -/
  write : ∀ state scope values writer, inv state → inv (state.signal (.write scope values writer))
  /-- A Signal thrown with `camunda:async` at an open Signal item (R-35, `Feature.Subscriptions.scheduleDelivery`): a
  delivery job on the item's element's job counter in its scope occurrence, hanging on a begun occurrence there. -/
  schedule : ∀ state item (held : Occurrence) (detail : JobDetail), inv state → item ∈ itemList state.openItems →
    detail.phase = .delivery → held ∈ state.occurrences → held.begun = true → held.scope = item.scope →
    inv (state.openSubscription (.job detail) item.element item.scope (.delivery held.id)).1
  /-- A delivery job ran (R-35, `Feature.Subscriptions.fireDelivery`): its item closed, its anchor completed by no flow,
  and the open Signal item it delivers to fired by a broadcast with no variables. -/
  deliver : ∀ state item host (target : OpenItem) address, inv state → item ∈ itemList state.openItems →
    item.site = .delivery host → target ∈ itemList state.openItems → target.kind.view.signal.isSome = true →
    inv (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
      (.fire target.id (.signal { trigger := .signal address .broadcast })))

/-- At an arm a delivery's values write nothing; at a catch's own wait they are its frame write. -/
theorem catchTargets_arm {ctx : Ctx} {gateway : OccurrenceId} {item : OpenItem} {fired : Fired} {state after : State}
    (ran : Feature.Subscriptions.catchTargets ctx (some gateway) item fired state = .ok after) : after = state := by
  unfold Feature.Subscriptions.catchTargets at ran
  dsimp only at ran
  split at ran
  · exact (Except.ok.inj ran).symm
  · cases ran

/-- A boundary's delivery values leave the state as it was or queue one write. -/
theorem boundaryTargets_ok {ctx : Ctx} {boundary : Boundary} {host : OccurrenceId} {item : OpenItem} {fired : Fired}
    {state after : State} (ran : Feature.Subscriptions.boundaryTargets ctx boundary host item fired state = .ok after) :
    after = state ∨ ∃ scope values writer, after = state.signal (.write scope values writer) := by
  unfold Feature.Subscriptions.boundaryTargets at ran
  dsimp only at ran
  split at ran
  · split at ran
    · exact .inl (Except.ok.inj ran).symm
    · exact (Laws.Hooks.frameWrite_ok ran).imp_right fun ⟨frame, writer, same⟩ => ⟨frame, _, writer, same⟩
  · split at ran
    · exact .inr ⟨_, _, _, (Except.ok.inj ran).symm⟩
    · cases ran

/-- A boundary's delivery values keep the scope map. -/
theorem boundaryTargets_scopeMap {ctx : Ctx} {boundary : Boundary} {host : OccurrenceId} {item : OpenItem}
    {fired : Fired} {state after : State}
    (ran : Feature.Subscriptions.boundaryTargets ctx boundary host item fired state = .ok after) :
    after.scopeMap = state.scopeMap := by
  rcases boundaryTargets_ok ran with rfl | ⟨_, _, _, rfl⟩
  · rfl
  · rw [Laws.State.signal_eq]

/-- A boundary's delivery values keep `inv` and the open items. -/
theorem boundaryTargets_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {boundary : Boundary}
    {host : OccurrenceId} {item : OpenItem} {fired : Fired} {state after : State} (holds : inv state)
    (ran : Feature.Subscriptions.boundaryTargets ctx boundary host item fired state = .ok after) :
    inv after ∧ after.openItems = state.openItems := by
  rcases boundaryTargets_ok ran with rfl | ⟨_, _, _, rfl⟩
  · exact ⟨holds, rfl⟩
  · exact ⟨ops.write _ _ _ _ holds, by rw [Laws.State.signal_eq]⟩

/-- An Event Sub-Process start's delivery values keep `inv` and the open items. -/
theorem eventStartTargets_ok {ctx : Ctx} {eventSubProcess : ElementId} {item : OpenItem} {fired : Fired}
    {state after : State} (ran : Feature.Subscriptions.eventStartTargets ctx eventSubProcess item fired state = .ok after) :
    after = state ∨ ∃ scope values writer, after = state.signal (.write scope values writer) := by
  unfold Feature.Subscriptions.eventStartTargets at ran
  dsimp only at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  · exact .inr ⟨_, _, _, (Except.ok.inj ran).symm⟩

theorem eventStartTargets_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx}
    {eventSubProcess : ElementId} {item : OpenItem} {fired : Fired} {state after : State} (holds : inv state)
    (ran : Feature.Subscriptions.eventStartTargets ctx eventSubProcess item fired state = .ok after) :
    inv after ∧ after.openItems = state.openItems := by
  rcases eventStartTargets_ok ran with rfl | ⟨_, _, _, rfl⟩
  · exact ⟨holds, rfl⟩
  · exact ⟨ops.write _ _ _ _ holds, by rw [Laws.State.signal_eq]⟩

theorem catchTargets_wait {ctx : Ctx} {item : OpenItem} {fired : Fired} {state after : State}
    (ran : Feature.Subscriptions.catchTargets ctx none item fired state = .ok after) :
    ∃ values, ctx.frameWrite item.id.occurrence values state = .ok after := by
  unfold Feature.Subscriptions.catchTargets at ran
  exact ⟨_, ran⟩

/-- `Hooks.leave` keeps `inv` and is the completing occurrence's disarming. -/
theorem leave_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {occurrence : Occurrence}
    {state after : State} (holds : inv state) (ran : Feature.Subscriptions.leave ctx occurrence state = .ok after) :
    inv after ∧ after = state.disarm occurrence.id := by
  unfold Feature.Subscriptions.leave at ran
  cases ran
  exact ⟨ops.disarm _ _ holds, rfl⟩

/-- What `Hooks.leave` writes (KD2′): the leaving occurrence's disarming. -/
def leaveWrites : List Laws.State.Part := Laws.State.Writes.disarm

theorem leave_keptOutside {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Feature.Subscriptions.leave ctx occurrence state = .ok after) : Laws.State.KeptOutside leaveWrites state after := by
  unfold Feature.Subscriptions.leave at ran
  cases ran
  exact Laws.State.disarm_keptOutside state occurrence.id

/-- An item `Conditions.fireAll` fires stands open under its key as a Conditional (`SubscriptionsOps.fire`). -/
def Fireable (state : State) (item : OpenItem) : Prop :=
  ∃ stored ∈ itemList state.openItems, stored.id = item.id ∧ stored.kind.view.conditional.isSome = true

/-- A stored Conditional item, or one fired by its key, is fireable. -/
theorem Stored.fireable {state : State} {item other : OpenItem} (stored : Stored state item)
    (conditional : item.kind.view.conditional.isSome = true) (same : item.id = other.id) : Fireable state other :=
  let ⟨found, member, named, waits⟩ := stored conditional
  ⟨found, member, named.trans same, waits⟩

theorem Stored.recordDropped {state : State} {item : OpenItem} (stored : Stored state item) (facts : List DroppedFact) :
    Stored (state.recordDropped facts) item := by
  rw [Laws.State.recordDropped_eq]
  exact stored

theorem fireAll_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) (write : Option WriteEvent) :
    ∀ (items : List OpenItem) (state : State), inv state → (∀ item ∈ items, Fireable state item) →
      inv (Feature.Subscriptions.fireAll write items state)
  | [], _, holds, _ => holds
  | item :: rest, state, holds, fireable => by
    unfold Feature.Subscriptions.fireAll
    refine fireAll_keeps ops write rest _ (ops.fire _ _ _ holds (fireable item List.mem_cons_self)) fun other inside => ?_
    dsimp only
    rw [Fireable, Laws.State.signal_eq]
    exact fireable other (List.mem_cons_of_mem _ inside)

/-- A fold keeps what each of its steps keeps. -/
theorem foldl_inv {α β : Type} {P : α → Prop} {f : α → β → α} :
    ∀ (entries : List β), (∀ a b, b ∈ entries → P a → P (f a b)) → ∀ a, P a → P (entries.foldl f a)
  | [], _, _, held => held
  | b :: rest, step, a, held =>
    foldl_inv rest (fun a' b' member => step a' b' (List.mem_cons_of_mem _ member)) _ (step a b List.mem_cons_self held)

/-- What a contest's walk fires is one of its members, by key: a pending firing fires only a live member's key. -/
theorem walk_keys {ctx : Ctx} {withdraws : OpenItem → OpenItem → Bool} {pending contest firings : List OpenItem}
    (ran : Feature.Subscriptions.walk ctx withdraws pending contest = .ok firings) :
    ∀ x ∈ firings, ∃ y ∈ contest, y.id = x.id := by
  let P : List OpenItem × List OpenItem → Prop := fun progress =>
    (∀ a ∈ progress.1, a ∈ contest) ∧ ∀ x ∈ progress.2, ∃ y ∈ contest, y.id = x.id
  have fire : ∀ (progress : List OpenItem × List OpenItem) (member : OpenItem), P progress →
      (∃ y ∈ contest, y.id = member.id) →
      P (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) :=
    fun progress member held named => ⟨fun a inside => held.1 a (List.mem_filter.mp inside).1, fun x inside => by
      rcases List.mem_append.mp inside with old | new
      · exact held.2 x old
      · rw [List.mem_singleton.mp new]; exact named⟩
  unfold Feature.Subscriptions.walk at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  · rename_i result folded
    obtain ⟨live, fired⟩ := result
    have first : P (pending.foldl (fun progress member =>
        if progress.1.any (·.id == member.id) then
          (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member])
        else progress) (contest, [])) := by
      refine foldl_inv _ (fun progress member _ held => ?_) _ ⟨fun _ inside => inside, by simp⟩
      split
      · rename_i any
        obtain ⟨y, inside, same⟩ := List.any_eq_true.mp any
        exact fire progress member held ⟨y, held.1 y inside, beq_iff_eq.mp same⟩
      · exact held
    have after := foldlM_holds (holds := P) _ (fun progress choice next _ held stepped => by
        split at stepped
        · cases stepped
        · cases stepped
          exact foldl_inv _ (fun current member inside now => fire current member now
            ⟨member, held.1 member (List.mem_filter.mp inside).1, rfl⟩) _ held) _ _ first folded
    split at ran
    · cases ran
      exact after.2
    · cases ran

/-- A contest grows only by fired items. -/
theorem contestOf_sub {linked : OpenItem → OpenItem → Bool} {fired : List OpenItem} :
    ∀ (fuel : Nat) (members : List OpenItem), (∀ m ∈ members, m ∈ fired) →
      ∀ x ∈ Feature.Subscriptions.contestOf linked fired fuel members, x ∈ fired
  | 0, _, held => by unfold Feature.Subscriptions.contestOf; exact held
  | fuel + 1, members, held => by
    unfold Feature.Subscriptions.contestOf
    dsimp only
    split
    · exact held
    · exact contestOf_sub fuel _ fun m inside => (List.mem_filter.mp inside).1

/-- Of one evaluation's firings each fires or is overtaken by one that does, and nothing else fires. -/
theorem settleOvertaken_settles (ctx : Ctx) (state : State) (firings : List OpenItem) :
    (∀ item ∈ (Feature.Subscriptions.settleOvertaken ctx state firings).1, item ∈ firings) ∧
      ∀ item ∈ firings, item ∈ (Feature.Subscriptions.settleOvertaken ctx state firings).1 ∨
        ∃ later ∈ (Feature.Subscriptions.settleOvertaken ctx state firings).1,
          Feature.Subscriptions.interruptsAround ctx state later item = true := by
  unfold Feature.Subscriptions.settleOvertaken
  split
  · exact ⟨fun _ inside => inside, fun _ inside => .inl inside⟩
  · induction firings with
    | nil => exact ⟨fun _ inside => inside, fun _ inside => .inl inside⟩
    | cons item rest ih =>
      rw [List.foldr_cons]
      generalize List.foldr _ _ rest = settled at ih ⊢
      obtain ⟨fires, dropped⟩ := settled
      dsimp only at ih ⊢
      split
      · rename_i fact found
        obtain ⟨later, first, -⟩ := Option.bind_eq_some_iff.mp (by simpa only [bind] using found)
        refine ⟨fun other inside => List.mem_cons_of_mem _ (ih.1 other inside), fun other inside => ?_⟩
        rcases List.mem_cons.mp inside with rfl | below
        · exact .inr ⟨later, List.mem_of_find?_eq_some first,
            List.find?_some (p := (Feature.Subscriptions.interruptsAround ctx state · other)) first⟩
        · exact ih.2 other below
      · refine ⟨fun other inside => ?_, fun other inside => ?_⟩
        · rcases List.mem_cons.mp inside with rfl | below
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.1 other below)
        · rcases List.mem_cons.mp inside with rfl | below
          · exact .inl List.mem_cons_self
          · rcases ih.2 other below with fires | ⟨later, member, around⟩
            · exact .inl (List.mem_cons_of_mem _ fires)
            · exact .inr ⟨later, List.mem_cons_of_mem _ member, around⟩

/-- What an evaluation's contests resolve to fires, by key, items it found true: a pending firing only a live member's
key (`walk_keys`). -/
theorem resolveContests_keys {ctx : Ctx} {state : State} {earlier fired firings : List OpenItem} {dropped : List DroppedFact}
    (ran : Feature.Subscriptions.resolveContests ctx state earlier fired = .ok (firings, dropped)) :
    ∀ x ∈ firings, ∃ y ∈ fired, y.id = x.id := by
  unfold Feature.Subscriptions.resolveContests at ran
  dsimp only at ran
  obtain ⟨⟨found, handled⟩, folded, ran⟩ := ok_bind ran
  have kept : ∀ x ∈ found, ∃ y ∈ fired, y.id = x.id := by
    refine (foldlM_holds (holds := fun pair : List OpenItem × List ItemKey => ∀ x ∈ pair.1, ∃ y ∈ fired, y.id = x.id) _
      (fun pair item next inside held stepped => ?_) _ _ (by simp) folded)
    have source := (List.mem_filter.mp inside).1
    obtain ⟨firings', handled'⟩ := pair
    dsimp only at stepped
    split at stepped
    · cases stepped
      exact held
    · split at stepped
      · rename_i only contested
        cases stepped
        intro x member
        rcases List.mem_append.mp member with old | new
        · exact held x old
        · rw [List.mem_singleton.mp new]
          have := contestOf_sub _ [item] (fun m same => by rw [List.mem_singleton.mp same]; exact inside) only
            (by rw [contested]; exact List.mem_singleton_self _)
          exact ⟨only, (List.mem_filter.mp this).1, rfl⟩
      · obtain ⟨walked, walking, stepped⟩ := ok_bind stepped
        cases stepped
        intro x member
        rcases List.mem_append.mp member with old | new
        · exact held x old
        · obtain ⟨y, contestant, same⟩ := walk_keys walking x new
          have := contestOf_sub _ [item] (fun m same => by rw [List.mem_singleton.mp same]; exact inside) y contestant
          exact ⟨y, (List.mem_filter.mp this).1, same⟩
  split at ran
  · cases ran
    exact kept
  · split at ran
    · cases ran
    · cases ran
      exact fun x inside => kept x ((settleOvertaken_settles ctx state found).1 x inside)

/-- An evaluation keeps every item stored. -/
theorem evaluateItem_stored {ctx : Ctx} {evaluated : OpenItem} {trigger : ConditionTrigger} {state after : State}
    {fires : Bool} (ran : Feature.Subscriptions.evaluateItem ctx evaluated trigger state = .ok (after, fires)) {item : OpenItem}
    (stored : Stored state item) : Stored after item := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact stored
    | exact stored.rekind

/-- An evaluation fires only a Conditional item. -/
theorem evaluateItem_fires {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {state after : State}
    (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, true)) :
    item.kind.view.conditional.isSome = true := by
  unfold Feature.Subscriptions.evaluateItem at ran
  cases found : item.kind.view.conditional with
  | none => simp [found] at ran
  | some _ => rfl

/-- An evaluated Conditional item records at most its last value. -/
theorem evaluateItem_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {item : OpenItem}
    {trigger : ConditionTrigger} {state after : State} {fires : Bool} (holds : inv state) (stored : Stored state item)
    (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires)) : inv after := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  cases found : item.kind.view.conditional with
  | none =>
    simp only [found] at ran
    cases ran
    exact holds
  | some detail =>
    simp only [found] at ran
    repeat' split at ran
    all_goals cases ran
    all_goals first
      | exact holds
      | exact ops.rekindConditional _ _ _ holds (stored (by rw [found]; rfl))

/-- `Hooks.setJobRetries` keeps `inv`: the job or Timer item stays what it is, which waits for its trigger, and a cycle
Timer's next occurrence is armed on its boundary or start Event. -/
theorem setJobRetries_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {item : OpenItem}
    {retries : Nat} {failed : Option FailedRun} {state after : State} (holds : inv state)
    (member : item ∈ itemList state.openItems)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries failed state = .ok after) : inv after := by
  unfold Feature.Subscriptions.setJobRetries at ran
  split at ran
  · rename_i job found
    cases ran
    exact ops.rekindJob _ _ _ holds member ⟨job, found, rfl⟩
  · dsimp only at ran
    split at ran
    · rename_i timer _ found _ _
      cases ran
      exact ops.rekindTimer _ _ _ holds member ⟨timer, found, rfl⟩
    · rename_i timer _ found _ _ follows
      cases ran
      exact ops.follow _ _ _ _ holds member ⟨timer, found, Laws.State.followUp_recurs follows⟩
  · cases ran

/-! ## A failed job's incident (R1)

A failed job's incident is read from its job item (`JobDetail.incidentOpen`), so its lifecycle is a function of that
item before and after an input: it opens where the item's retries fall to none, resolves where they rise above none,
and is deleted with the item. Every input that changes a job's retries does so through `Hooks.setJobRetries`, a failed
run (`Step.jobFailure`) and an incident's retry (`Step.command`) alike; a firing without retries runs nothing. -/

/-- What `Hooks.setJobRetries` leaves of a job: the same job with `retries` left, due when a retry cycle moved it, whose
incident is open exactly at none, the generation counting up exactly where it opens, and nothing holding it open, and the failure of the last run that failed. -/
theorem setJobRetries_incident {ctx : Ctx} {item : OpenItem} {job : JobDetail} {retries : Nat} {failed : Option FailedRun}
    {state after : State} (waits : item.kind.view.job = some job)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries failed state = .ok after) :
    ∃ next : JobDetail, after = state.rekindItem item.id (.job next) ∧ next.phase = job.phase ∧
      next.dueMs = (failed.bind (·.dueMs)).getD job.dueMs ∧
      next.retries = some retries ∧ next.incidentOpen = (retries == 0) ∧
      next.failures = (if retries == 0 && job.retries != some 0 then job.failures + 1 else job.failures) ∧
      next.lastFailure = ((failed.map (·.failure)) <|> job.lastFailure) := by
  unfold Feature.Subscriptions.setJobRetries at ran
  rw [waits] at ran
  cases ran
  exact ⟨_, rfl, rfl, rfl, rfl, by simp [Laws.State.incidentOpen_eq], rfl, rfl⟩

/-- What `Hooks.setJobRetries` leaves of a Timer: the same Timer at its deadline, or where a retry cycle moved it, with
`retries` left, whose incident is open exactly at none, the generation counting up exactly where it opens; beside it,
only a cycle Timer's first failure arms an item, its next occurrence (`TimerDetail.followUp`), as CIB's `RepeatingFailedJobListener` does. -/
theorem setJobRetries_timer {ctx : Ctx} {item : OpenItem} {timer : TimerDetail} {retries : Nat}
    {failed : Option FailedRun} {state after : State}
    (unjobbed : item.kind.view.job = none) (waits : item.kind.view.timer = some timer)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries failed state = .ok after) :
    ∃ (next : TimerDetail) (armed : State), after = armed.rekindItem item.id (.timer next) ∧
      next.deadlineMs = (failed.bind (·.dueMs)).getD timer.deadlineMs ∧ next.recurrence = timer.recurrence ∧ next.retries = some retries ∧
      next.incidentOpen = (retries == 0) ∧
      next.failures = (if retries == 0 && timer.retries != some 0 then timer.failures + 1 else timer.failures) ∧
      next.lastFailure = ((failed.map (·.failure)) <|> timer.lastFailure) ∧
      (armed = state ∨ ∃ following, timer.followUp = some following ∧
        armed = (state.openSubscription (.timer following) item.element item.scope item.site).1) := by
  unfold Feature.Subscriptions.setJobRetries at ran
  rw [unjobbed, waits] at ran
  dsimp only at ran
  split at ran
  · cases ran
    exact ⟨_, _, rfl, rfl, rfl, rfl, by simp [Laws.State.timerIncidentOpen_eq], rfl, rfl, .inl rfl⟩
  · rename_i _ following
    cases ran
    exact ⟨_, _, rfl, rfl, rfl, rfl, by simp [Laws.State.timerIncidentOpen_eq], rfl, rfl, .inr ⟨_, following, rfl⟩⟩

/-- A firing of a job or a Timer without retries is rejected and runs nothing (R3, CIB-LIM-0133). -/
theorem trigger_withoutRetries {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {item : OpenItem}
    {fired : Fired} {state : State} (none_left : Feature.Subscriptions.retriesExhausted item.kind.view = true) :
    Feature.Subscriptions.trigger hooks ctx item fired state = .error (.rejected "job-retries-exhausted") := by
  unfold Feature.Subscriptions.trigger
  simp [none_left]

/-- A Timer whose incident is open is out of retries, as a job without retries is. -/
theorem retriesExhausted_timer {detail : TimerDetail} (open_ : detail.incidentOpen = true) :
    Feature.Subscriptions.retriesExhausted (OpenKind.timer detail).view = true := by
  unfold Feature.Subscriptions.retriesExhausted
  simp [(Laws.State.timer_incident_unfired open_).2.2, open_]

/-- A Timer's detail repeats only under an arming that repeats (`Arming.repeats`). -/
theorem timerDetail_repeats {ctx : Ctx} {arming : Feature.Subscriptions.Arming} {trigger : TimerTrigger}
    {detail : TimerDetail} (ran : Feature.Subscriptions.timerDetail ctx arming trigger = .ok detail)
    (recurs : detail.recurrence.isSome = true) : arming.repeats = true := by
  unfold Feature.Subscriptions.timerDetail at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | assumption | simp at recurs

/-- The item a catch Event's subscription opens for a begun occurrence keeps `inv`, through its own kind's field; a
Timer repeats only where its arming does. -/
theorem waitKind_openItem {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx}
    {arming : Feature.Subscriptions.Arming} {subscription : Subscription} {kind : OpenKind} {state : State}
    {occurrence : Occurrence} (ran : Feature.Subscriptions.waitKind ctx arming subscription = .ok (some kind))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unstarted : (program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (reservable : Laws.IL.Reservable program occurrence.element) (caught : Laws.State.Declares program .wait occurrence.element)
    (repeating : arming.repeats = true → Laws.State.Repeatable program occurrence.element) :
    inv (state.openItem kind occurrence) := by
  unfold Feature.Subscriptions.waitKind at ran
  split at ran
  · cases detail : Feature.Subscriptions.timerDetail ctx arming ‹_› <;>
      simp only [detail, Functor.map, Except.map, Function.comp, Except.ok.injEq, Option.some.injEq, reduceCtorEq] at ran
    exact ran ▸ ops.openTimer _ _ _ holds member begun unstarted role reservable caught fun recurs =>
      repeating (timerDetail_repeats detail recurs)
  · obtain ⟨_, _, ran⟩ := ok_bind ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ‹throw _ = _›
    · cases ran
      exact ops.openMessage _ _ _ holds member begun unstarted role reservable caught
  · obtain ⟨_, _, ran⟩ := ok_bind ran
    cases ran
    exact ops.openSignal _ _ _ holds member begun unstarted role reservable caught
  · cases ran
    exact ops.openConditional _ _ _ holds member begun unstarted role caught
  all_goals cases ran

/-- The subscription a subscription opens keeps `inv`, through its own kind's field, as `waitKind_openItem`. -/
theorem waitKind_subscribe {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx}
    {arming : Feature.Subscriptions.Arming} {subscription : Subscription} {kind : OpenKind} {state : State}
    {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite}
    (ran : Feature.Subscriptions.waitKind ctx arming subscription = .ok (some kind)) (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (hangs : ∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope ∧ Laws.State.HangsOn program site occurrence.element element) (reservable : Laws.IL.Reservable program element)
    (declared : Laws.State.Declares program site element)
    (repeating : arming.repeats = true → Laws.State.Repeatable program element)
    (anchored : Laws.Flow.Anchored inv program state element scope) (subscribed : site.role = .element)
    (unwaited : site ≠ .wait)
    (placed : site = .start → ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id) :
    inv (state.openSubscription kind element scope site).1 := by
  unfold Feature.Subscriptions.waitKind at ran
  split at ran
  · cases detail : Feature.Subscriptions.timerDetail ctx arming ‹_› <;>
      simp only [detail, Functor.map, Except.map, Function.comp, Except.ok.injEq, Option.some.injEq, reduceCtorEq] at ran
    exact ran ▸ ops.subscribeTimer _ _ _ _ _ holds subscribed stands hangs reservable declared
      (fun recurs => repeating (timerDetail_repeats detail recurs)) anchored placed
  · obtain ⟨_, _, ran⟩ := ok_bind ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ‹throw _ = _›
    · cases ran
      exact ops.subscribeMessage _ _ _ _ _ holds subscribed stands hangs reservable declared anchored placed
  · obtain ⟨_, _, ran⟩ := ok_bind ran
    cases ran
    exact ops.subscribeSignal _ _ _ _ _ holds subscribed unwaited stands hangs reservable declared anchored placed
  · cases ran
    exact ops.subscribeConditional _ _ _ _ _ holds subscribed stands hangs reservable declared anchored placed
  all_goals cases ran

/-- `Hooks.openCatch` keeps `inv` for a begun occurrence that stands, of a catching element without an envelope, which
stands after it in the same scope occurrences. -/
theorem openCatch_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {subscription : Subscription} {occurrence : Occurrence} {state after : State}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unstarted : (ctx.program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (reservable : Laws.IL.Reservable ctx.program occurrence.element)
    (caught : Laws.State.Declares ctx.program .wait occurrence.element)
    (ran : Feature.Subscriptions.openCatch ctx subscription occurrence state = .ok after) :
    inv after ∧ occurrence ∈ after.occurrences ∧ after.scopes = state.scopes := by
  unfold Feature.Subscriptions.openCatch at ran
  obtain ⟨kind?, _, ran⟩ := ok_bind ran
  split at ran
  · cases ran
    refine ⟨waitKind_openItem ops ‹_› holds member begun unstarted role reservable caught
      fun repeated => by simp at repeated, ?_⟩
    rw [Laws.State.openItem_eq, Laws.State.putItem_eq]
    exact ⟨member, rfl⟩
  · cases ran

/-- What an arming keeps beside `inv` while it opens subscriptions: its scope occurrence stands, and its host, if any,
is begun there. -/
def Hosted (scope : ScopeOccurrenceId) (host : Option Occurrence) (state : State) : Prop :=
  (∃ entry ∈ state.scopes, entry.id = scope) ∧
    ∀ occurrence, host = some occurrence → occurrence ∈ state.occurrences ∧ occurrence.begun = true ∧ occurrence.scope = scope

theorem Hosted.congr {scope : ScopeOccurrenceId} {host : Option Occurrence} {state after : State}
    (hosted : Hosted scope host state) (scopes : after.scopes = state.scopes)
    (occurrences : ∀ occurrence ∈ state.occurrences, occurrence ∈ after.occurrences) : Hosted scope host after :=
  ⟨scopes ▸ hosted.1, fun occurrence named =>
    have ⟨present, rest⟩ := hosted.2 occurrence named
    ⟨occurrences occurrence present, rest⟩⟩

/-- An Event Sub-Process's start Event is one of its children. -/
theorem startEvent_child {ctx : Ctx} {eventSubProcess start : ElementId}
    (found : Feature.Subscriptions.startEvent? ctx eventSubProcess = some start) :
    Laws.Flow.Linked ctx.program eventSubProcess start := by
  unfold Feature.Subscriptions.startEvent? at found
  obtain ⟨child, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨header, payload⟩, typed, named⟩ := Option.map_eq_some_iff.mp made
  exact .inr (.inl ⟨child, member, (Laws.Step.start?_bare typed).1 ▸ named⟩)

/-- An Event Sub-Process's start Event is where a repeating Timer may wait. -/
theorem startEvent_repeatable {ctx : Ctx} {eventSubProcess start : ElementId}
    (found : Feature.Subscriptions.startEvent? ctx eventSubProcess = some start) : Laws.State.Repeatable ctx.program start := by
  unfold Feature.Subscriptions.startEvent? at found
  obtain ⟨child, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨header, payload⟩, typed, named⟩ := Option.map_eq_some_iff.mp made
  exact .inr (.inl ⟨child, Laws.IL.mem_children member, (Laws.Step.start?_bare typed).1 ▸ named, by rw [typed]; rfl⟩)

/-- An Event Sub-Process's start Event is a catching element without an envelope. -/
theorem startEvent_reservable {ctx : Ctx} {eventSubProcess start : ElementId}
    (found : Feature.Subscriptions.startEvent? ctx eventSubProcess = some start) : Laws.IL.Reservable ctx.program start := by
  unfold Feature.Subscriptions.startEvent? at found
  obtain ⟨child, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨header, payload⟩, typed, named⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨headed, bare⟩ := Laws.Step.start?_bare typed
  exact .inr ⟨child, Laws.IL.mem_children member, headed ▸ named, bare, .inr (by rw [typed]; rfl)⟩

/-- An Event Sub-Process's start Event is a start of the program whose header names a parent. -/
theorem startEvent_declared {ctx : Ctx} {eventSubProcess start : ElementId}
    (found : Feature.Subscriptions.startEvent? ctx eventSubProcess = some start) :
    Laws.State.Declares ctx.program .start start := by
  unfold Feature.Subscriptions.startEvent? at found
  obtain ⟨child, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨header, payload⟩, typed, named⟩ := Option.map_eq_some_iff.mp made
  have headed := (Laws.Step.start?_bare typed).1
  refine ⟨child, Laws.IL.mem_children member, headed ▸ named, ?_⟩
  rw [typed]
  simp [← headed, Laws.IL.children_parent member]

/-- An Event Sub-Process's start Event lies under it. -/
theorem startEvent_under {ctx : Ctx} {eventSubProcess start : ElementId}
    (found : Feature.Subscriptions.startEvent? ctx eventSubProcess = some start) :
    Laws.State.StartsUnder ctx.program start eventSubProcess := by
  unfold Feature.Subscriptions.startEvent? at found
  obtain ⟨child, member, made⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨header, payload⟩, typed, named⟩ := Option.map_eq_some_iff.mp made
  have headed := (Laws.Step.start?_bare typed).1
  refine ⟨child, Laws.IL.mem_children member, headed ▸ named, ?_⟩
  rw [typed]
  simp [← headed, Laws.IL.children_parent member]

/-! ## An opening inside a begin -/

/-- What an opening inside a begin keeps, subscription by subscription, of the state `start` it began from: `inv`, its
scope occurrence and host (`Hosted`), and the arming's frame, which gives its anchors (`Laws.Flow.Anchored.held`). -/
structure Opening (inv : State → Prop) (scope : ScopeOccurrenceId) (host : Option Occurrence) (start state : State) :
    Prop where
  holds : inv state
  hosted : Hosted scope host state
  frame : ArmFrame start state

/-- What anchored `element` in `scope` when the opening began anchors it at each of its subscriptions. -/
theorem Opening.anchored {inv : State → Prop} {scope : ScopeOccurrenceId} {host : Option Occurrence}
    {start state : State} (kept : Opening inv scope host start state) {element : ElementId}
    (anchors : Laws.State.ScopeGrows start state → (∀ entry ∈ state.scopes, entry ∈ start.scopes) →
      state.slots.instances = start.slots.instances → Laws.Flow.Anchored inv program state element scope) :
    Laws.Flow.Anchored inv program state element scope :=
  anchors kept.frame.grows (fun _ inside => Laws.State.scopes_congr kept.frame.scopeMap ▸ inside)
    (congrArg (·.instances) kept.frame.slots)

/-- `subscribe` of an element anchored where it subscribes keeps the opening. -/
theorem subscribe_opening {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx}
    {arming : Feature.Subscriptions.Arming} {start state after : State} {subscription : Subscription}
    {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite} {host : Option Occurrence}
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (hostOf : site.host? = host.map (·.id))
    (hangs : ∀ occurrence, host = some occurrence → Laws.State.HangsOn program site occurrence.element element) (subscribed : site.role = .element)
    (unwaited : site ≠ .wait) (kept : Opening inv scope host start state) (reservable : Laws.IL.Reservable program element)
    (declared : Laws.State.Declares program site element)
    (repeating : arming.repeats = true → Laws.State.Repeatable program element)
    (anchored : Laws.Flow.Anchored inv program state element scope)
    (placed : site = .start → ∃ child ∈ Laws.State.declaredAt program state scope, Laws.State.StartsUnder program element child.header.id)
    (ran : Feature.Subscriptions.subscribe ctx arming state subscription element scope site = .ok after) :
    Opening inv scope host start after := by
  unfold Feature.Subscriptions.subscribe at ran
  obtain ⟨kind?, waits, ran⟩ := ok_bind ran
  split at ran
  · cases ran
    exact kept
  · rename_i kind
    cases ran
    obtain ⟨entry, present, same⟩ := kept.hosted.1
    have opened := openSubscription_armFrame (issuer _ kept.holds) kind element (List.mem_map.mpr ⟨entry, present, same⟩) site
      fun id hung =>
        have ⟨occurrence, hosts, named⟩ := Option.map_eq_some_iff.mp (hostOf ▸ hung)
        ⟨occurrence, (kept.hosted.2 occurrence hosts).1, named, (kept.hosted.2 occurrence hosts).2.1⟩
    exact ⟨waitKind_subscribe ops waits kept.holds kept.hosted.1 (fun id hung =>
        have ⟨occurrence, hosts, named⟩ := Option.map_eq_some_iff.mp (hostOf ▸ hung)
        have ⟨standing, begun, lies⟩ := kept.hosted.2 occurrence hosts
        ⟨occurrence, standing, named, begun, lies, hangs occurrence hosts⟩) reservable
      declared repeating anchored subscribed unwaited placed, kept.hosted.congr (Laws.State.scopes_congr opened.scopeMap) opened.kept,
      kept.frame.trans opened⟩

/-- The Event Sub-Process starts of a scope occurrence that stands, opened, keep `inv` and an arming's frame: the scope
occurrence anchors them. -/
theorem openStarts_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {scope : ScopeOccurrenceId} {state after : State} (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Subscriptions.openStarts ctx scope state = .ok after) : inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.openStarts at ran
  have opening := foldlM_holds (holds := Opening inv scope none state) _ ?_ _ _ ⟨holds, ⟨stands, fun _ same => by cases same⟩, .refl _⟩ ran
  · exact ⟨opening.holds, opening.frame⟩
  intro current child next inside kept opened
  dsimp only at opened
  split at opened
  · cases opened
    exact kept
  rename_i eventSubProcess subscription interrupting typed
  obtain ⟨⟨header, payload⟩, declared, started⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.mp started
  have named : child.header.id = eventSubProcess := by
    rw [Laws.Step.scope?_header declared]
    exact congrArg Prod.fst same
  unfold Feature.Subscriptions.openStart at opened
  obtain ⟨kind?, _, opened⟩ := ok_bind opened
  split at opened
  · rename_i start _ found _
    exact subscribe_opening ops issuer (by simp) (fun _ same => by cases same) (by simp) (by simp) kept (startEvent_reservable found) (startEvent_declared found)
      (fun _ => startEvent_repeatable found)
      (kept.anchored fun grows scopes instances => Laws.Flow.Anchored.held holds grows scopes
        (fun _ _ held => instances ▸ held) (startEvent_child found)
        (.inl (.inr (.inr (.inl ⟨stands, child, inside, named⟩)))))
      (fun _ => ⟨child, Laws.State.declaredAt_kept kept.frame.scopeMap (congrArg (·.instances) kept.frame.slots)
          (Laws.State.childrenOf_declaredAt state ctx.program scope ▸ inside),
        named ▸ startEvent_under found⟩) opened
  · cases opened
    exact kept
  · cases opened

/-- `Hooks.openRoot` keeps `inv` and an arming's frame for a root that stands. -/
theorem openRoot_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {state after : State}
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = State.root)
    (ran : Feature.Subscriptions.openRoot ctx state = .ok after) : inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.openRoot at ran
  exact openStarts_frame ops issuer holds stands ran

/-- The Event Sub-Process starts of a scope occurrence, opened, keep the scope occurrences and every variable: each
opens a subscription only (`State.openSubscription`). -/
theorem openStarts_stores {ctx : Ctx} {scope : ScopeOccurrenceId} {state after : State}
    (ran : Feature.Subscriptions.openStarts ctx scope state = .ok after) :
    after.scopeMap = state.scopeMap ∧ after.variables = state.variables := by
  unfold Feature.Subscriptions.openStarts at ran
  refine foldlM_holds (holds := fun s => s.scopeMap = state.scopeMap ∧ s.variables = state.variables) _ ?_ _ _
    ⟨rfl, rfl⟩ ran
  intro current child next _ kept opened
  dsimp only at opened
  split at opened
  · cases opened; exact kept
  unfold Feature.Subscriptions.openStart at opened
  obtain ⟨_, _, opened⟩ := ok_bind opened
  split at opened
  · unfold Feature.Subscriptions.subscribe at opened
    obtain ⟨_, _, opened⟩ := ok_bind opened
    split at opened
    · cases opened; exact kept
    · cases opened
      obtain ⟨scopes, variables⟩ := Laws.State.openSubscription_stores current _ _ _ _
      exact ⟨scopes.trans kept.1, variables.trans kept.2⟩
  · cases opened; exact kept
  · cases opened

/-- What a begun occurrence's element attaches to it, opened, keeps `inv` and an arming's frame, the occurrence standing in
a scope occurrence that stands: the occurrence anchors its boundaries, or the catch Events its Gateway's flows reach. -/
theorem openHost_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {host : Occurrence}
    {boundaries : Bool} {state after : State} (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (holds : inv state)
    (member : host ∈ state.occurrences) (begun : host.begun = true) (stands : ∃ entry ∈ state.scopes, entry.id = host.scope)
    (ran : Feature.Subscriptions.openHost ctx host boundaries state = .ok after) : inv after ∧ ArmFrame state after := by
  have start : Opening inv host.scope (some host) state state :=
    ⟨holds, ⟨stands, fun _ same => by cases same; exact ⟨member, begun, rfl⟩⟩, .refl _⟩
  unfold Feature.Subscriptions.openHost at ran
  split at ran
  · cases ran
    exact ⟨holds, .refl _⟩
  split at ran
  · split at ran
    · rename_i payload gated
      obtain ⟨located, locatedIs, typed⟩ := Option.bind_eq_some_iff.mp gated
      unfold Feature.Subscriptions.gatewayArms at ran
      have opening := foldlM_holds (holds := Opening inv host.scope (some host) state) _ ?_ _ _ start ran
      · exact ⟨opening.holds, opening.frame⟩
      intro current flow next inside kept opened
      dsimp only at opened
      split at opened
      · rename_i element subscription arm
        exact subscribe_opening ops issuer (by simp) (fun _ same => by cases same; exact Option.isSome_iff_exists.mpr ⟨_, gated⟩)
          (by simp) (by simp) kept (gatewayArm_reservable arm) (gatewayArm_declared arm)
          (fun repeated => by simp at repeated)
          (kept.anchored fun grows scopes instances => Laws.Flow.Anchored.held holds grows scopes
            (fun _ _ held => instances ▸ held)
            (.inr (.inr (.inr (.inr (.inl ⟨flow, .inl ⟨located, locatedIs, .inr (.inr ⟨_, payload, typed, .inl inside⟩)⟩,
              gatewayArm_target arm⟩)))))
            (.inl (.inl ⟨host, member, rfl, rfl⟩))) nofun opened
      · cases opened
    · cases ran
  · rename_i envelope found
    obtain ⟨located, locatedIs, has⟩ := Option.bind_eq_some_iff.mp found
    have opening := foldlM_holds (holds := Opening inv host.scope (some host) state) _ ?_ _ _ start ran
    · exact ⟨opening.holds, opening.frame⟩
    intro current boundary next inside kept opened
    exact subscribe_opening ops issuer (by simp) (fun _ same => by cases same; exact ⟨envelope, found, boundary, inside, rfl⟩)
      (by simp) (by simp) kept (.inl (Laws.IL.boundaryOf_envelope found inside))
      (show Laws.State.Declares ctx.program (.boundary host.id) boundary.id from
        Laws.IL.boundary?_isSome (Laws.IL.element?_mem locatedIs) has inside)
      (fun _ => .inl (Laws.IL.boundaryOf_envelope found inside))
      (kept.anchored fun grows scopes instances => Laws.Flow.Anchored.held holds grows scopes
        (fun _ _ held => instances ▸ held)
        (.inr (.inr (.inr (.inl ⟨located, envelope, locatedIs, has, boundary, inside, rfl⟩))))
        (.inl (.inl ⟨host, member, rfl, rfl⟩))) nofun opened

/-- `Hooks.openBegun` keeps `inv` and an arming's frame for a begun host that stands in a scope occurrence that stands,
and a scope occurrence its entry entered that stands. -/
theorem openBegun_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {host : Occurrence}
    {boundaries : Bool} {opened : Option ScopeOccurrenceId} {state after : State}
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (holds : inv state) (member : host ∈ state.occurrences)
    (begun : host.begun = true) (stands : ∃ entry ∈ state.scopes, entry.id = host.scope)
    (entered : ∀ scope, opened = some scope → ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Subscriptions.openBegun ctx host boundaries opened state = .ok after) :
    inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.openBegun at ran
  obtain ⟨hosting, attaching, ran⟩ := ok_bind ran
  have first := openHost_frame ops issuer holds member begun stands attaching
  split at ran
  · cases ran
    exact first
  · have second := openStarts_frame ops issuer first.1
      (Laws.State.scopes_congr first.2.scopeMap ▸ entered _ rfl) ran
    exact ⟨second.1, first.2.trans second.2⟩

/-! ## The first evaluation inside a begin -/

/-- An item's evaluation keeps an arming's frame. -/
theorem evaluateItem_armFrame {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {state after : State}
    {fires : Bool} (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires)) :
    ArmFrame state after := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact .refl _ | exact .rekind _ _ _

/-- Queuing firings keeps an arming's frame. -/
theorem fireAll_armFrame {before state : State} (frame : ArmFrame before state) (write : Option WriteEvent)
    (items : List OpenItem) : ArmFrame before (Feature.Subscriptions.fireAll write items state) := by
  unfold Feature.Subscriptions.fireAll
  induction items generalizing state with
  | nil => exact frame
  | cons item rest next => exact next (frame.fire _ _)

/-- The records of dropped firings are the draft's alone. -/
theorem recordDropped_armFrame (state : State) (facts : List DroppedFact) : ArmFrame state (state.recordDropped facts) := by
  rw [Laws.State.recordDropped_eq]
  exact { ArmFrame.refl state with
    reads := ⟨rfl, rfl, rfl, rfl⟩, instances := fun _ => by apply Laws.State.instanceOf_congr <;> rfl }

/-- Evaluating items the state stores keeps `inv` and an arming's frame, and what fires is Conditional and still stored. -/
theorem evaluateItems_frame {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {items fired : List OpenItem}
    {state after : State} (holds : inv state) (stored : ∀ item ∈ items, Stored state item)
    (ran : Feature.Subscriptions.evaluateItems ctx items state = .ok (after, fired)) :
    inv after ∧ ArmFrame state after ∧ ∀ item ∈ fired, item.kind.view.conditional.isSome = true ∧ Stored after item := by
  unfold Feature.Subscriptions.evaluateItems at ran
  have kept := foldlM_holds (holds := fun pair => (inv pair.1 ∧ ArmFrame state pair.1 ∧ ∀ item ∈ items, Stored pair.1 item) ∧
    ∀ item ∈ pair.2, item.kind.view.conditional.isSome = true ∧ Stored pair.1 item) _ ?_ _ _
    ⟨⟨holds, .refl _, stored⟩, fun _ inside => by cases inside⟩ ran
  · exact ⟨kept.1.1, kept.1.2.1, kept.2⟩
  intro ⟨current, earlier⟩ item next inside ⟨⟨kept, frame, stored⟩, found⟩ stepped
  dsimp only at stepped
  split at stepped
  · cases stepped
    exact ⟨⟨kept, frame, stored⟩, found⟩
  · obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    refine ⟨⟨evaluateItem_keeps ops kept (stored item inside) evaluation, frame.trans (evaluateItem_armFrame evaluation),
      fun other member => evaluateItem_stored evaluation (stored other member)⟩, fun other member => ?_⟩
    dsimp only at member
    split at member
    · rcases List.mem_append.mp member with old | new
      · exact ⟨(found other old).1, evaluateItem_stored evaluation (found other old).2⟩
      · rw [List.mem_singleton.mp new]
        exact ⟨evaluateItem_fires (‹fires = true› ▸ evaluation), evaluateItem_stored evaluation (stored item inside)⟩
    · exact ⟨(found other member).1, evaluateItem_stored evaluation (found other member).2⟩

/-- `Hooks.behaveCatch` keeps `inv` from any state that keeps it: it evaluates and fires items the state stores. -/
theorem behaveCatch_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {occurrence : Occurrence} {state after : State} (holds : inv state)
    (ran : Feature.Subscriptions.behaveCatch ctx occurrence state = .ok after) : inv after := by
  unfold Feature.Subscriptions.behaveCatch at ran
  obtain ⟨⟨evaluated, fired⟩, evaluation, ran⟩ := ok_bind ran
  cases ran
  obtain ⟨kept, _, found⟩ := evaluateItems_frame ops holds (fun item inside => .of_mem (by
    rw [Laws.State.ownItems_def] at inside
    obtain ⟨_, held⟩ := Kernel.Laws.State.Range.mem_rangeValues inside
    exact Laws.State.mem_itemList.mpr ⟨_, held⟩)) evaluation
  exact fireAll_keeps ops _ _ _ kept fun item inside => (found item inside).2.fireable (found item inside).1 rfl

/-- An item an index reads off the state is one the state stores. -/
private theorem itemsIn_stored {κ : Type} [Ord κ] [Std.TransOrd κ] [DecidableEq κ] {index : ItemIndex κ} {named : OpenItem → Option κ} {k : κ}
    {state : State} {item : OpenItem} (inside : item ∈ itemsIn index state.openItems named k) : Stored state item := by
  rw [Laws.State.itemsIn_def] at inside
  obtain ⟨key, -, filtered⟩ := List.mem_filterMap.mp inside
  exact .of_mem (Laws.State.mem_itemList.mpr ⟨key, (Option.filter_eq_some_iff.mp filtered).1⟩)

/-- `offerBeside` keeps an arming's frame: it evaluates open items in place and queues their firings. -/
theorem offerBeside_armFrame {skip : OpenItem → Bool} {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    {fired : List OpenItem} (folded : Feature.Subscriptions.offerBeside skip ctx writes state = .ok (after, fired)) :
    ArmFrame state after := by
  unfold Feature.Subscriptions.offerBeside at folded
  refine foldlM_holds (holds := fun pair => ArmFrame state pair.1) _ ?_ _ (after, fired) (.refl _) folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := ok_bind stepped
  obtain ⟨⟨firings, dropped⟩, resolved, stepped⟩ := ok_bind stepped
  cases stepped
  have evaluatedFrame := foldlM_holds (holds := fun pair => ArmFrame state pair.1) _ ?step _ _ kept inner
  · exact fireAll_armFrame (evaluatedFrame.trans (recordDropped_armFrame _ _)) _ _
  case step =>
    intro ⟨current, fired⟩ ⟨item, trigger⟩ next _ kept stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    exact kept.trans (evaluateItem_armFrame evaluation)

/-- `Hooks.written` keeps an arming's frame. -/
theorem offerWrites_armFrame {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    (ran : Feature.Subscriptions.offerWrites ctx writes state = .ok after) : ArmFrame state after := by
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨offered, _⟩, folded, ran⟩ := ok_bind ran
  cases ran
  exact offerBeside_armFrame folded

/-- A state with the same open items keeps every item hung where it was. -/
theorem hung_of_openItems {a b : State} (items : b.openItems = a.openItems) : Laws.Step.Hung a b :=
  fun item inside => ⟨item, by rwa [items] at inside, rfl, rfl⟩

/-- Queuing firings leaves the open items as they were. -/
theorem fireAll_openItems (write : Option WriteEvent) (items : List OpenItem) (s : State) :
    (Feature.Subscriptions.fireAll write items s).openItems = s.openItems := by
  unfold Feature.Subscriptions.fireAll
  induction items generalizing s with
  | nil => rfl
  | cons item rest next => exact (next _).trans (by show (s.signal _).openItems = _; rw [Laws.State.signal_eq])

/-- An evaluation rekinds its item in place: it opens no item and moves none. -/
theorem evaluateItem_hung {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {state after : State} {fires : Bool}
    (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires)) : Laws.Step.Hung state after := by
  have rekind : ∀ (s : State) id kind, Laws.Step.Hung s (s.rekindItem id kind) := fun s id kind item inside => by
    rw [Laws.State.rekindItem_eq] at inside
    obtain ⟨k, found⟩ := Laws.State.mem_itemList.mp inside
    dsimp only at found
    rw [Std.ExtTreeMap.getElem?_modify] at found
    split at found
    · obtain ⟨old, present, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨old, Laws.State.mem_itemList.mpr ⟨_, present⟩, rfl, by simp [Laws.State.openItem_attachedTo_def]⟩
    · exact ⟨item, Laws.State.mem_itemList.mpr ⟨k, found⟩, rfl, rfl⟩
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact hung_of_openItems rfl | exact rekind _ _ _

/-- Evaluating items opens none and moves none. -/
theorem evaluateItems_hung {ctx : Ctx} {items fired : List OpenItem} {state after : State}
    (ran : Feature.Subscriptions.evaluateItems ctx items state = .ok (after, fired)) : Laws.Step.Hung state after := by
  unfold Feature.Subscriptions.evaluateItems at ran
  refine foldlM_holds (holds := fun pair => Laws.Step.Hung state pair.1) _ ?_ _ (after, fired) (hung_of_openItems rfl) ran
  intro ⟨current, earlier⟩ item next _ kept stepped
  dsimp only at stepped
  split at stepped
  · cases stepped
    exact kept
  · obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    exact kept.trans (evaluateItem_hung evaluation)

/-- `offerBeside` opens no item and moves none: an evaluation rekinds an item in place. -/
theorem offerBeside_hung {skip : OpenItem → Bool} {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    {fired : List OpenItem} (folded : Feature.Subscriptions.offerBeside skip ctx writes state = .ok (after, fired)) :
    Laws.Step.Hung state after := by
  unfold Feature.Subscriptions.offerBeside at folded
  refine foldlM_holds (holds := fun pair => Laws.Step.Hung state pair.1) _ ?_ _ (after, fired) (hung_of_openItems rfl) folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := ok_bind stepped
  obtain ⟨⟨firings, dropped⟩, resolved, stepped⟩ := ok_bind stepped
  cases stepped
  have evaluatedHung := foldlM_holds (holds := fun pair => Laws.Step.Hung state pair.1) _ ?step _ _ kept inner
  · refine evaluatedHung.trans (hung_of_openItems ?_)
    rw [fireAll_openItems, Laws.State.recordDropped_eq]
  case step =>
    intro ⟨current, fired⟩ ⟨item, trigger⟩ next _ kept stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    exact kept.trans (evaluateItem_hung evaluation)

/-- `Hooks.written` told of no writes changes nothing: what the T57 join and scope-entry diamonds ask of their hooks
(`Proofs.Step.registered_unwritten`). -/
theorem offerWrites_nil (ctx : Ctx) (state : State) : Feature.Subscriptions.offerWrites ctx [] state = .ok state := by
  unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
  rfl

/-- `offerBeside` keeps `inv`. -/
theorem offerBeside_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {skip : OpenItem → Bool} {ctx : Ctx}
    {writes : List WriteEvent} {state after : State} {fired : List OpenItem} (holds : inv state)
    (folded : Feature.Subscriptions.offerBeside skip ctx writes state = .ok (after, fired)) : inv after := by
  unfold Feature.Subscriptions.offerBeside at folded
  refine foldlM_holds (holds := fun pair => inv pair.1) _ ?_ _ (after, fired) holds folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := ok_bind stepped
  obtain ⟨⟨firings, dropped⟩, resolved, stepped⟩ := ok_bind stepped
  cases stepped
  have evaluated := foldlM_holds (holds := fun pair => (inv pair.1 ∧
    ∀ offer ∈ Feature.Subscriptions.writeCandidates ctx current write, Stored pair.1 offer.1) ∧
      ∀ item ∈ pair.2, item.kind.view.conditional.isSome = true ∧ Stored pair.1 item) _ ?step _ _
    ⟨⟨kept, fun offer inside => ?candidate⟩, fun _ inside => by cases inside⟩ inner
  · refine fireAll_keeps ops _ _ _ (ops.recordDropped _ dropped evaluated.1.1) fun item inside => ?_
    obtain ⟨source, member, same⟩ := resolveContests_keys resolved item inside
    exact ((evaluated.2 source member).2.recordDropped dropped).fireable (evaluated.2 source member).1 same
  case step =>
    intro ⟨state, fired⟩ ⟨item, trigger⟩ next inside ⟨⟨kept, stored⟩, found⟩ stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    have candidate := (List.mem_filter.mp (List.mem_mergeSort.mp inside)).1
    refine ⟨⟨evaluateItem_keeps ops kept (stored _ candidate) evaluation,
      fun other member => evaluateItem_stored evaluation (stored other member)⟩, fun other member => ?_⟩
    split at member
    · rcases List.mem_append.mp member with old | new
      · exact ⟨(found other old).1, evaluateItem_stored evaluation (found other old).2⟩
      · rw [List.mem_singleton.mp new]
        exact ⟨evaluateItem_fires (‹fires = true› ▸ evaluation), evaluateItem_stored evaluation (stored _ candidate)⟩
    · exact ⟨(found other member).1, evaluateItem_stored evaluation (found other member).2⟩
  case candidate =>
    unfold Feature.Subscriptions.writeCandidates at inside
    obtain ⟨key, -, offered⟩ := List.mem_filterMap.mp inside
    obtain ⟨item, found, made⟩ := Option.bind_eq_some_iff.mp offered
    unfold Feature.Subscriptions.offer at made
    obtain ⟨trigger, -, chosen⟩ := Option.bind_eq_some_iff.mp made
    split at chosen
    · cases chosen
      exact .of_mem (Laws.State.mem_itemList.mpr ⟨key, found⟩)
    · cases chosen

/-- `Hooks.written` keeps `inv`. -/
theorem offerWrites_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {writes : List WriteEvent}
    {state after : State} (holds : inv state) (ran : Feature.Subscriptions.offerWrites ctx writes state = .ok after) :
    inv after := by
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨offered, _⟩, folded, ran⟩ := ok_bind ran
  cases ran
  exact offerBeside_keeps ops holds folded

/-- `Hooks.evaluateBegun` keeps `inv` and an arming's frame from any state that keeps it: it offers to, evaluates and fires
items the state stores, its evaluation skipped where the offer interrupted. -/
theorem evaluateBegun_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {host : Occurrence}
    {boundaries : Bool} {opened : Option ScopeOccurrenceId} {writes : List WriteEvent} {entered after : State}
    {interrupted : Bool} (enteredHolds : inv entered)
    (ran : Feature.Subscriptions.evaluateBegun ctx host boundaries opened writes entered = .ok (after, interrupted)) :
    inv after ∧ ArmFrame entered after := by
  unfold Feature.Subscriptions.evaluateBegun at ran
  obtain ⟨⟨state, wrote⟩, offered, ran⟩ := ok_bind ran
  have holds := offerBeside_keeps ops enteredHolds offered
  have before := offerBeside_armFrame offered
  dsimp only at ran
  split at ran
  · cases ran
    exact ⟨holds, before⟩
  obtain ⟨⟨evaluated, fired⟩, evaluation, ran⟩ := ok_bind ran
  obtain ⟨⟨firings, dropped⟩, resolved, ran⟩ := ok_bind ran
  cases ran
  obtain ⟨kept, frame, found⟩ := evaluateItems_frame ops holds (fun item inside => by
    rcases List.mem_append.mp inside with attached | standing
    · split at attached
      · rw [Laws.State.mem_inOpenOrder, Laws.State.attachedItems_def] at attached
        exact itemsIn_stored attached
      · cases attached
    · cases opened with
      | none => cases standing
      | some scope =>
        unfold Feature.Subscriptions.standingStarts at standing
        obtain ⟨child, -, standing⟩ := List.mem_filterMap.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        exact itemsIn_stored (List.mem_of_find?_eq_some standing)) evaluation
  refine ⟨fireAll_keeps ops _ _ _ (ops.recordDropped _ dropped kept) fun item inside => ?_,
    before.trans (fireAll_armFrame (frame.trans (recordDropped_armFrame _ _)) _ _)⟩
  obtain ⟨source, member, same⟩ := resolveContests_keys resolved item inside
  exact ((found source member).2.recordDropped dropped).fireable (found source member).1 same

/-- `Hooks.evaluateRoot` keeps `inv` and an arming's frame from any state that keeps it: it evaluates the root's Event
Sub-Process starts in place. -/
theorem evaluateRoot_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {root : ScopeOccurrenceId} {state after : State} {interrupted : Bool} (holds : inv state)
    (ran : Feature.Subscriptions.evaluateRoot ctx root state = .ok (after, interrupted)) :
    inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.evaluateRoot at ran
  obtain ⟨⟨evaluated, fired⟩, evaluation, ran⟩ := ok_bind ran
  obtain ⟨⟨firings, dropped⟩, resolved, ran⟩ := ok_bind ran
  obtain ⟨_, -, ran⟩ := ok_bind ran
  cases ran
  obtain ⟨kept, frame, found⟩ := evaluateItems_frame ops holds (fun item standing => by
    unfold Feature.Subscriptions.standingStarts at standing
    obtain ⟨child, -, standing⟩ := List.mem_filterMap.mp standing
    obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
    obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
    obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
    exact itemsIn_stored (List.mem_of_find?_eq_some standing)) evaluation
  refine ⟨fireAll_keeps ops _ _ _ (ops.recordDropped _ dropped kept) fun item inside => ?_,
    fireAll_armFrame (frame.trans (recordDropped_armFrame _ _)) _ _⟩
  obtain ⟨source, member, same⟩ := resolveContests_keys resolved item inside
  exact ((found source member).2.recordDropped dropped).fireable (found source member).1 same

/-- `Hooks.evaluateTaken` keeps `inv` and an arming's frame from any state that keeps it: it offers writes to the items
the state stores. -/
theorem evaluateTaken_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {scope : ScopeOccurrenceId} {writes : List WriteEvent} {state after : State} {interrupted : Bool}
    (holds : inv state) (ran : Feature.Subscriptions.evaluateTaken ctx scope writes state = .ok (after, interrupted)) :
    inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.evaluateTaken at ran
  obtain ⟨⟨offered, wrote⟩, offering, ran⟩ := ok_bind ran
  cases ran
  exact ⟨offerBeside_keeps ops holds offering, offerBeside_armFrame offering⟩

/-- `Hooks.evaluateBegun` opens no item and moves none: its offer and its evaluation rekind items in place. -/
theorem evaluateBegun_hung {ctx : Ctx} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId}
    {writes : List WriteEvent} {entered after : State} {interrupted : Bool}
    (ran : Feature.Subscriptions.evaluateBegun ctx host boundaries opened writes entered = .ok (after, interrupted)) :
    Laws.Step.Hung entered after := by
  unfold Feature.Subscriptions.evaluateBegun at ran
  obtain ⟨⟨state, wrote⟩, offered, ran⟩ := ok_bind ran
  dsimp only at ran
  split at ran
  · cases ran
    exact offerBeside_hung offered
  obtain ⟨⟨evaluated, fired⟩, evaluation, ran⟩ := ok_bind ran
  obtain ⟨⟨firings, dropped⟩, resolved, ran⟩ := ok_bind ran
  cases ran
  refine (offerBeside_hung offered).trans ((evaluateItems_hung evaluation).trans (hung_of_openItems ?_))
  rw [fireAll_openItems, Laws.State.recordDropped_eq]

/-! ## Firing an item -/

/-- A firing's admission leaves the state as it was. -/
theorem admitFiring_state {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {subscription : Subscription}
    {item : OpenItem} {fired : Fired} {state after : State} {values : List (String × Value)}
    (ran : Feature.Subscriptions.admitFiring hooks ctx subscription item fired state = .ok (after, values)) :
    after = state := by
  unfold Feature.Subscriptions.admitFiring at ran
  simp only [bind, Except.bind, Functor.map, Except.map] at ran
  repeat' split at ran
  all_goals simp_all

/-- What remains of a fired item that does not interrupt: it stays open, closes, or reopens as a cycle Timer. -/
theorem afterFiring_cases (state : State) (item : OpenItem) : Feature.Subscriptions.afterFiring state item = (state, none) ∨
    Feature.Subscriptions.afterFiring state item = (state.closeItem item.id, some item.id.occurrence) ∨
    ∃ detail, item.kind.view.timer.isSome = true ∧
      Feature.Subscriptions.afterFiring state item = (((state.closeItem item.id).openSubscription (.timer detail)
        item.element item.scope item.site).1, some item.id.occurrence) := by
  unfold Feature.Subscriptions.afterFiring
  dsimp only
  repeat' split
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨_, by simp [*], rfl⟩)

/-- A flow the element or boundary `id` leaves by (`Program.outgoing?`), what a job's `after` phase names, is one it
lists. -/
private theorem outgoing?_lists {program : Program} {id : ElementId} {flow : FlowId}
    (listed : (program.outgoing? id).any (·.contains flow) = true) : Laws.Flow.Lists program id flow := by
  cases found : program.outgoing? id with
  | none => rw [found] at listed; cases listed
  | some flows =>
    rw [found] at listed
    have leaves : flow ∈ flows := by simpa using listed
    rcases Laws.IL.outgoing?_some found with ⟨element, located, rfl⟩ | ⟨host, boundary, bounded, rfl⟩
    · exact .inl ⟨element, located, .inl leaves⟩
    · obtain ⟨member, envelope, held⟩ := Laws.IL.boundary?_declared bounded
      obtain ⟨has, inside, named⟩ := held
      exact .inr ⟨host, member, envelope, has, boundary, inside, named, leaves⟩

/-- The Signal item a delivery job delivers to is open and waits for a Signal. -/
theorem deliveryTarget_some {state : State} {element : ElementId} {host : OccurrenceId} {target : OpenItem}
    {detail : SignalWaitDetail} (found : Feature.Subscriptions.deliveryTarget state element host = some (target, detail)) :
    target ∈ itemList state.openItems ∧ target.kind.view.signal = some detail := by
  unfold Feature.Subscriptions.deliveryTarget at found
  obtain ⟨item, member, picked⟩ := List.exists_of_findSome?_eq_some found
  split at picked
  · obtain ⟨_, viewed, same⟩ := Option.map_eq_some_iff.mp picked
    cases same
    exact ⟨member, viewed⟩
  · cases picked

/-- `Feature.Subscriptions.scheduleDelivery` keeps `inv`. -/
theorem scheduleDelivery_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {item : OpenItem}
    {host : OccurrenceId} {state after : State} (holds : inv state) (member : item ∈ itemList state.openItems)
    (ran : Feature.Subscriptions.scheduleDelivery item host state = .ok after) : inv after := by
  unfold Feature.Subscriptions.scheduleDelivery at ran
  split at ran
  · rename_i held found
    split at ran
    · rename_i fits
      cases ran
      obtain ⟨present, _⟩ := Laws.State.occurrence?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at fits
      exact ops.schedule _ _ _ _ holds member rfl present fits.1 fits.2
    · cases ran
  · cases ran

/-- A marked boundary's firing (R-37, `Feature.Subscriptions.standBoundary`) keeps `inv`: the host's withdrawal and
cancellation, a Message item left open, or a Timer's item closed or reopened and its reservation cancelled, the values'
write, then the job `hooks.standBefore` stands in the item's scope occurrence, which the firing checks stands. -/
theorem standBoundary_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {hooks : Feature.Subscriptions.SubscriptionsHooks} {boundary : Boundary} {host : OccurrenceId} {item : OpenItem}
    {values : List (String × Value)} {state after : State} (holds : inv state)
    (member : item ∈ itemList state.openItems) (site : item.site = .boundary host)
    (bounded : Laws.IL.BoundaryOf ctx.program item.element)
    (stand : ∀ element scope (s t : State), inv s → (∃ entry ∈ s.scopes, entry.id = scope) →
      hooks.standBefore ctx element none scope s = .ok t → inv t)
    (ran : Feature.Subscriptions.standBoundary hooks ctx boundary host item values state = .ok after) : inv after := by
  have stood : ∀ fired, inv fired → (let written := fired.signal (.write item.scope values
      { rule := .outward, source := fired.scopeSource item.scope })
      if written.stands item.scope then hooks.standBefore ctx boundary.id none item.scope written
      else .error (.semanticFailure .invariant "boundary-scope-gone")) = .ok after → inv after := by
    intro fired firedHolds ran
    dsimp only at ran
    split at ran
    · rename_i standing
      obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (by rwa [Laws.State.stands_eq] at standing)
      exact stand _ _ _ _ (ops.write _ _ _ _ firedHolds) ⟨entry, (Laws.State.scopeOf?_some found).1,
        (Laws.State.scopeOf?_some found).2⟩ ran
    · cases ran
  unfold Feature.Subscriptions.standBoundary at ran
  dsimp only at ran
  split at ran
  · split at ran
    · cases ran
    · exact stood _ (ops.withdrawCancel _ _ holds) ran
  · split at ran
    · rename_i left found
      rcases afterFiring_cases state item with same | same | ⟨_, _, same⟩ <;> rw [same] at found <;> cases found
      exact stood _ holds ran
    · rename_i left reserved found
      rcases afterFiring_cases state item with same | same | ⟨detail, timed, same⟩ <;> rw [same] at found <;> cases found
      · exact stood _ (ops.closeCancel _ _ holds member) ran
      · exact stood _ (ops.reopenCancel _ _ _ holds member timed (by rw [site, Laws.State.role_boundary]) (.inl bounded)
          (.inl bounded)) ran

/-- A closed item's state, its cycle Timer reopened first where `reopen` names the Timer's next detail. -/
private def closedTimer (state : State) (item : OpenItem) : Option TimerDetail → State
  | some detail => ((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1
  | none => state.closeItem item.id

/-- A closed item's reservation cancelled, its cycle Timer reopened first or not, keeps the scope map and the instance
slots, so what a scope occurrence declares and which scope occurrences stand. -/
private theorem closeCancel_stores (state : State) (item : OpenItem) (reopen : Option TimerDetail) :
    ((closedTimer state item reopen).signal (.cancel item.id.occurrence)).scopeMap = state.scopeMap ∧
      ((closedTimer state item reopen).signal (.cancel item.id.occurrence)).slots.instances = state.slots.instances := by
  cases reopen with
  | none => simp [closedTimer, Laws.State.signal_eq, Laws.State.closeItem_eq]
  | some detail =>
    simp only [closedTimer, Laws.State.signal_eq]
    refine ⟨(Laws.State.openSubscription_stores _ _ _ _ _).1.trans (by rw [Laws.State.closeItem_eq]), ?_⟩
    rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq,
      Laws.State.reserve_slots (state.closeItem item.id) item.element item.scope item.site.role, Laws.State.closeItem_eq]

private theorem withdrawHeldAll_scopeMap : ∀ (scopes : List ScopeOccurrence) (t : State),
    (scopes.foldl (fun t scope => t.withdrawHeld scope.id) t).scopeMap = t.scopeMap
  | [], _ => rfl
  | _ :: rest, t => (withdrawHeldAll_scopeMap rest _).trans (by dsimp only; rw [Laws.State.withdrawHeld_eq])

private theorem withdrawInsideAll_scopeMap : ∀ (scopes : List ScopeOccurrence) (t : State),
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).scopeMap = t.scopeMap
  | [], _ => rfl
  | _ :: rest, t => (withdrawInsideAll_scopeMap rest _).trans (by dsimp only; rw [Laws.State.withdrawInside_eq])

/-- A marked interrupting boundary's withdrawal of its host and its cancellation keep the scope map: they withdraw
items, unbegun attachments and held entries, never a scope occurrence. -/
private theorem withdrawCancel_scopeMap (state : State) (host : OccurrenceId) :
    (((state.withdrawOccurrence host).withdrawHeldOf host).signal (.cancel host)).scopeMap = state.scopeMap := by
  rw [Laws.State.signal_eq]
  refine ((congrArg State.scopeMap (Laws.State.withdrawHeldOf_def _ host)).trans (withdrawHeldAll_scopeMap _ _)).trans ?_
  rw [Laws.State.withdrawOccurrence_def, withdrawInsideAll_scopeMap, Laws.State.disarm_def, Laws.State.closeOwnItems_def]

/-- **A marked boundary's firing never fails as `boundary-scope-gone`** (R-37, `Feature.Subscriptions.standBoundary`)
where its item's scope occurrence stands: the host's withdrawal and cancellation (`withdrawCancel_scopeMap`), a
Message item left open, a Timer's item closed or reopened with its reservation cancelled (`closeCancel_stores`) and the
values' write keep the scope map, so such a failure is the job's own, which `hooks.standBefore` stands there. -/
theorem standBoundary_stands {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {boundary : Boundary}
    {host : OccurrenceId} {item : OpenItem} {values : List (String × Value)} {state : State}
    (stands : state.stands item.scope = true)
    (gone : Feature.Subscriptions.standBoundary hooks ctx boundary host item values state =
      .error (.semanticFailure .invariant "boundary-scope-gone")) :
    ∃ s, s.stands item.scope = true ∧
      hooks.standBefore ctx boundary.id none item.scope s = .error (.semanticFailure .invariant "boundary-scope-gone") := by
  have stood : ∀ fired : State, fired.scopeMap = state.scopeMap → (let written := fired.signal (.write item.scope values
      { rule := .outward, source := fired.scopeSource item.scope })
      if written.stands item.scope then hooks.standBefore ctx boundary.id none item.scope written
      else .error (.semanticFailure .invariant "boundary-scope-gone")) =
        .error (.semanticFailure .invariant "boundary-scope-gone") →
      ∃ s, s.stands item.scope = true ∧ hooks.standBefore ctx boundary.id none item.scope s =
        .error (.semanticFailure .invariant "boundary-scope-gone") := by
    intro fired kept ran
    have standing : (fired.signal (.write item.scope values
        { rule := .outward, source := fired.scopeSource item.scope })).stands item.scope = true := by
      rw [Laws.State.stands_eq, Laws.State.scopeOf?_congr
        ((congrArg State.scopeMap (Laws.State.signal_eq _ _)).trans kept), ← Laws.State.stands_eq]
      exact stands
    dsimp only at ran
    simp only [standing, ↓reduceIte] at ran
    exact ⟨_, standing, ran⟩
  unfold Feature.Subscriptions.standBoundary at gone
  dsimp only at gone
  split at gone
  · split at gone
    · simp at gone
    · exact stood _ (withdrawCancel_scopeMap state host) gone
  · split at gone
    · rename_i left found
      rcases afterFiring_cases state item with same | same | ⟨_, _, same⟩ <;> rw [same] at found <;> cases found
      exact stood _ rfl gone
    · rename_i left reserved found
      rcases afterFiring_cases state item with same | same | ⟨detail, _, same⟩ <;> rw [same] at found <;> cases found
      · exact stood _ (closeCancel_stores state item none).1 gone
      · exact stood _ (closeCancel_stores state item (some detail)).1 gone

/-- A marked Event Sub-Process's firing (R-06, `Feature.Subscriptions.standFired`) keeps `inv`: an interrupting one's
clearing of the scope occurrence it fires in (`clear`), which the firing checks stands, or a Message item left open, or
a Timer's item closed or reopened and its reservation cancelled, the values' write, then the job `hooks.standBefore`
stands there. -/
theorem standFired_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {hooks : Feature.Subscriptions.SubscriptionsHooks} {eventSubProcess : ElementId} {interrupting : Bool}
    {item : OpenItem} {values : List (String × Value)} {state after : State} (holds : inv state)
    (member : item ∈ itemList state.openItems) (site : item.site = .start)
    (reservable : Laws.IL.Reservable ctx.program item.element) (repeatable : Laws.State.Repeatable ctx.program item.element)
    (clear : ∀ s, inv s → item.scope ∈ Laws.State.scopeIds s →
      inv (ctx.interruptInside item.scope [] none s) ∧
        item.scope ∈ Laws.State.scopeIds (ctx.interruptInside item.scope [] none s))
    (stand : ∀ element scope (s t : State), inv s → (∃ entry ∈ s.scopes, entry.id = scope) →
      hooks.standBefore ctx element none scope s = .ok t → inv t)
    (ran : Feature.Subscriptions.standFired hooks ctx eventSubProcess interrupting item values state = .ok after) :
    inv after := by
  have stood : ∀ fired, inv fired → item.scope ∈ Laws.State.scopeIds fired →
      hooks.standBefore ctx eventSubProcess none item.scope (fired.signal (.write item.scope values
        { rule := .outward, source := fired.scopeSource item.scope })) = .ok after → inv after := by
    intro fired firedHolds present ran
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    exact stand _ _ _ _ (ops.write _ _ _ _ firedHolds) ⟨entry, by rw [Laws.State.signal_eq]; exact inside, same⟩ ran
  unfold Feature.Subscriptions.standFired at ran
  dsimp only at ran
  split at ran
  · cases ran
  · rename_i standing
    have present : item.scope ∈ Laws.State.scopeIds state := by
      rw [Bool.not_eq_true', Bool.not_eq_false, Laws.State.stands_eq] at standing
      obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp standing
      exact List.mem_map.mpr ⟨entry, (Laws.State.scopeOf?_some found).1, (Laws.State.scopeOf?_some found).2⟩
    split at ran
    · obtain ⟨cleared, stays⟩ := clear _ holds present
      exact stood _ cleared stays ran
    · have kept : ∀ reopen, item.scope ∈ Laws.State.scopeIds
          ((closedTimer state item reopen).signal (.cancel item.id.occurrence)) := fun reopen => by
        unfold Laws.State.scopeIds at present ⊢
        rw [Laws.State.scopes_eq, (closeCancel_stores state item reopen).1, ← Laws.State.scopes_eq]
        exact present
      split at ran
      · rename_i left found
        rcases afterFiring_cases state item with same | same | ⟨_, _, same⟩ <;> rw [same] at found <;> cases found
        exact stood _ holds present ran
      · rename_i left reserved found
        rcases afterFiring_cases state item with same | same | ⟨detail, timed, same⟩ <;> rw [same] at found <;> cases found
        · exact stood _ (ops.closeCancel _ _ holds member) (kept none) ran
        · exact stood _ (ops.reopenCancel _ _ _ holds member timed (by rw [site, Laws.State.role_start]) reservable
            repeatable) (kept (some detail)) ran

/-- A marked Event Sub-Process's firing (R-06, `Feature.Subscriptions.standFired`) never fails semantically where its
item's scope occurrence stands (`event-subprocess-scope-gone`), its interrupting clear keeps what that scope occurrence
declares (`cleared`), and `hooks.standBefore` places the job wherever it declares what it declared (`stand`): the write
before it keeps the declaration, as does a closed Timer's reservation's cancellation (`closeCancel_stores`). -/
theorem standFired_placed {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {eventSubProcess : ElementId}
    {interrupting : Bool} {item : OpenItem} {values : List (String × Value)} {state : State} {cause : SemanticCause}
    {code : String} (stands : state.stands item.scope = true)
    (cleared : Laws.State.declaredAt ctx.program (ctx.interruptInside item.scope [] none state) item.scope =
      Laws.State.declaredAt ctx.program state item.scope)
    (stand : ∀ s, Laws.State.declaredAt ctx.program s item.scope = Laws.State.declaredAt ctx.program state item.scope →
      hooks.standBefore ctx eventSubProcess none item.scope s ≠ .error (.semanticFailure cause code)) :
    Feature.Subscriptions.standFired hooks ctx eventSubProcess interrupting item values state ≠
      .error (.semanticFailure cause code) := by
  have written : ∀ (fired : State) (signal : Signal), Laws.State.declaredAt ctx.program (fired.signal signal) item.scope =
      Laws.State.declaredAt ctx.program fired item.scope := fun fired signal => by rw [Laws.State.signal_eq]; rfl
  unfold Feature.Subscriptions.standFired
  simp only [stands, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact stand _ ((written _ _).trans cleared)
  · split
    · rename_i left found
      rcases afterFiring_cases state item with same | same | ⟨_, _, same⟩ <;> rw [same] at found <;> cases found
      exact stand _ (written _ _)
    · rename_i left reserved found
      rcases afterFiring_cases state item with same | same | ⟨detail, _, same⟩ <;> rw [same] at found <;> cases found
      · exact stand _ ((written _ _).trans (Laws.State.declaredAt_congr (closeCancel_stores state item none).1
          (closeCancel_stores state item none).2 _))
      · exact stand _ ((written _ _).trans (Laws.State.declaredAt_congr (closeCancel_stores state item (some detail)).1
          (closeCancel_stores state item (some detail)).2 _))

/-- An interrupting marked Event Sub-Process's firing (R-06) that commits stands its job after the clear of the scope
occurrence it fires in (`Ctx.interruptInside`, nothing kept) and the values' write there: the interruption happens at
the firing, as `Proofs.Step.registered_firingInterrupts` states it. -/
theorem standFired_interrupts {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {eventSubProcess : ElementId}
    {item : OpenItem} {values : List (String × Value)} {state after : State}
    (ran : Feature.Subscriptions.standFired hooks ctx eventSubProcess true item values state = .ok after) :
    state.stands item.scope = true ∧ hooks.standBefore ctx eventSubProcess none item.scope
      ((ctx.interruptInside item.scope [] none state).signal (.write item.scope values
        { rule := .outward, source := (ctx.interruptInside item.scope [] none state).scopeSource item.scope })) =
      .ok after := by
  unfold Feature.Subscriptions.standFired at ran
  dsimp only at ran
  split at ran
  · cases ran
  · rename_i standing
    simp only [Bool.not_eq_true', Bool.not_eq_false] at standing
    exact ⟨standing, ran⟩

/-- `Hooks.trigger` keeps `inv` for an item that is open. -/
theorem trigger_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {hooks : Feature.Subscriptions.SubscriptionsHooks} {item : OpenItem} {fired : Fired} {state after : State}
    (holds : inv state) (member : item ∈ itemList state.openItems)
    (first : ∀ at_, fired = .timer at_ → Laws.State.InputStart state)
    (stand : ∀ element scope (s t : State), inv s → (∃ entry ∈ s.scopes, entry.id = scope) →
      hooks.standBefore ctx element none scope s = .ok t → inv t)
    (clear : ∀ scope s, inv s → scope ∈ Laws.State.scopeIds s →
      inv (ctx.interruptInside scope [] none s) ∧ scope ∈ Laws.State.scopeIds (ctx.interruptInside scope [] none s))
    (ran : Feature.Subscriptions.trigger hooks ctx item fired state = .ok after) : inv after := by
  unfold Feature.Subscriptions.trigger at ran
  split at ran
  · cases ran
  dsimp only at ran
  split at ran
  · split at ran
    · rename_i job _
      split at ran
      rotate_left
      · cases ran
      unfold Feature.Subscriptions.fireJob at ran
      dsimp only at ran
      split at ran
      · rename_i flow _
        split at ran
        · rename_i listed
          cases ran
          refine ops.closeComplete _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same chosen inside => ?_
          cases same
          rcases List.mem_singleton.mp inside with rfl
          exact outgoing?_lists listed
        · cases ran
      · rename_i incoming _
        split at ran
        · rename_i ends
          split at ran
          · rename_i host boundary found
            cases ran
            exact ops.jobOccur _ _ _ _ holds member ‹item.site = _› found
          · cases ran
            exact ops.jobBegin _ _ _ holds member ‹item.site = _› fun _ same => by cases same; simpa using ends
        · cases ran
      · split at ran
        · cases ran
          exact ops.closeComplete _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same _ inside => by
            cases same; cases inside
        · cases ran
      · cases ran
        exact ops.closeComplete _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same _ inside => by
          cases same; cases inside
      · cases ran
      · cases ran
      · split at ran
        · split at ran
          · cases ran
            exact ops.jobHandler _ _ _ _ holds member ‹item.site = _› ‹item.scope.parent? = some _›
              (Laws.State.publishedIn_from _ _ _)
          · cases ran
        · cases ran
    · cases ran
  · split at ran
    · split at ran
      · unfold Feature.Subscriptions.fireInstance at ran
        split at ran
        · rename_i held found
          cases ran
          obtain ⟨present, named⟩ := Laws.State.occurrence?_some found
          refine ops.jobRelease _ _ _ holds member ‹_› present named ?_
          cases fired with
          | timer at_ => exact first at_ rfl
          | _ => simp_all [Feature.Subscriptions.jobDue]
        · cases ran
      · cases ran
    · cases ran
  · rename_i host _
    split at ran
    · obtain ⟨bounded, named⟩ := Laws.IL.boundary?_boundaryOf ‹ctx.program.boundary? item.element = some _›
      unfold Feature.Subscriptions.fireBoundary at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      obtain ⟨_, _, ran⟩ := ok_bind ran
      obtain ⟨written, writing, ran⟩ := ok_bind ran
      obtain ⟨holds, items⟩ := boundaryTargets_keeps ops holds writing
      replace member : item ∈ itemList written.openItems := items ▸ member
      dsimp only at ran
      split at ran
      · exact standBoundary_keeps ops holds member ‹item.site = _› bounded stand ran
      split at ran
      · split at ran
        · cases ran
        · cases ran
          rw [Laws.Hooks.fire_eq]
          split
          · exact ops.interruptComplete _ _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same => by
              cases same; exact fun _ inside => boundary_lists ‹_› inside
          · contradiction
      · rcases afterFiring_cases written item with same | same | ⟨detail, timed, same⟩ <;> rw [same] at ran <;> cases ran <;>
          rw [Laws.Hooks.fire_eq] <;> split <;> first | contradiction | skip
        · exact ops.occur _ _ _ _ _ holds member (named ▸ bounded) named fun _ same => by
            cases same; exact fun _ inside => boundary_lists ‹_› inside
        · exact ops.closeComplete _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same => by
            cases same; exact fun _ inside => boundary_lists ‹_› inside
        · exact ops.reopenComplete _ _ _ _ _ holds member timed (by simp [‹item.site = _›]) (.inl bounded) (.inl bounded) fun _ same => by cases same; exact fun _ inside => boundary_lists ‹_› inside
    · cases ran
  · rename_i gateway sited
    split at ran
    · split at ran
      · exact scheduleDelivery_keeps ops holds member ran
      unfold Feature.Subscriptions.fireCatch at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      obtain ⟨written, writing, ran⟩ := ok_bind ran
      cases catchTargets_arm writing
      obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ran
      exact ops.gatewayComplete _ _ _ _ _ holds member (by rw [Laws.State.openItem_attachedTo_def, sited]; simp)
        fun _ same => by cases same
    · cases ran
  · split at ran
    · split at ran
      · exact scheduleDelivery_keeps ops holds member ran
      unfold Feature.Subscriptions.fireCatch at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      obtain ⟨written, writing, ran⟩ := ok_bind ran
      obtain ⟨_, writes⟩ := catchTargets_wait writing
      obtain ⟨writtenHolds, items⟩ := Laws.Hooks.frameWrite_keeps ops.write holds writes
      obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ran
      exact ops.closeComplete _ _ _ _ writtenHolds (items ▸ member) (by simp [‹item.site = _›]) fun _ same => by cases same
    · cases ran
  · split at ran
    · obtain ⟨⟨header, payload⟩, typed, parent⟩ := Option.bind_eq_some_iff.mp ‹_›
      have start : ((ctx.program.element? item.element).bind (·.start?)).isSome = true := by rw [typed]; rfl
      have linked : Laws.Flow.Linked ctx.program item.element ‹ElementId› := by
        obtain ⟨found, located, started⟩ := Option.bind_eq_some_iff.mp typed
        refine .inr (.inr (.inl ⟨found, Laws.IL.children_mem (Laws.IL.element?_mem located) ?_,
          Laws.IL.element?_header located⟩))
        rw [(Laws.Step.start?_bare started).1]
        exact parent
      have reservable : Laws.IL.Reservable ctx.program item.element := by
        obtain ⟨found, located, started⟩ := Option.bind_eq_some_iff.mp typed
        exact .inr ⟨found, Laws.IL.element?_mem located, Laws.IL.element?_header located,
          (Laws.Step.start?_bare started).2, .inr (by rw [started]; rfl)⟩
      have repeatable : Laws.State.Repeatable ctx.program item.element := by
        obtain ⟨found, located, started⟩ := Option.bind_eq_some_iff.mp typed
        exact .inr (.inl ⟨found, Laws.IL.element?_mem located, Laws.IL.element?_header located, by rw [started]; rfl⟩)
      unfold Feature.Subscriptions.fireEventStart at ran
      dsimp only at ran
      split at ran
      · cases ran
      · obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
        cases admitFiring_state admission
        obtain ⟨written, writing, ran⟩ := ok_bind ran
        obtain ⟨holds, items⟩ := eventStartTargets_keeps ops holds writing
        replace member : item ∈ itemList written.openItems := items ▸ member
        dsimp only at ran
        split at ran
        · exact standFired_keeps ops holds member ‹item.site = _› reservable repeatable (clear _) stand ran
        split at ran
        · cases ran
          split
          · exact ops.insideStand _ _ _ _ _ holds member ‹item.site = _› linked
          · exact ops.insideBegin _ _ _ _ _ holds member ‹item.site = _› start linked
        · rcases afterFiring_cases written item with same | same | ⟨detail, timed, same⟩ <;> rw [same] at ran <;>
            split at ran <;> cases ran
          · exact ops.bareBegin _ _ _ _ _ holds member linked
          · exact ops.bareBegin _ _ _ _ _ holds member linked
          · exact ops.closeCancelBegin _ _ _ _ _ holds member ‹item.site = _› linked
          · exact ops.closeBegin _ _ _ _ _ holds member ‹item.site = _› start linked
          · exact ops.reopenCancelBegin _ _ _ _ _ _ holds member timed ‹item.site = _› reservable repeatable linked
          · exact ops.reopenBegin _ _ _ _ _ _ holds member timed ‹item.site = _› start reservable repeatable linked
    · cases ran
  · cases ran
  · rename_i host site
    split at ran
    · split at ran
      · unfold Feature.Subscriptions.fireDelivery at ran
        split at ran
        · rename_i target detail found
          cases ran
          obtain ⟨present, signalled⟩ := deliveryTarget_some found
          exact ops.deliver _ _ _ _ _ holds member site present (by rw [signalled]; rfl)
        · cases ran
          exact ops.closeComplete _ _ _ _ holds member (by rw [site]; nofun)
            (fun _ same => by cases same; exact nofun)
      · cases ran
    · cases ran

/-! ## Checks a well-formed state never reaches

What `Laws.State.ItemsSited` says of where an open item's kind, site and job phase stand makes some of
`Feature.Subscriptions`' invariant failures unreachable; the code keeps each check. -/

/-- A `before` job's flow ends at its element (`JobPhase.Stands`), so its run begins the element afresh, unless it is a
boundary's (R-37): `job-arrival-elsewhere` is unreachable from a well-formed state. -/
theorem fireJob_before {ctx : Ctx} {state : State} {item : OpenItem} {job : JobDetail} {incoming : Option FlowId}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (found : item.kind.view.job = some job) (phase : job.phase = .before incoming)
    (unbounded : ctx.program.boundary? item.element = none) :
    Feature.Subscriptions.fireJob ctx item job state =
      .ok (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
        (.begin { element := item.element, scope := item.scope, incoming })) := by
  obtain ⟨_, stands⟩ := Laws.State.job_stands formed member found
  unfold Feature.Subscriptions.fireJob
  rw [phase] at stands ⊢
  have ends := (Laws.State.stands_before.mp stands).2
  cases incoming with
  | none => simp [unbounded]
  | some flow => simp [ends flow rfl, unbounded]

/-- A `finish` job's element has no outgoing flow (`JobPhase.Stands`), so its run completes its anchor by none:
`job-finish-with-outflow` is unreachable from a well-formed state. -/
theorem fireJob_finish {ctx : Ctx} {state : State} {item : OpenItem} {job : JobDetail}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (found : item.kind.view.job = some job) (phase : job.phase = .finish) :
    Feature.Subscriptions.fireJob ctx item job state =
      .ok ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)) := by
  obtain ⟨_, stands⟩ := Laws.State.job_stands formed member found
  unfold Feature.Subscriptions.fireJob
  rw [phase] at stands ⊢
  simp [(Laws.State.stands_finish.mp stands).2]

/-- A Compensation Event Sub-Process's job (R-07) stands in a context entered for its handler (`JobPhase.Stands`), so its
key is a child key of the run's and its run begins the handler there, continuing into that run: `job-handler-without-run` and
`job-handler-elsewhere` are unreachable from a well-formed state. -/
theorem fireJob_handler {ctx : Ctx} {state : State} {item : OpenItem} {job : JobDetail}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (found : item.kind.view.job = some job) (phase : job.phase = .handler) :
    ∃ run, item.scope.parent? = some run ∧ Feature.Subscriptions.fireJob ctx item job state =
      .ok (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
        (.begin { element := item.element, scope := item.scope
                  continuation := .compensation (state.publishedIn ctx.program run) })) := by
  obtain ⟨_, stands⟩ := Laws.State.job_stands formed member found
  rw [phase] at stands
  obtain ⟨segment, top, named⟩ := Option.map_eq_some_iff.mp (Laws.State.stands_handler.mp stands).2
  obtain ⟨rest, below⟩ := List.head?_eq_some_iff.mp top
  have above := Laws.State.ScopeOccurrenceId.parent?_up below
  refine ⟨_, above, ?_⟩
  unfold Feature.Subscriptions.fireJob
  rw [phase]
  simp only [above, top, named, beq_self_eq_true, ite_true]

/-- A job's site numbers on the job counter and an instance's job on its element's own (`JobPhase.Stands`), so `fireJob`
never meets the `staged` phase there:
`job-instance-at-job-site` is unreachable from a well-formed state (R-01). -/
theorem fireJob_unstaged {program : Program} {state : State} {item : OpenItem} {job : JobDetail}
    (formed : Laws.State.WellFormed program state) (member : item ∈ itemList state.openItems) (site : item.site = .job)
    (found : item.kind.view.job = some job) : job.phase ≠ .staged := by
  obtain ⟨_, stands⟩ := Laws.State.job_stands formed member found
  intro phase
  exact Laws.State.role_element_ne_job (Laws.State.stands_staged.mp (phase ▸ stands)).1 (by rw [site, Laws.State.role_job])

/-- A job's site holds no Signal delivery job (`Laws.State.SiteFits`), which stands at its own `delivery` site, so
`fireJob` never meets the `delivery` phase there: `job-delivery-at-job-site` is unreachable from a well-formed state (R-35). -/
theorem fireJob_undelivered {program : Program} {state : State} {item : OpenItem} {job : JobDetail}
    (formed : Laws.State.WellFormed program state) (member : item ∈ itemList state.openItems) (site : item.site = .job)
    (found : item.kind.view.job = some job) : job.phase ≠ .delivery := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨held, kind, phase⟩ := fits
  rw [kind, Laws.State.job_view] at found
  cases found
  exact phase

/-- The occurrence a Signal delivery job hangs on is begun in its item's scope occurrence: an arm's gateway is its host
(`Laws.State.Owned.attachments`), and a catch Event's own wait for a Signal waits on its begun anchor
(`Laws.State.Worked`, `Laws.State.Owned.itemOccurrences`). So both `delivery-host-unbegun` checks of
`Feature.Subscriptions.scheduleDelivery` are unreachable from a well-formed state (R-35). -/
theorem scheduleDelivery_hosted {program : Program} {state : State} {item : OpenItem} {host : OccurrenceId}
    (formed : Laws.State.WellFormed program state) (member : item ∈ itemList state.openItems)
    (site : item.site = .arm host ∨ item.site = .wait ∧ item.kind.view.signal.isSome = true ∧ host = item.id.occurrence) :
    ∃ held, state.occurrence? host = some held ∧ held.begun = true ∧ held.scope = item.scope := by
  rcases site with armed | ⟨waited, signalled, rfl⟩
  · obtain ⟨held, present, rfl, hung⟩ :=
      formed.owned.attachments item member host (by rw [Laws.State.openItem_attachedTo_def, armed, Laws.State.host?_arm])
    exact ⟨held, Laws.State.occurrence?_of_mem formed.distinct.occurrencesKeyed present, hung⟩
  · obtain ⟨held, present, named, same⟩ := formed.owned.itemOccurrences item member
    refine ⟨held, named ▸ Laws.State.occurrence?_of_mem formed.distinct.occurrencesKeyed present, ?_, same.2⟩
    exact formed.worked item member (.inr ⟨waited, signalled⟩) held present named

/-- An open item's anchor stands (`Laws.State.Owned.itemOccurrences`), so an instance's job finds its held
reservation: `job-instance-without-anchor` is unreachable from a well-formed state (R-01). -/
theorem fireInstance_anchored {program : Program} {state : State} {item : OpenItem}
    (formed : Laws.State.WellFormed program state) (member : item ∈ itemList state.openItems) :
    (state.occurrence? item.id.occurrence).isSome = true := by
  obtain ⟨occurrence, present, named, -⟩ := formed.owned.itemOccurrences item member
  rw [Laws.State.occurrence?_find formed.distinct.occurrencesKeyed]
  exact List.find?_isSome.mpr ⟨occurrence, present, by simp [named]⟩

/-- A timeout listener's Timer stands at an Activity (`SiteFits`), whose firing `Step.fireItem` hands to `Feature.Work`, so
`trigger`'s arm at that site is unreachable from a well-formed state. -/
theorem timeout_activity {program : Program} {state : State} {item : OpenItem} {task : OccurrenceId} {listener : String}
    (formed : Laws.State.WellFormed program state) (member : item ∈ itemList state.openItems) (site : item.site = .timeout task listener) :
    ((program.element? item.element).bind (·.activity?)).isSome = true ∧ item.kind.view.timer.isSome = true := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨timer, kind⟩ := fits.1
  exact ⟨fits.timesOut.activity, by rw [kind, Laws.State.timer_view]; rfl⟩

/-! ## A fired item's site finds its subscription

What `Laws.State.SiteFits` says of an open item makes `trigger-without-subscription` unreachable from a well-formed
state at every site; the code keeps each check. A wait's firing reaches `trigger` only for a subscription's kind
(`Laws.State.Subscribed`) off an Activity (`Step.fireItem`), and a start's is found under identifiers the program keeps
distinct (`Laws.MultiInstance.IdsUnique.headers`, the model premise). -/

/-- A job's site holds a job, so its firing runs it when due. -/
theorem trigger_job {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (site : item.site = .job) :
    ∃ job, item.kind.view.job = some job ∧ Feature.Subscriptions.trigger hooks ctx item fired state =
      if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
      else if Feature.Subscriptions.jobDue fired job.dueMs state then Feature.Subscriptions.fireJob ctx item job state
      else .error (.rejected "job-not-due") := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨job, same, -⟩ := fits
  have found : item.kind.view.job = some job := by rw [same]; exact Laws.State.job_view job
  refine ⟨job, found, ?_⟩
  unfold Feature.Subscriptions.trigger
  simp only [site, found]

/-- A boundary's site declares a boundary, so its firing fires it on its host. -/
theorem trigger_boundary {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} {host : OccurrenceId} (formed : Laws.State.WellFormed ctx.program state)
    (member : item ∈ itemList state.openItems) (site : item.site = .boundary host) :
    ∃ found : Element × Boundary, ctx.program.boundary? item.element = some found ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else Feature.Subscriptions.fireBoundary hooks ctx found.2 host item fired state := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨found, bounded⟩ := Option.isSome_iff_exists.mp fits.2.1
  refine ⟨found, bounded, ?_⟩
  unfold Feature.Subscriptions.trigger
  simp only [site, bounded]

/-- An Event-Based Gateway arm's site declares a catch Event, so its firing fires it and completes the gateway, or, a
Signal thrown with `camunda:async`, opens its delivery job (R-35). -/
theorem trigger_arm {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} {gateway : OccurrenceId} (formed : Laws.State.WellFormed ctx.program state)
    (member : item ∈ itemList state.openItems) (site : item.site = .arm gateway) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else if Feature.Subscriptions.scheduledSignal fired then Feature.Subscriptions.scheduleDelivery item gateway state
        else Feature.Subscriptions.fireCatch hooks ctx subscription (some gateway) item fired state := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨subscription, caught⟩ := Option.isSome_iff_exists.mp fits.2.1
  refine ⟨subscription, caught, ?_⟩
  unfold Feature.Subscriptions.trigger
  simp only [site]
  rw [show (((ctx.program.element? item.element).bind (·.event?)).bind fun (_, event) => event.catch?) = some subscription
    from caught]

/-- `trigger_wait` from the item's site fit alone, which a state the queue was taken off holds of the same items. -/
theorem trigger_waitFits {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} (fits : Laws.State.SiteFits ctx.program item.site item.kind item.element)
    (site : item.site = .wait) (subscribed : Laws.State.Subscribed item.kind)
    (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else if Feature.Subscriptions.scheduledSignal fired then
          Feature.Subscriptions.scheduleDelivery item item.id.occurrence state
        else Feature.Subscriptions.fireCatch hooks ctx subscription none item fired state := by
  rw [site] at fits
  have declared : Laws.State.Declares ctx.program .wait item.element := by
    rcases fits.2 subscribed with active | declared
    · rw [unactive] at active; cases active
    · exact declared
  obtain ⟨subscription, caught⟩ := Option.isSome_iff_exists.mp declared
  refine ⟨subscription, caught, ?_⟩
  unfold Feature.Subscriptions.trigger
  simp only [site]
  rw [show (((ctx.program.element? item.element).bind (·.event?)).bind fun (_, event) => event.catch?) = some subscription
    from caught]

/-- A catch Event's own wait, fired for a subscription's kind off an Activity, declares a catch Event, so its firing
fires it, or, a Signal thrown with `camunda:async`, opens its delivery job (R-35). -/
theorem trigger_wait {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (site : item.site = .wait) (subscribed : Laws.State.Subscribed item.kind)
    (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else if Feature.Subscriptions.scheduledSignal fired then
          Feature.Subscriptions.scheduleDelivery item item.id.occurrence state
        else Feature.Subscriptions.fireCatch hooks ctx subscription none item fired state :=
  trigger_waitFits (formed.sited item member).2.2.2 site subscribed unactive

/-- An Event Sub-Process start's site declares a start whose header names its Event Sub-Process, which
`Program.element?` finds under identifiers the program keeps distinct, so its firing begins it. -/
theorem trigger_start {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} (formed : Laws.State.WellFormed ctx.program state)
    (headers : (ctx.program.elements.map (·.header.id)).Nodup) (member : item ∈ itemList state.openItems)
    (site : item.site = .start) :
    ∃ eventSubProcess, ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) = some eventSubProcess ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else Feature.Subscriptions.fireEventStart hooks ctx eventSubProcess item fired state := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨start, startIn, named, parented⟩ := fits.2
  have located : ctx.program.element? item.element = some start :=
    Laws.IL.element?_unique startIn named fun other otherIn same =>
      Laws.State.nodup_map_eq headers otherIn startIn (same.trans named.symm)
  obtain ⟨eventSubProcess, parent⟩ := Option.isSome_iff_exists.mp parented
  have found : ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) = some eventSubProcess := by
    rw [located]; exact parent
  refine ⟨eventSubProcess, found, ?_⟩
  unfold Feature.Subscriptions.trigger
  simp only [site]
  rw [show (((ctx.program.element? item.element).bind (·.start?)).bind fun (header, _) => header.parent) = some eventSubProcess
    from found]

/-! ## A queued firing's and a delivery's wait

A `Signal.fire` reaches `Feature.Subscriptions.trigger` through `Step.fireItem` once `Step` takes it off a well-formed
queue (`Laws.State.Popped`, as `Laws.Step.signal_keeps` does) and finds an open item under its key
(`Laws.Step.dispatchSignal_fire`). A wait holds no job (`Laws.State.SiteFits`), and an Activity's wait goes to
`triggerActivity` (`Laws.Step.fireItem_trigger`), so `trigger` reads a wait only off a catch Event, whose kind the
queue's `Laws.State.FireSound` makes a subscription's (`Proofs.Step.dispatchFire_wait`). A delivery fires the item its
Message channel or Signal names, a subscription's kind too. -/

/-- The item a firing taken off a well-formed queue finds at a wait fits its site and is of a subscription's kind. -/
theorem popped_fire_subscribed {program : Program} {key : ItemKey} {fired : Fired} {state : State} {item : OpenItem}
    (popped : Laws.State.Popped (Laws.State.WellFormed program) (.fire key fired) state)
    (found : state.openItems[key]? = some item) (site : item.site = .wait) :
    Laws.State.SiteFits program item.site item.kind item.element ∧ Laws.State.Subscribed item.kind := by
  obtain ⟨queue, unit, formed, taken⟩ := popped
  obtain ⟨heads, rfl⟩ := taken
  have member : item ∈ itemList queue.openItems := Laws.State.mem_itemList.mpr ⟨key, found⟩
  have fits := (formed.sited item member).2.2.2
  refine ⟨fits, ((formed.queue.fires key fired (Laws.State.mem_allSignals_of heads)).1.2 item member
    (formed.distinct.items key item found)).subscribed ?_⟩
  rw [site] at fits
  exact fits.1

/-- A delivery's item at a wait off no Activity has its catch Event, which `trigger` fires. -/
theorem trigger_delivered_wait {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {data : DeliveryInput}
    {state : State} {item : OpenItem} {fired : Fired} (formed : Laws.State.WellFormed ctx.program state)
    (ran : Feature.Subscriptions.delivered ctx data state = .ok (item, fired)) (site : item.site = .wait)
    (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else if Feature.Subscriptions.scheduledSignal fired then
          Feature.Subscriptions.scheduleDelivery item item.id.occurrence state
        else Feature.Subscriptions.fireCatch hooks ctx subscription none item fired state :=
  have member : item ∈ itemList state.openItems := (delivered_found ran).elim Laws.Hooks.item?_mem Laws.Hooks.item?_mem
  have subscribed : Laws.State.Subscribed item.kind := (delivered_found ran).elim
    (fun found => .inl (Laws.Hooks.item?_view found)) fun found => .inr (.inl (Laws.Hooks.item?_view found))
  trigger_wait formed member site subscribed unactive

/-! ## A firing fits its item

Every pair `Step.fireItem` hands on fits (`Laws.State.FiredFits`): a queued firing by `Laws.State.FireSound`
(`popped_fire_fits`), a delivery by the lookup that finds its item (`delivered_fits`), a Timer input's by its own
(`Proofs.Step.timerFire_fits`). A fitted pair takes no arm of `Feature.Subscriptions.admitFiring` whose detail is missing,
since a job stands only at a job's site (`Laws.State.SiteFits`) and `trigger` refuses an exhausted item first, and a job's
site is fired only by a Timer's fire: `not-a-timer`, `not-a-message-subscription`,
`not-a-signal-subscription`, `not-a-conditional-subscription` and a non-Timer `job-not-due` (`job_fired`) are unreachable
from a well-formed state; the code keeps each check. -/

/-- The item a firing taken off a well-formed queue finds waits for it. -/
theorem popped_fire_fits {program : Program} {key : ItemKey} {fired : Fired} {state : State} {item : OpenItem}
    (popped : Laws.State.Popped (Laws.State.WellFormed program) (.fire key fired) state)
    (found : state.openItems[key]? = some item) : Laws.State.FiredFits fired item.kind := by
  obtain ⟨queue, unit, formed, taken⟩ := popped
  obtain ⟨heads, rfl⟩ := taken
  exact (formed.queue.fires key fired (Laws.State.mem_allSignals_of heads)).1.2 item
    (Laws.State.mem_itemList.mpr ⟨key, found⟩) (formed.distinct.items key item found)

/-- A delivery's item waits for what it delivers: a Message's channel, or a Signal's address, by a Signal trigger. -/
theorem delivered_fits {ctx : Ctx} {data : DeliveryInput} {state : State} {item : OpenItem} {fired : Fired}
    (ran : Feature.Subscriptions.delivered ctx data state = .ok (item, fired)) : Laws.State.FiredFits fired item.kind := by
  unfold Feature.Subscriptions.delivered at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact Laws.Hooks.item?_view ‹_›
    | exact ⟨Laws.Hooks.item?_view ‹_›, _, _, ‹_›⟩
    | simp_all

/-- A job's site, fired by what its job waits for, is fired by a Timer's fire, so `trigger_job`'s `jobDue` refuses it only
when not due at that time: `job-not-due` is unreachable for any other firing. -/
theorem job_fired {ctx : Ctx} {state : State} {item : OpenItem} {fired : Fired}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (site : item.site = .job) (fits : Laws.State.FiredFits fired item.kind) : ∃ at_, fired = .timer at_ := by
  have placed := (formed.sited item member).2.2.2
  rw [site] at placed
  obtain ⟨job, jobbed, -⟩ := placed
  rw [jobbed] at fits
  exact Laws.State.job_fired fits

/-- An item `trigger` does not refuse as exhausted holds no Timer whose incident is open. -/
theorem unexhausted_timer {view : WaitView} {timer : TimerDetail}
    (live : Feature.Subscriptions.retriesExhausted view = false) (timed : view.timer = some timer) :
    timer.incidentOpen = false := by
  unfold Feature.Subscriptions.retriesExhausted at live
  simp only [timed, Bool.or_eq_false_iff, Option.any_some] at live
  exact live.2

/-- A Timer's fire on an item that names its deadline admits it when due. -/
theorem admitFiring_timer {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {subscription : Subscription}
    {item : OpenItem} {state : State} {at_ deadlineMs : Nat} (dated : item.kind.view.deadlineMs = some deadlineMs) :
    Feature.Subscriptions.admitFiring hooks ctx subscription item (.timer at_) state =
      if at_ == deadlineMs && deadlineMs ≤ state.logicalTimeMs then .ok (state, [])
      else .error (.rejected "timer-not-due") := by
  unfold Feature.Subscriptions.admitFiring
  simp only [dated]

/-- A Message's delivery on an item that waits for a Message checks its channel, correlation and payload. -/
theorem admitFiring_message {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx}
    {subscription : Subscription} {item : OpenItem} {state : State} {delivery : DeliveryInput} {channel : MessageChannel}
    (waits : item.kind.view.channel = some channel) :
    Feature.Subscriptions.admitFiring hooks ctx subscription item (.message delivery) state = (do
      admitValues ctx.program.options.bounds delivery.payload.toList
      if delivery.trigger.channel? != some channel then .error (.rejected "message-channel-mismatch")
      else do
        let correlated ← hooks.correlationAccepts ctx state item.scope subscription.trigger delivery.correlation
        if !correlated then .error (.rejected "message-correlation-mismatch")
        else
          let mapped ← match item.kind.view.payload, delivery.payload with
            | true, some payload =>
              Feature.Subscriptions.payloadBindings ctx state.logicalTimeMs subscription.outputs payload
            | true, none => .error (.rejected "message-payload-required")
            | false, some _ => .error (.rejected "message-payload-not-accepted")
            | false, none => .ok []
          admitValues ctx.program.options.bounds (delivery.variables.map (·.2))
          .ok (state, mapped ++ delivery.variables)) := by
  unfold Feature.Subscriptions.admitFiring
  simp only [waits]
  rfl

/-- A Signal's firing by a Signal trigger on an item that waits for a Signal checks its address and payload. -/
theorem admitFiring_signal {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {subscription : Subscription}
    {item : OpenItem} {state : State} {firing : SignalFiring} {detail : SignalWaitDetail} {address : SignalAddress}
    {reach : SignalReach} (waits : item.kind.view.signal = some detail) (trigger : firing.trigger = .signal address reach) :
    Feature.Subscriptions.admitFiring hooks ctx subscription item (.signal firing) state =
      if !address.matches detail.address then .error (.rejected "unknown-signal-subscription")
      else if firing.payload.isSome then .error (.rejected "signal-payload-not-accepted")
      else (state, ·) <$> Feature.Subscriptions.signalVariables ctx firing.variables := by
  unfold Feature.Subscriptions.admitFiring
  simp only [waits, trigger, Feature.Subscriptions.signalDelivered]

/-- A Conditional's firing on an item that waits for a Conditional admits it. -/
theorem admitFiring_condition {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx}
    {subscription : Subscription} {item : OpenItem} {state : State} {write : Option WriteEvent}
    (waits : item.kind.view.conditional.isSome = true) :
    Feature.Subscriptions.admitFiring hooks ctx subscription item (.condition write) state = .ok (state, []) := by
  unfold Feature.Subscriptions.admitFiring
  simp only [waits, ite_true]

/-- Only a Cancel trigger catches a raised Cancel (`Feature.Subscriptions.catches`). -/
theorem catches_cancel {trigger : Trigger} (caught : (Feature.Subscriptions.catches .cancel trigger).isSome = true) :
    trigger = .cancel := by
  unfold Feature.Subscriptions.catches at caught
  split at caught <;> simp_all [Feature.Subscriptions.errorFacts?, Feature.Subscriptions.escalationCode?]

/-- A Compensation start interrupts nothing, whatever `isInterrupting` it declares (BPMN 2.0.2 Table 10.87,
`Feature.Subscriptions.startInterrupts`). -/
theorem startInterrupts_compensation {start : Subscription} {declared : Bool}
    (compensates : start.trigger = .compensation) : Feature.Subscriptions.startInterrupts start declared = false := by
  unfold Feature.Subscriptions.startInterrupts
  rw [compensates]

/-- A host's withdrawal region is everything inside the scope occurrences the host owns, in scope key order, wherever
the owner index indexes the scope occurrences (`Laws.State.ownedBy_eq`). -/
theorem region_host {state : State} (indexed : Laws.State.OwnersIndexed state) (occurrence : OccurrenceId) :
    Feature.Subscriptions.Withdrawal.region state (.host occurrence) =
      (state.scopes.filter (·.occurrence == some occurrence)).flatMap fun scope => state.inside scope.id := by
  rw [Feature.Subscriptions.Withdrawal.region, Laws.State.ownedBy_eq indexed]

/-! ## Offering a write by index (DC21)

`Feature.Subscriptions.writeCandidates` reads the open items a write is offered to off the element and attachment indexes;
`offered_eq` proves it the filter of every open item it replaces, in the same key order, in every well-formed state. -/

section Offered

open Kernel.Laws.State

/-- What `inSubtree`'s walk (`climbsTo`) accepts lies within the owner's key: it climbs parent links, each a key's parent. -/
theorem climbsTo_within {s : State} {w : ScopeOccurrenceId} :
    ∀ fuel x, State.climbsTo s w fuel x = true → State.atOrBelow w x = true
  | 0, _, walked => by simp [climbsTo_zero] at walked
  | fuel + 1, x, walked => by
    rw [climbsTo_succ] at walked
    split at walked
    · rename_i same
      rw [beq_iff_eq.mp same, atOrBelow_def]
      simp
    · split at walked
      · cases walked
      · split at walked
        · rename_i parent found
          obtain ⟨entry, at_, link⟩ := Option.bind_eq_some_iff.mp found
          have named := (scopeOf?_some at_).2
          have up : x.parent? = some parent := by rw [← named]; exact link
          exact atOrBelow_child up (climbsTo_within fuel parent walked)
        · cases walked

theorem inSubtree_within {s : State} {w x : ScopeOccurrenceId} (walked : State.inSubtree s w x = true) :
    State.atOrBelow w x = true :=
  climbsTo_within _ _ (inSubtree_def s w x ▸ walked)

/-- An open item of a Conditional element whose trigger passes the write, keyed within the write's scope occurrence, is
among `conditionalWithin`'s keys, wherever the element index indexes the open items. -/
theorem mem_conditionalWithin {ctx : Ctx} {s : State} {write : WriteEvent} (ready : RangeKeyed s)
    (indexed : ElementsIndexed s) {k : ItemKey} {item : OpenItem} (found : s.openItems[k]? = some item)
    {trigger : ConditionTrigger} (condition : Feature.Subscriptions.conditionOf? ctx item.element = some trigger)
    (passed : Feature.Subscriptions.passes trigger write = true) (within : State.atOrBelow write.scope item.scope = true) :
    k ∈ Feature.Subscriptions.conditionalWithin ctx s write := by
  have member : k ∈ s.elements.getD item.element.value ∅ :=
    (indexed.members _ k).mpr (by simp [namedIn, found, Laws.State.byElement_def])
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at member
  cases at_ : s.elements[item.element.value]? with
  | none => simp [at_] at member
  | some inner =>
    rw [at_, Option.getD_some] at member
    unfold Feature.Subscriptions.conditionalWithin
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
    refine mem_foldl_grows _ (fun acc b held => ?_) _ _
      (.inr ⟨(item.element.value, inner), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr at_, fun acc => ?_⟩)
    · split
      · split
        · exact (mem_foldl_insert _).mpr (.inr held)
        · exact held
      · exact held
    · have element : ({ value := item.element.value } : ElementId) = item.element := rfl
      dsimp only
      rw [element, condition]
      simp only [passed, ite_true]
      refine (mem_foldl_insert _).mpr (.inl ?_)
      rw [Range.rangeKeys_eq_filter _ (itemWithin_interval write.scope), List.mem_filter, Range.mem_keys]
      refine ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member, ?_⟩
      rw [ready.item_scope found]
      exact within

/-- `candidateKeys` holds `conditionalWithin`'s keys. -/
theorem conditionalWithin_offered {ctx : Ctx} {s : State} {write : WriteEvent} {k : ItemKey}
    (held : k ∈ Feature.Subscriptions.conditionalWithin ctx s write) : k ∈ Feature.Subscriptions.candidateKeys ctx s write := by
  unfold Feature.Subscriptions.candidateKeys
  split
  · exact (mem_foldl_insert_id _).mpr (.inr held)
  · exact held

/-- **Offering a write by index** (`Feature.Subscriptions.writeCandidates`) offers it to today's filter of the open items, in
the same key order, in every well-formed state: an item whose home scope lies in the write's subtree is keyed within the
write's scope occurrence, or is attached to the occurrence that owns it or is its own (`Owned.attachments`,
`Owned.itemOccurrences`, `OwnedBelow`). -/
theorem offered_eq {program : Program} (ctx : Ctx) {s : State} (formed : WellFormed program s) (write : WriteEvent) :
    Feature.Subscriptions.writeCandidates ctx s write = (itemList s.openItems).filterMap (Feature.Subscriptions.offer ctx s write) := by
  unfold Feature.Subscriptions.writeCandidates
  apply keys_filterMap_complete
  intro k item found selected
  have ready := formed.rangeKeyed
  have listed : item ∈ itemList s.openItems := mem_itemList.mpr ⟨k, found⟩
  have keyed : item.id = k := formed.distinct.items k item found
  obtain ⟨trigger, condition, passed, walked⟩ : ∃ trigger, Feature.Subscriptions.conditionOf? ctx item.element = some trigger ∧
      Feature.Subscriptions.passes trigger write = true ∧
      State.inSubtree s write.scope (Feature.Subscriptions.homeScope s item) = true := by
    unfold Feature.Subscriptions.offer Feature.Subscriptions.itemCondition? at selected
    cases c : Feature.Subscriptions.conditionOf? ctx item.element with
    | none => simp [c] at selected
    | some trigger =>
      simp only [c, Option.bind_some] at selected
      split at selected
      · rename_i both
        simp only [Bool.and_eq_true] at both
        exact ⟨trigger, rfl, both.1, both.2⟩
      · simp at selected
  have byRange := fun (within : State.atOrBelow write.scope item.scope = true) =>
    conditionalWithin_offered (mem_conditionalWithin ready formed.elements found condition passed within)
  -- The occurrence the item's home scope is looked up from stands in the item's scope occurrence.
  obtain ⟨occurrence, present, named, placed⟩ : ∃ occurrence ∈ s.occurrences,
      occurrence.id = Feature.Subscriptions.homeOwner item ∧ occurrence.scope = item.scope := by
    unfold Feature.Subscriptions.homeOwner
    cases hung : item.attachedTo with
    | none =>
      obtain ⟨occurrence, present, named, rest⟩ := formed.owned.itemOccurrences item listed
      exact ⟨occurrence, present, named, rest.2⟩
    | some host =>
      obtain ⟨occurrence, present, named, rest⟩ := formed.owned.attachments item listed host hung
      exact ⟨occurrence, present, named, rest.2⟩
  simp only [Feature.Subscriptions.homeScope, ownScope_eq] at walked
  cases local_ : (s.ownedBy (Feature.Subscriptions.homeOwner item)).find? (·.calledInstance.isNone) with
  | none =>
    rw [local_] at walked
    exact byRange (inSubtree_within walked)
  | some entry =>
    rw [local_] at walked
    simp only [Option.map_some, Option.getD_some] at walked
    have within := inSubtree_within walked
    obtain ⟨inScopes, owner⟩ := mem_ownedBy (List.mem_of_find?_eq_some local_)
    by_cases same : entry.id = write.scope
    · have stands : s.scopeOf? write.scope = some entry := by
        rw [← same]; exact scopeOf?_of_mem formed.distinct.scopesKeyed inScopes
      unfold Feature.Subscriptions.candidateKeys
      rw [stands, Option.bind_some, owner]
      refine (mem_foldl_insert_id _).mpr (.inl ?_)
      refine List.mem_map.mpr ⟨item, List.mem_append.mpr ?_, keyed⟩
      unfold Feature.Subscriptions.homeOwner
      cases hung : item.attachedTo with
      | none =>
        rw [Laws.Hooks.ownItems_eq_filter formed.distinct.items]
        exact .inr (List.mem_filter.mpr ⟨listed, by simp⟩)
      | some host =>
        rw [attachedItems_eq formed.attached]
        exact .inl (List.mem_filter.mpr ⟨listed, by simp [hung]⟩)
    · have link := formed.ownedBelow entry inScopes occurrence present (by rw [owner, named])
      have up : entry.id.parent? = some item.scope := by rw [← placed]; exact link
      exact byRange (atOrBelow_parent up within same)

end Offered


/-! ## What a subscription opens with reads only the names its trigger declares -/

open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

section Reads

variable {ctx : Ctx} {context : EvalContext} {variables : List (String × Value)}

/-- **What a subscription waits for reads only `armingReads`**, its Timer value in one context and its name in the other,
and a Timer's job priority (`Arming.jobPriority`, R-43) what its source reads in the first. -/
theorem waitKind_reads (declared : Declared ctx) {values names : EvalContext} {own outer : List (String × Value)} {repeats : Bool}
    {priority : Option ValueSource} {subscription : Subscription}
    (inside : SameAt (armingReads subscription.trigger) values.variables own)
    (around : SameAt (armingReads subscription.trigger) names.variables outer)
    (priced : SameAt (valuesRead priority.toList) values.variables own) :
    Feature.Subscriptions.waitKind ctx
        { values := { values with variables := own }, names := { names with variables := outer }, repeats, jobPriority := priority }
        subscription =
      Feature.Subscriptions.waitKind ctx { values, names, repeats, jobPriority := priority } subscription := by
  -- `unfold`, not `simp only [waitKind]`, whose generated equations name several wait kinds in one claim (KD8).
  unfold Feature.Subscriptions.waitKind
  cases trigger : subscription.trigger with
  | timer payload =>
    rw [trigger] at inside
    have text : Feature.Subscriptions.timerText ctx { values with variables := own } payload.schedule.value =
        Feature.Subscriptions.timerText ctx values payload.schedule.value := by
      have read := Laws.IL.armingReads_timer inside
      cases value : payload.schedule.value with
      | literal => rfl
      | expression body =>
        rw [value] at read
        simp only [Feature.Subscriptions.timerText, declared.expression read.computed]
    have evaluated := Laws.Hooks.jobPriority_reads declared priced
    cases schedule : payload.schedule <;> rw [schedule] at text <;> simp only [Laws.IL.schedule_value] at text <;>
      simp only [Feature.Subscriptions.timerDetail, schedule, text, evaluated]
  | message payload =>
    rw [trigger] at around
    have name : Feature.Subscriptions.resolveName ctx { names with variables := outer } payload.name =
        Feature.Subscriptions.resolveName ctx names payload.name := by
      cases found : payload.name with
      | none => rfl
      | some value =>
        cases value with
        | literal => rfl
        | expression body =>
          have read := (Laws.IL.armingReads_message around found).computed
          simp only [Feature.Subscriptions.resolveName, declared.expression read]
    simp only [name]
  | signal payload =>
    rw [trigger] at around
    have address : Feature.Subscriptions.signalAddress ctx { names with variables := outer } payload =
        Feature.Subscriptions.signalAddress ctx names payload := by
      cases found : payload.name with
      | none =>
        simp only [Feature.Subscriptions.signalAddress, found]
        cases ctx.program.options.signalNames <;> cases payload.signalRef <;> rfl
      | some value =>
        cases value with
        | literal =>
          simp only [Feature.Subscriptions.signalAddress, found]
          cases ctx.program.options.signalNames <;> cases payload.signalRef <;> rfl
        | expression body =>
          have read := (Laws.IL.armingReads_signal around found).computed
          simp only [Feature.Subscriptions.signalAddress, found]
          cases ctx.program.options.signalNames <;> cases payload.signalRef <;> simp only [declared.expression read]
    simp only [address]
  | condition | error | escalation | compensation | cancel | unlisted => rfl

end Reads

/-! ## What a firing takes

What stands no longer once a subscription fired (`trigger_takes`): an intermediate catch's item, an Event-Based Gateway
with every arm of it, and an interrupted host with every boundary on it, at once and not only when the host's queued
cancellation runs. With `Laws.Propagation.throwSignal_reaches`, that a throw fires every open receiver of its State, this
is the kernel's side of what admission takes a Signal broadcast to leave standing (`Laws.Flow.Taken`). -/

/-- Every item open in `after` was open in `before`. -/
def ItemsWithin (before after : State) : Prop :=
  ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems

theorem ItemsWithin.trans {one two three : State} (first : ItemsWithin one two) (second : ItemsWithin two three) :
    ItemsWithin one three := fun item inside => first item (second item inside)

theorem itemsWithin_signal (s : State) (signal : Signal) : ItemsWithin s (s.signal signal) := fun _ inside => by
  rwa [Laws.State.signal_eq] at inside

theorem itemsWithin_withdrawInside (s : State) (scope : ScopeOccurrenceId) : ItemsWithin s (s.withdrawInside scope) :=
  fun item inside => by
    rw [Laws.State.withdrawInside_eq] at inside
    simp only [Laws.State.mem_itemList, Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at inside ⊢
    obtain ⟨key, found, -⟩ := inside
    exact ⟨key, found⟩

theorem itemsWithin_withdrawHeld (s : State) (scope : ScopeOccurrenceId) : ItemsWithin s (s.withdrawHeld scope) :=
  fun item inside => by rw [Laws.State.withdrawHeld_def, Laws.State.dropHeld_eq] at inside; exact inside

theorem itemsWithin_withdrawHeldOf (s : State) (id : OccurrenceId) : ItemsWithin s (s.withdrawHeldOf id) :=
  fun item inside => by
    rw [Laws.State.withdrawHeldOf_def] at inside
    generalize s.ownedBy id = scopes at inside
    induction scopes generalizing s with
    | nil => exact inside
    | cons first rest ih => exact itemsWithin_withdrawHeld s first.id item (ih _ inside)

theorem itemsWithin_withdrawHost (s : State) (scope : ScopeOccurrenceId) : ItemsWithin s (s.withdrawHost scope) := by
  rcases Laws.State.withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
  · exact fun _ inside => inside
  · exact fun _ inside => Laws.State.disarm_items s host inside

/-- Closing one item, or all of one occurrence, keeps the ranges keyed: it only drops items. -/
theorem rangeKeyed_closeItem {s : State} (ready : Laws.State.RangeKeyed s) (id : ItemKey) :
    Laws.State.RangeKeyed (s.closeItem id) := by
  rw [Laws.State.closeItem_eq]
  exact ⟨ready.scopes, ready.occurrences, ready.occurrenceScopes, Laws.State.keyedBy_erase ready.items id,
    fun item inside => ready.itemScopes item ((Laws.State.mem_itemList_erase ready.items).mp inside).1, ready.held⟩

theorem rangeKeyed_closeOwnItems {s : State} (ready : Laws.State.RangeKeyed s) (id : OccurrenceId) :
    Laws.State.RangeKeyed (s.closeOwnItems id) := by
  rw [Laws.State.closeOwnItems_eq _ _ ready.items]
  exact ⟨ready.scopes, ready.occurrences, ready.occurrenceScopes, Laws.State.keyedBy_filter ready.items _,
    fun item inside => ready.itemScopes item ((Laws.State.mem_itemList_filter ready.items).mp inside).1, ready.held⟩

/-- Withdrawing an occurrence leaves no item attached to it. -/
theorem withdrawOccurrence_items {s : State} (ready : Laws.State.RangeKeyed s) (indexed : Laws.State.AttachedIndexed s)
    (id : OccurrenceId) :
    ∀ item ∈ itemList (s.withdrawOccurrence id).openItems,
      item ∈ itemList s.openItems ∧ item.attachedTo ≠ some id := by
  have inner : ∀ (scopes : List ScopeOccurrence) (t : State),
      ItemsWithin t (scopes.foldl (fun t entry => t.withdrawInside entry.id) t) := by
    intro scopes
    induction scopes with
    | nil => exact fun _ _ inside => inside
    | cons first rest ih => exact fun t => (itemsWithin_withdrawInside t first.id).trans (ih _)
  intro item inside
  rw [Laws.State.withdrawOccurrence_def] at inside
  have left := inner _ _ item inside
  rw [Laws.State.disarm_eq (rangeKeyed_closeOwnItems ready id) (Laws.State.closeOwnItems_attached ready.items indexed id),
    Laws.State.mem_itemList_filter_val] at left
  exact ⟨(Laws.State.closeOwnItems_facts s id ready.items).2.2.1 item left.1, by simpa only [bne_iff_ne] using left.2⟩

/-- A fired subscription its firing leaves standing: a boundary that does not interrupt its host and the start of an
Event Sub-Process that does not interrupt its Scope (BPMN 2.0.2 §13.5.3, §13.5.4). -/
def StaysOpen (ctx : Ctx) (item : OpenItem) : Prop :=
  (∃ host found, item.site = .boundary host ∧ ctx.program.boundary? item.element = some found ∧ found.2.interrupting = false) ∨
    (item.site = .start ∧ ∃ eventSubProcess element header payload subscription,
      ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) = some eventSubProcess ∧
        ctx.program.element? eventSubProcess = some element ∧ element.scope? = some (header, payload) ∧
        ctx.eventStart payload = some (subscription, false))

/-- **A firing takes its subscription at once**, with everything attached where it is attached, a gateway's other arms or
an interrupted host's other boundaries, unless it leaves the subscription standing (`StaysOpen`). It opens nothing. A
Signal thrown with `camunda:async` (`Feature.Subscriptions.scheduledSignal`) instead leaves a catch's or an arm's item
standing and opens its delivery job (R-35), whose run fires the item as a broadcast, which this law covers. -/
theorem trigger_takes {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {item : OpenItem} {fired : Fired}
    {state after : State} (formed : Laws.State.WellFormed ctx.program state) (unjobbed : item.kind.view.job = none) (immediate : Feature.Subscriptions.scheduledSignal fired = false)
    (unmarked : ∀ host boundary, ctx.program.boundary? item.element = some (host, boundary) →
      boundary.envelope.asyncBefore = false)
    (unstood : ∀ eventSubProcess, ((ctx.program.element? item.element).bind (·.start?)).bind (·.1.parent) =
      some eventSubProcess → ctx.program.standsParent eventSubProcess = false)
    (ran : Feature.Subscriptions.trigger hooks ctx item fired state = .ok after) :
    StaysOpen ctx item ∨ ∀ left ∈ itemList after.openItems, left ∈ itemList state.openItems ∧ left.id ≠ item.id ∧
      ∀ host, item.attachedTo = some host → left.attachedTo ≠ some host := by
  have closing := fun left => (Laws.State.mem_itemList_erase formed.distinct.items (key := item.id) (item := left)).mp
  have ready := rangeKeyed_closeItem formed.rangeKeyed item.id
  have indexed := Laws.State.closeItem_attached formed.attached item.id
  have unattached (site : item.attachedTo = none) : ∀ host, item.attachedTo = some host → ∀ left : OpenItem, left.attachedTo ≠ some host :=
    fun _ same => by rw [site] at same; cases same
  unfold Feature.Subscriptions.trigger at ran
  split at ran
  · cases ran
  dsimp only at ran
  split at ran
  · rw [unjobbed] at ran; cases ran
  · rw [unjobbed] at ran; cases ran
  · rename_i host sited
    split at ran
    · rename_i found boundary located
      unfold Feature.Subscriptions.fireBoundary at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      obtain ⟨_, _, ran⟩ := ok_bind ran
      obtain ⟨written, writing, ran⟩ := ok_bind ran
      obtain ⟨items, ready, indexed⟩ : written.openItems = state.openItems ∧
          Laws.State.RangeKeyed (written.closeItem item.id) ∧ Laws.State.AttachedIndexed (written.closeItem item.id) := by
        rcases boundaryTargets_ok writing with rfl | ⟨_, _, _, rfl⟩
        · exact ⟨rfl, ready, indexed⟩
        · have keyed := formed.rangeKeyed
          refine ⟨by rw [Laws.State.signal_eq], rangeKeyed_closeItem ?_ item.id,
            Laws.State.closeItem_attached (by rw [Laws.State.signal_eq]; exact formed.attached) item.id⟩
          rw [Laws.State.signal_eq]
          exact ⟨keyed.scopes, keyed.occurrences, keyed.occurrenceScopes, keyed.items, keyed.itemScopes, keyed.held⟩
      dsimp only at ran
      split at ran
      · rename_i marked; rw [unmarked _ _ located] at marked; cases marked
      split at ran
      · split at ran
        · cases ran
        · cases ran
          refine .inr fun left inside => ?_
          rw [Laws.Hooks.fire_eq] at inside
          have kept := itemsWithin_signal _ _ left inside
          have kept : left ∈ itemList (((written.closeItem item.id).withdrawOccurrence host).withdrawHeldOf host).openItems := by
            rw [ite_eq_left ‹boundary.interrupting = true›] at kept
            exact itemsWithin_signal _ (.cancel host) left kept
          have gone := withdrawOccurrence_items ready indexed host left (itemsWithin_withdrawHeldOf _ host left kept)
          have := gone.1
          rw [Laws.State.closeItem_eq, items] at this
          refine ⟨(closing left this).1, (closing left this).2, fun other same => ?_⟩
          rw [Laws.State.openItem_attachedTo_def, sited] at same
          obtain rfl : host = other := by simpa using same
          exact gone.2
      · exact .inl (.inl ⟨host, _, sited, located, Bool.eq_false_iff.mpr ‹¬ boundary.interrupting = true›⟩)
    · cases ran
  · rename_i gateway sited
    split at ran
    · split at ran
      · rename_i scheduled; simp [immediate] at scheduled
      unfold Feature.Subscriptions.fireCatch at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      obtain ⟨written, writing, ran⟩ := ok_bind ran
      cases catchTargets_arm writing
      obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ran
      refine .inr fun left inside => ?_
      have kept := itemsWithin_signal _ _ left (itemsWithin_signal _ _ left inside)
      rw [Laws.State.disarm_eq ready indexed, Laws.State.mem_itemList_filter_val] at kept
      have was := kept.1
      rw [Laws.State.closeItem_eq] at was
      refine ⟨(closing left was).1, (closing left was).2, fun other same => ?_⟩
      rw [Laws.State.openItem_attachedTo_def, sited] at same
      obtain rfl : gateway = other := by simpa using same
      simpa only [bne_iff_ne] using kept.2
    · cases ran
  · rename_i sited
    split at ran
    · split at ran
      · rename_i scheduled; simp [immediate] at scheduled
      unfold Feature.Subscriptions.fireCatch at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      obtain ⟨written, writing, ran⟩ := ok_bind ran
      have items : written.openItems = state.openItems := by
        obtain ⟨_, writes⟩ := catchTargets_wait writing
        rcases Laws.Hooks.frameWrite_ok writes with rfl | ⟨_, _, rfl⟩
        · rfl
        · rw [Laws.State.signal_eq]
      obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ran
      refine .inr fun left inside => ?_
      have was := itemsWithin_signal _ _ left inside
      rw [Laws.State.closeItem_eq, items] at was
      exact ⟨(closing left was).1, (closing left was).2, fun host same =>
        unattached (by rw [Laws.State.openItem_attachedTo_def, sited]; simp) host same left⟩
    · cases ran
  · rename_i sited
    split at ran
    · rename_i eventSubProcess parented
      unfold Feature.Subscriptions.fireEventStart at ran
      dsimp only at ran
      split at ran
      · cases ran
      · rename_i subscription interrupting starts
        obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
        cases admitFiring_state admission
        obtain ⟨written, writing, ran⟩ := ok_bind ran
        have items : written.openItems = state.openItems := by
          rcases eventStartTargets_ok writing with rfl | ⟨_, _, _, rfl⟩
          · rfl
          · rw [Laws.State.signal_eq]
        dsimp only at ran
        rw [unstood _ parented] at ran
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        split at ran
        · cases ran
          refine .inr fun left inside => ?_
          have was := itemsWithin_withdrawHost _ _ left (itemsWithin_withdrawInside _ _ left
            (itemsWithin_withdrawHeld _ _ left (itemsWithin_signal _ _ left inside)))
          rw [Laws.State.closeItem_eq, items] at was
          exact ⟨(closing left was).1, (closing left was).2, fun host same =>
            unattached (by rw [Laws.State.openItem_attachedTo_def, sited]; simp) host same left⟩
        · rename_i stays
          obtain ⟨⟨header, payload⟩, inScope, started⟩ := Option.bind_eq_some_iff.mp starts
          obtain ⟨element, located, inScope⟩ := Option.bind_eq_some_iff.mp inScope
          rw [Bool.not_eq_true] at stays
          exact .inl (.inr ⟨sited, eventSubProcess, element, header, payload, subscription,
            parented, located, inScope, stays ▸ started⟩)
    · cases ran
  · cases ran
  · rw [unjobbed] at ran; cases ran

/-- What a subscription opens waits for no Signal but the one its trigger declares. -/
theorem waitKind_signal {ctx : Ctx} {arming : Feature.Subscriptions.Arming} {subscription : Subscription} {kind : OpenKind} (opens : Feature.Subscriptions.waitKind ctx arming subscription = .ok (some kind))
    {detail : SignalWaitDetail} (waits : kind.view.signal = some detail) :
    ∃ signal, (triggerView subscription.trigger).signal = some signal ∧
      (ctx.program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address) := by
  unfold Feature.Subscriptions.waitKind at opens
  cases trigger : subscription.trigger with
  | signal payload =>
    refine ⟨payload, by rw [Laws.IL.triggerView_signal], fun named => ?_⟩
    rw [trigger] at opens
    simp only [Feature.Subscriptions.signalAddress, named, bind, Except.bind, pure, Except.pure] at opens
    cases ref : payload.signalRef with
    | none => simp only [ref] at opens; cases opens
    | some text => simp only [ref] at opens; cases opens; rw [Laws.State.signal_signalled] at waits; cases waits; rfl
  | timer payload =>
    simp only [trigger, Functor.map, Except.map, Function.comp_def] at opens
    cases made : Feature.Subscriptions.timerDetail ctx arming payload with
    | error e => simp only [made] at opens; cases opens
    | ok timer => simp only [made] at opens; cases opens; rw [Laws.State.timer_unsignalled] at waits; cases waits
  | message payload =>
    simp only [trigger, bind, Except.bind, pure, Except.pure] at opens
    cases made : Feature.Subscriptions.resolveName ctx arming.names payload.name with
    | error e => simp only [made] at opens; cases opens
    | ok name =>
      simp only [made] at opens
      by_cases many : payload.correlation.length > 1
      · simp only [many, ite_true, throw, throwThe, MonadExceptOf.throw] at opens; cases opens
      · simp only [many, ite_false] at opens; cases opens; rw [Laws.State.message_unsignalled] at waits; cases waits
  | condition => simp only [trigger] at opens; cases opens; rw [Laws.State.conditional_unsignalled] at waits; cases waits
  | error | escalation | compensation | cancel | unlisted => simp only [trigger] at opens; cases opens

/-- **A catch Event's hook opens one item** (`Proofs.Concurrency.CatchHook`): its kind reads what is visible in the occurrence's
own scope occurrence, of the variables there only those `armingReads` names, and announces what the subscription declares. -/
theorem openCatch_waits {ctx : Ctx} (declared : Declared ctx) (subscription : Subscription) (occurrence : Occurrence)
    (unpriced : ctx.program.jobPrioritySource occurrence.element false = none) :
    ∃ wait : EvalContext → Except Failure OpenKind,
      (∀ state, Feature.Subscriptions.openCatch ctx subscription occurrence state =
        (wait (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope))).map fun kind => state.openItem kind occurrence) ∧
      (∀ context variables, SameAt (armingReads subscription.trigger) context.variables variables → wait { context with variables } = wait context) ∧
      ∀ context kind, wait context = .ok kind → ∀ detail, kind.view.signal = some detail → ∃ signal, (triggerView subscription.trigger).signal = some signal ∧
        (ctx.program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address) := by
  refine ⟨fun context => (Feature.Subscriptions.waitKind ctx { values := context, jobPriority := none } subscription).bind fun
      | some kind => .ok kind
      | none => .error (.unsupported "event-catch-error"), fun state => ?_, fun context variables same => ?_, fun context kind made detail waits => ?_⟩
  · unfold Feature.Subscriptions.openCatch
    simp only [unpriced, bind, Except.bind]
    cases Feature.Subscriptions.waitKind ctx { values := state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope), jobPriority := none } subscription with
    | error => rfl
    | ok found => cases found <;> rfl
  · have alike := waitKind_reads (repeats := false) (priority := none) declared same same (Laws.IL.valuesRead_nil _ _)
    dsimp only
    rw [alike]
  · dsimp only at made
    cases opens : Feature.Subscriptions.waitKind ctx { values := context, jobPriority := none } subscription with
    | error => rw [opens] at made; cases made
    | ok found => cases found with
      | none => rw [opens] at made; cases made
      | some => rw [opens] at made; cases made; exact waitKind_signal opens waits

/-- An Activity that is no boundary waits on no condition. -/
theorem conditionOf?_activity {ctx : Ctx} {id : ElementId} {header : Header} {payload : ActivityPayload}
    (declared : ctx.program.element? id = some (.activity header payload)) (unbound : ctx.program.boundary? id = none) :
    Feature.Subscriptions.conditionOf? ctx id = none := by
  unfold Feature.Subscriptions.conditionOf?
  rw [Laws.Hooks.subscription?_activity declared unbound]; rfl

end Kernel.Laws.Subscriptions
