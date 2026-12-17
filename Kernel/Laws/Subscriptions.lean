module

public import Kernel.Hooks
public import Kernel.Laws.Hooks
import Kernel.Laws.State.Counters
import Kernel.Laws.State.Attached
public import Kernel.Laws.State.Parts
import Kernel.Laws.State.Writes
public import Kernel.Laws.State.Subtree
public import Kernel.Laws.Except
import Kernel.Laws.Step.Elements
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
  /-- A catch Event's Timer item (`Hooks.arriveCatch`) for a begun occurrence that stands, of an element the program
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
  /-- A Timer subscription opened in a scope occurrence that stands, hanging, if at all, on a begun occurrence there, on
  a boundary or a catching element without an envelope (`Laws.IL.Reservable`), repeating only where a Timer may
  (`Laws.State.Repeatable`), anchored there (`Laws.Flow.Anchored`). -/
  subscribeTimer : ∀ state (detail : TimerDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    (detail.recurrence.isSome = true → Laws.State.Repeatable program element) →
    Laws.Flow.Anchored inv program state element scope → inv (state.openSubscription (.timer detail) element scope site).1
  /-- A Message subscription, as `subscribeTimer`. -/
  subscribeMessage : ∀ state (detail : MessageWaitDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored inv program state element scope → inv (state.openSubscription (.message detail) element scope site).1
  /-- A Signal subscription, as `subscribeTimer`. -/
  subscribeSignal : ∀ state (detail : SignalWaitDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored inv program state element scope → inv (state.openSubscription (.signal detail) element scope site).1
  /-- A Conditional subscription, as `subscribeTimer`. -/
  subscribeConditional : ∀ state (detail : ConditionalWaitDetail) element scope site, inv state → site.role = .element →
    (∃ entry ∈ state.scopes, entry.id = scope) →
    (∀ id, site.host? = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope) → Laws.IL.Reservable program element → Laws.State.Declares program site element →
    Laws.Flow.Anchored inv program state element scope →
    inv (state.openSubscription (.conditional detail) element scope site).1
  /-- A cycle Timer's first failure (`Feature.Subscriptions.setJobRetries`): its next occurrence armed beside it, on its
  element, a boundary or a start Event, in its scope occurrence and on its host, then the failed Timer rekinded. -/
  follow : ∀ state item (next failed : TimerDetail), inv state → item ∈ itemList state.openItems →
    item.kind.view.timer.isSome = true → Laws.IL.Reservable program item.element → Laws.State.Repeatable program item.element →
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
      (.complete gateway (.flows []) [] .outward)).signal (.complete item.id.occurrence leave writes .outward))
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
    inv (state.signal (.occur element item.scope leave writes .outward))
  /-- A start Event's item closed, then its Event Sub-Process, the start's parent (`Laws.Flow.Linked`), begun with the
  item's reservation; an interrupting start withdraws the boundaries of the Sub-Process it interrupts and the items of
  its scope occurrence first (CIB-INT-0044), a cycle Timer reopens first. -/
  insideBegin : ∀ state item element writes, inv state → item ∈ itemList state.openItems →
    item.site = .start → ((program.element? item.element).bind (·.start?)).isSome = true → Laws.Flow.Linked program item.element element →
    inv (((((state.closeItem item.id).withdrawHost item.scope).withdrawInside item.scope).withdrawHeld item.scope).signal
      (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence }))
  closeBegin : ∀ state item element writes, inv state → item ∈ itemList state.openItems →
    item.site = .start → ((program.element? item.element).bind (·.start?)).isSome = true → Laws.Flow.Linked program item.element element →
    inv ((state.closeItem item.id).signal (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence }))
  reopenBegin : ∀ state item detail element writes, inv state → item ∈ itemList state.openItems →
    item.kind.view.timer.isSome = true → item.site = .start → ((program.element? item.element).bind (·.start?)).isSome = true →
    Laws.IL.Reservable program item.element →
    Laws.State.Repeatable program item.element → Laws.Flow.Linked program item.element element →
    inv (((state.closeItem item.id).openSubscription (.timer detail) item.element item.scope item.site).1.signal (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence }))
  /-- An Event Sub-Process, the start's parent, begun without a reservation in the item's scope occurrence. -/
  bareBegin : ∀ state item element writes, inv state → item ∈ itemList state.openItems →
    Laws.Flow.Linked program item.element element →
    inv (state.signal (.begin { element, scope := item.scope, writes }))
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
    inv (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) [] .outward)).signal
      (.begin { element := item.element, scope := item.scope, incoming }))
  /-- A Compensation Event Sub-Process's job (R-07) ran at its site (`Feature.Subscriptions.fireJob`): its item closed, its
  anchor completed by no flow, and the handler begun afresh in the item's context, continuing into the run whose scope
  occurrence that context's key is a child of. -/
  jobHandler : ∀ state item run, inv state → item ∈ itemList state.openItems → item.site = .job →
    item.scope.parent? = some run →
    inv (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) [] .outward)).signal
      (.begin { element := item.element, scope := item.scope, continuation := .compensation run }))

/-- A monadic left fold in `Except` keeps what each step keeps of the items folded. -/
private theorem foldlM_holds {α β : Type} {holds : β → Prop} {f : β → α → Except Failure β} :
    ∀ (items : List α), (∀ b a after, a ∈ items → holds b → f b a = .ok after → holds after) →
      ∀ (b after : β), holds b → items.foldlM f b = .ok after → holds after
  | [], _, b, after, start, ran => by
    simp only [List.foldlM_nil] at ran
    exact (Except.ok.inj ran) ▸ start
  | a :: rest, each, b, after, start, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨mid, stepped, ran⟩ := ok_bind ran
    exact foldlM_holds rest (fun b a after inside => each b a after (List.mem_cons_of_mem _ inside)) mid after
      (each _ _ _ List.mem_cons_self start stepped) ran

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
private theorem foldl_inv {α β : Type} {P : α → Prop} {f : α → β → α} :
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

/-- What an evaluation's contests resolve to fires, by key, items it found true: a pending firing only a live member's
key (`walk_keys`). -/
theorem resolveContests_keys {ctx : Ctx} {state : State} {earlier fired firings : List OpenItem}
    (ran : Feature.Subscriptions.resolveContests ctx state earlier fired = .ok firings) :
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
  · obtain ⟨_, thrown, _⟩ := ok_bind ran
    cases thrown
  · cases ran
    exact kept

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
    {retries : Nat} {dueMs : Option Nat} {state after : State} (holds : inv state)
    (member : item ∈ itemList state.openItems)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries dueMs state = .ok after) : inv after := by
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
    · have timed : item.kind.view.timer.isSome = true := by rw [‹item.kind.view.timer = some _›]; rfl
      cases bounded : ctx.program.boundary? item.element with
      | some _ =>
        simp only [bounded] at ran
        cases ran
        exact ops.follow _ _ _ _ holds member timed (.inl (Laws.IL.boundary?_boundaryOf bounded).1)
          (.inl (Laws.IL.boundary?_boundaryOf bounded).1)
      | none =>
        cases started : (ctx.program.element? item.element).bind (·.start?) with
        | none => simp [bounded, started] at ran
        | some _ =>
          simp only [bounded, started] at ran
          cases ran
          obtain ⟨found, located, start⟩ := Option.bind_eq_some_iff.mp started
          exact ops.follow _ _ _ _ holds member timed (.inr ⟨found, Laws.IL.element?_mem located,
            Laws.IL.element?_header located, (Laws.Step.start?_bare start).2, .inr (by rw [start]; rfl)⟩)
            (.inr ⟨found, Laws.IL.element?_mem located, Laws.IL.element?_header located, by rw [start]; rfl⟩)
  · cases ran

/-! ## A failed job's incident (R1)

A failed job's incident is read from its job item (`JobDetail.incidentOpen`), so its lifecycle is a function of that
item before and after an input: it opens where the item's retries fall to none, resolves where they rise above none,
and is deleted with the item. Every input that changes a job's retries does so through `Hooks.setJobRetries`, a failed
run (`Step.jobFailure`) and an incident's retry (`Step.command`) alike; a firing without retries runs nothing. -/

/-- What `Hooks.setJobRetries` leaves of a job: the same job with `retries` left, due when a retry cycle moved it, whose
incident is open exactly at none, the generation counting up exactly where it opens, and nothing holding it open. -/
theorem setJobRetries_incident {ctx : Ctx} {item : OpenItem} {job : JobDetail} {retries : Nat} {dueMs : Option Nat}
    {state after : State} (waits : item.kind.view.job = some job)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries dueMs state = .ok after) :
    ∃ next : JobDetail, after = state.rekindItem item.id (.job next) ∧ next.phase = job.phase ∧
      next.dueMs = dueMs.getD job.dueMs ∧
      next.retries = some retries ∧ next.incidentOpen = (retries == 0) ∧
      next.failures = (if retries == 0 && job.retries != some 0 then job.failures + 1 else job.failures) := by
  unfold Feature.Subscriptions.setJobRetries at ran
  rw [waits] at ran
  cases ran
  exact ⟨_, rfl, rfl, rfl, rfl, by simp [Laws.State.incidentOpen_eq], rfl⟩

/-- What `Hooks.setJobRetries` leaves of a Timer: the same Timer at its deadline, or where a retry cycle moved it, with
`retries` left, whose incident is open exactly at none, the generation counting up exactly where it opens; beside it,
only a cycle Timer's first failure arms an item, its next occurrence (`Feature.Subscriptions.followUp`), as CIB's `RepeatingFailedJobListener` does. -/
theorem setJobRetries_timer {ctx : Ctx} {item : OpenItem} {timer : TimerDetail} {retries : Nat}
    {dueMs : Option Nat} {state after : State}
    (unjobbed : item.kind.view.job = none) (waits : item.kind.view.timer = some timer)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries dueMs state = .ok after) :
    ∃ (next : TimerDetail) (armed : State), after = armed.rekindItem item.id (.timer next) ∧
      next.deadlineMs = dueMs.getD timer.deadlineMs ∧ next.recurrence = timer.recurrence ∧ next.retries = some retries ∧
      next.incidentOpen = (retries == 0) ∧
      next.failures = (if retries == 0 && timer.retries != some 0 then timer.failures + 1 else timer.failures) ∧
      (armed = state ∨ ∃ following, Feature.Subscriptions.followUp timer = some following ∧
        armed = (state.openSubscription (.timer following) item.element item.scope item.site).1) := by
  unfold Feature.Subscriptions.setJobRetries at ran
  rw [unjobbed, waits] at ran
  dsimp only at ran
  split at ran
  · cases ran
    exact ⟨_, _, rfl, rfl, rfl, rfl, by simp [Laws.State.timerIncidentOpen_eq], rfl, .inl rfl⟩
  · rename_i _ following
    cases bounded : ctx.program.boundary? item.element with
    | some _ =>
      simp only [bounded] at ran
      cases ran
      exact ⟨_, _, rfl, rfl, rfl, rfl, by simp [Laws.State.timerIncidentOpen_eq], rfl, .inr ⟨_, following, rfl⟩⟩
    | none =>
      cases started : (ctx.program.element? item.element).bind (·.start?) with
      | none => simp [bounded, started] at ran
      | some _ =>
        simp only [bounded, started] at ran
        cases ran
        exact ⟨_, _, rfl, rfl, rfl, rfl, by simp [Laws.State.timerIncidentOpen_eq], rfl, .inr ⟨_, following, rfl⟩⟩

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

/-- An item's evaluation at arming keeps `inv`. -/
theorem armed_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {subscription : Subscription}
    {item : OpenItem} {state after : State} {fires : Bool} (holds : inv state) (stored : Stored state item)
    (ran : Feature.Subscriptions.armed ctx subscription item state = .ok (after, fires)) : inv after := by
  unfold Feature.Subscriptions.armed at ran
  split at ran
  · exact evaluateItem_keeps ops holds stored ran
  · cases ran
    exact holds

/-- An arming's evaluation fires only a Conditional item, and keeps every item stored. -/
theorem armed_fired {ctx : Ctx} {subscription : Subscription} {evaluated : OpenItem} {state after : State} {fires : Bool}
    (ran : Feature.Subscriptions.armed ctx subscription evaluated state = .ok (after, fires)) :
    (fires = true → evaluated.kind.view.conditional.isSome = true) ∧ ∀ item, Stored state item → Stored after item := by
  unfold Feature.Subscriptions.armed at ran
  split at ran
  · exact ⟨fun fired => evaluateItem_fires (fired ▸ ran), fun _ stored => evaluateItem_stored ran stored⟩
  · cases ran
    exact ⟨nofun, fun _ => id⟩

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
      occurrence.scope = scope) (reservable : Laws.IL.Reservable program element)
    (declared : Laws.State.Declares program site element)
    (repeating : arming.repeats = true → Laws.State.Repeatable program element)
    (anchored : Laws.Flow.Anchored inv program state element scope) (subscribed : site.role = .element) :
    inv (state.openSubscription kind element scope site).1 := by
  unfold Feature.Subscriptions.waitKind at ran
  split at ran
  · cases detail : Feature.Subscriptions.timerDetail ctx arming ‹_› <;>
      simp only [detail, Functor.map, Except.map, Function.comp, Except.ok.injEq, Option.some.injEq, reduceCtorEq] at ran
    exact ran ▸ ops.subscribeTimer _ _ _ _ _ holds subscribed stands hangs reservable declared
      (fun recurs => repeating (timerDetail_repeats detail recurs)) anchored
  · obtain ⟨_, _, ran⟩ := ok_bind ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, ran⟩ := ok_bind ran
      cases ‹throw _ = _›
    · cases ran
      exact ops.subscribeMessage _ _ _ _ _ holds subscribed stands hangs reservable declared anchored
  · obtain ⟨_, _, ran⟩ := ok_bind ran
    cases ran
    exact ops.subscribeSignal _ _ _ _ _ holds subscribed stands hangs reservable declared anchored
  · cases ran
    exact ops.subscribeConditional _ _ _ _ _ holds subscribed stands hangs reservable declared anchored
  all_goals cases ran

/-- `Hooks.arriveCatch` keeps `inv` for a begun occurrence that stands, of a catching element without an envelope. -/
theorem arriveCatch_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {header : Header}
    {payload : EventPayload} {subscription : Subscription} {occurrence : Occurrence} {state after : State}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unstarted : (ctx.program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (reservable : Laws.IL.Reservable ctx.program occurrence.element)
    (caught : Laws.State.Declares ctx.program .wait occurrence.element)
    (ran : Feature.Subscriptions.arriveCatch ctx header payload subscription occurrence state = .ok after) :
    inv after := by
  unfold Feature.Subscriptions.arriveCatch at ran
  obtain ⟨kind?, _, ran⟩ := ok_bind ran
  split at ran
  · have opened := waitKind_openItem ops ‹_› holds member begun unstarted role reservable caught
      fun repeated => by simp at repeated
    rw [← Laws.State.openItemKey_fst] at opened
    dsimp only at ran
    split at ran
    · obtain ⟨⟨evaluated, fires⟩, evaluation, ran⟩ := ok_bind ran
      have kept := armed_keeps ops opened (.of_mem (Laws.State.mem_itemList.mpr ⟨_, ‹_›⟩)) evaluation
      cases ran
      split
      · refine fireAll_keeps ops _ _ _ kept fun _ inside => ?_
        rw [List.mem_singleton.mp inside]
        have ⟨conditional, stays⟩ := armed_fired evaluation
        exact (stays _ (.of_mem (Laws.State.mem_itemList.mpr ⟨_, ‹_›⟩))).fireable (conditional ‹_›) rfl
      · exact kept
    · cases ran
      exact opened
  · cases ran

/-- An evaluated Conditional item keeps the scope occurrences, the occurrences and the instance entries. -/
theorem evaluateItem_frame {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {state after : State}
    {fires : Bool} (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires)) :
    after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧
      after.slots.instances = state.slots.instances := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind, Laws.State.rekindItem_eq] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- An item's evaluation keeps every scope-key history. -/
theorem evaluateItem_grows {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {state after : State}
    {fires : Bool} (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires)) :
    Laws.State.ScopeGrows state after := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind, Laws.State.rekindItem_eq] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals exact .of_same rfl rfl (.of_eq rfl)

/-- An item's evaluation at arming keeps the scope occurrences, the occurrences and the instance entries. -/
theorem armed_frame {ctx : Ctx} {subscription : Subscription} {item : OpenItem} {state after : State} {fires : Bool}
    (ran : Feature.Subscriptions.armed ctx subscription item state = .ok (after, fires)) :
    after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧
      after.slots.instances = state.slots.instances := by
  unfold Feature.Subscriptions.armed at ran
  split at ran
  · exact evaluateItem_frame ran
  · cases ran
    exact ⟨rfl, rfl, rfl⟩

/-- What an arming keeps beside `inv` while it opens subscriptions: its scope occurrence stands, and its host, if any,
is begun there. -/
def Hosted (scope : ScopeOccurrenceId) (host : Option OccurrenceId) (state : State) : Prop :=
  (∃ entry ∈ state.scopes, entry.id = scope) ∧
    ∀ id, host = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope

theorem Hosted.congr {scope : ScopeOccurrenceId} {host : Option OccurrenceId} {state after : State}
    (hosted : Hosted scope host state) (scopes : after.scopes = state.scopes)
    (occurrences : ∀ occurrence ∈ state.occurrences, occurrence ∈ after.occurrences) : Hosted scope host after :=
  ⟨scopes ▸ hosted.1, fun id named =>
    have ⟨occurrence, present, rest⟩ := hosted.2 id named
    ⟨occurrence, occurrences occurrence present, rest⟩⟩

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
  exact .inr ⟨child, Laws.IL.mem_children member, (Laws.Step.start?_bare typed).1 ▸ named, by rw [typed]; rfl⟩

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

/-- `subscribe` of an element anchored where it subscribes keeps `inv`, the arming's scope occurrence and host, the
scope occurrences and the instance entries. -/
theorem subscribe_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {arming : Feature.Subscriptions.Arming}
    {state after : State} {subscription : Subscription} {element : ElementId} {scope : ScopeOccurrenceId}
    {site : ItemSite} {host : Option OccurrenceId} {evaluate : Bool} {fired : Option OpenItem} (holds : inv state)
    (hostOf : site.host? = host) (subscribed : site.role = .element)
    (hosted : Hosted scope host state) (reservable : Laws.IL.Reservable program element)
    (declared : Laws.State.Declares program site element)
    (repeating : arming.repeats = true → Laws.State.Repeatable program element)
    (anchored : Laws.Flow.Anchored inv program state element scope)
    (ran : Feature.Subscriptions.subscribe ctx arming state subscription element scope site evaluate =
      .ok (after, fired)) :
    inv after ∧ Hosted scope host after ∧ after.scopes = state.scopes ∧ after.slots.instances = state.slots.instances := by
  unfold Feature.Subscriptions.subscribe at ran
  obtain ⟨kind?, _, ran⟩ := ok_bind ran
  split at ran
  · cases ran
    exact ⟨holds, hosted, rfl, rfl⟩
  · have opened := waitKind_subscribe ops ‹_› holds hosted.1 (fun id hung => hosted.2 id (hostOf ▸ hung)) reservable
      declared repeating anchored subscribed
    obtain ⟨scopes, occurrences, instances⟩ := ops.subscribed state ‹_› element scope site holds
    have kept := hosted.congr scopes occurrences
    dsimp only at ran
    split at ran
    · obtain ⟨⟨evaluated, fires⟩, evaluation, ran⟩ := ok_bind ran
      cases ran
      obtain ⟨scopesKept, occurrencesKept, instancesKept⟩ := armed_frame evaluation
      exact ⟨armed_keeps ops opened (.of_mem (Laws.State.openSubscription_item_mem _ _ _ _ _)) evaluation,
        kept.congr scopesKept fun _ member => occurrencesKept ▸ member,
        scopesKept.trans scopes, instancesKept.trans instances⟩
    · cases ran
      exact ⟨opened, kept, scopes, instances⟩

/-- Opening a subscription in a scope occurrence that stands keeps every open item of a state where `inv` holds open:
its reservation is fresh, so its key is no open item's (`Laws.State.openSubscription_mem`). -/
def OpensKeep (inv : State → Prop) : Prop :=
  ∀ state kind element scope site, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    ∀ item ∈ itemList state.openItems, item ∈ itemList (state.openSubscription kind element scope site).1.openItems

/-- A subscription in a scope occurrence that stands keeps every item stored, and fires only a Conditional item it
keeps stored. -/
theorem subscribe_stored {inv : State → Prop} {ctx : Ctx} {arming : Feature.Subscriptions.Arming} {state after : State}
    {subscription : Subscription} {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite} {evaluate : Bool}
    {fired : Option OpenItem} (opens : OpensKeep inv) (holds : inv state) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Subscriptions.subscribe ctx arming state subscription element scope site evaluate =
      .ok (after, fired)) :
    (∀ item, Stored state item → Stored after item) ∧
      ∀ item, fired = some item → item.kind.view.conditional.isSome = true ∧ Stored after item := by
  unfold Feature.Subscriptions.subscribe at ran
  obtain ⟨kind?, _, ran⟩ := ok_bind ran
  split at ran
  · cases ran
    exact ⟨fun _ => id, fun _ none_ => by cases none_⟩
  · rename_i kind _
    have kept : ∀ item, Stored state item → Stored (state.openSubscription kind element scope site).1 item :=
      fun item stored conditional =>
        let ⟨found, member, named, waits⟩ := stored conditional
        ⟨found, opens _ _ _ _ _ holds stands found member, named, waits⟩
    dsimp only at ran
    split at ran
    · obtain ⟨⟨evaluated, fires⟩, evaluation, ran⟩ := ok_bind ran
      cases ran
      have ⟨conditional, stays⟩ := armed_fired evaluation
      refine ⟨fun item stored => stays item (kept item stored), fun item fired => ?_⟩
      split at fired
      · cases fired
        exact ⟨conditional ‹_›, stays _ (.of_mem (Laws.State.openSubscription_item_mem _ _ _ _ _))⟩
      · cases fired
    · cases ran
      exact ⟨kept, fun _ none_ => by cases none_⟩

/-- A subscription keeps every scope-key history: its reservation and item, and an evaluation, enter no scope
occurrence. -/
theorem subscribe_grows {ctx : Ctx} {arming : Feature.Subscriptions.Arming} {state after : State}
    {subscription : Subscription} {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite}
    {evaluate : Bool} {fired : Option OpenItem} (fresh : Laws.State.IssuerFresh state)
    (ran : Feature.Subscriptions.subscribe ctx arming state subscription element scope site evaluate =
      .ok (after, fired)) : Laws.State.ScopeGrows state after := by
  unfold Feature.Subscriptions.subscribe at ran
  obtain ⟨kind?, _, ran⟩ := ok_bind ran
  split at ran
  · cases ran
    exact .refl _
  · have opened := Laws.State.openSubscription_grows state ‹_› element scope site fresh
    dsimp only at ran
    split at ran
    · obtain ⟨⟨evaluated, fires⟩, evaluation, ran⟩ := ok_bind ran
      cases ran
      unfold Feature.Subscriptions.armed at evaluation
      split at evaluation
      · exact opened.trans (evaluateItem_grows evaluation)
      · cases evaluation
        exact opened
    · cases ran
      exact opened

/-- An arming's subscription keeps `inv`, its scope occurrence and host, and the scope occurrences and instance entries
of the state `start` the arming began from. -/
theorem subscribe_covers {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx}
    {arming : Feature.Subscriptions.Arming} {start state after : State} {subscription : Subscription}
    {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite} {host : Option OccurrenceId} {evaluate : Bool}
    {fired : Option OpenItem} (hostOf : site.host? = host) (subscribed : site.role = .element)
    (kept : inv state ∧ Hosted scope host state ∧ state.scopes = start.scopes ∧
      state.slots.instances = start.slots.instances)
    (reservable : Laws.IL.Reservable program element) (declared : Laws.State.Declares program site element)
    (repeating : arming.repeats = true → Laws.State.Repeatable program element)
    (anchored : Laws.Flow.Anchored inv program state element scope)
    (ran : Feature.Subscriptions.subscribe ctx arming state subscription element scope site evaluate =
      .ok (after, fired)) :
    inv after ∧ Hosted scope host after ∧ after.scopes = start.scopes ∧ after.slots.instances = start.slots.instances :=
  have next := subscribe_keeps ops kept.1 hostOf subscribed kept.2.1 reservable declared repeating anchored ran
  ⟨next.1, next.2.1, next.2.2.1.trans kept.2.2.1, next.2.2.2.trans kept.2.2.2⟩

/-- `subscribeFired` keeps `inv` when each subscription keeps it and what the arming keeps beside it. -/
theorem subscribeFired_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {α : Type} {ctx : Ctx}
    {state after : State} {prior : List OpenItem} {entries : List α} {answered : List OpenItem}
    {each : State → α → Except Failure (State × Option OpenItem)} (stable : State → Prop)
    (holds : inv state ∧ stable state)
    (found : ∀ item ∈ prior, item.kind.view.conditional.isSome = true ∧ Stored state item)
    (step : ∀ current entry next fired, entry ∈ entries → inv current ∧ stable current →
      each current entry = .ok (next, fired) → inv next ∧ stable next)
    (stores : ∀ current entry next fired, entry ∈ entries → inv current ∧ stable current →
      each current entry = .ok (next, fired) → (∀ item, Stored current item → Stored next item) ∧
        ∀ item, fired = some item → item.kind.view.conditional.isSome = true ∧ Stored next item)
    (ran : Feature.Subscriptions.subscribeFired ctx state prior entries each = .ok (after, answered)) : inv after := by
  unfold Feature.Subscriptions.subscribeFired at ran
  obtain ⟨⟨subscribed, fired⟩, folded, ran⟩ := ok_bind ran
  obtain ⟨firings, resolved, ran⟩ := ok_bind ran
  cases ran
  have kept := foldlM_holds (holds := fun pair => (inv pair.1 ∧ stable pair.1) ∧
    ∀ item ∈ pair.2, item.kind.view.conditional.isSome = true ∧ Stored pair.1 item) _ ?step _ _ ⟨holds, found⟩ folded
  case step =>
    intro ⟨current, earlier⟩ entry next inside kept stepped
    obtain ⟨⟨opened, item⟩, subscribing, stepped⟩ := ok_bind stepped
    cases stepped
    have ⟨stays, new⟩ := stores _ _ _ _ inside kept.1 subscribing
    refine ⟨step _ _ _ _ inside kept.1 subscribing, fun other member => ?_⟩
    rcases List.mem_append.mp member with old | added
    · exact ⟨(kept.2 other old).1, stays other (kept.2 other old).2⟩
    · cases item with
      | none => cases added
      | some item => exact new other (by rw [List.mem_singleton.mp added])
  refine fireAll_keeps ops _ _ _ kept.1.1 fun item inside => ?_
  obtain ⟨source, member, same⟩ := resolveContests_keys resolved item inside
  exact (kept.2 source member).2.fireable (kept.2 source member).1 same

/-- The Conditional boundaries evaluated at a scope's opening keep `inv` and the scope occurrences and occurrences. -/
theorem enabledBoundaries_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx}
    {scope : ScopeOccurrenceId} {state after : State} {fired : List OpenItem} (holds : inv state)
    (ran : Feature.Subscriptions.enabledBoundaries ctx scope state = .ok (after, fired)) :
    inv after ∧ after.scopes = state.scopes ∧ after.occurrences = state.occurrences ∧
      ∀ item ∈ fired, item.kind.view.conditional.isSome = true ∧ Stored after item := by
  unfold Feature.Subscriptions.enabledBoundaries at ran
  split at ran
  · split at ran
    · cases ran
      exact ⟨holds, rfl, rfl, fun _ inside => by cases inside⟩
    · rename_i host _ _
      have open_ : ∀ item ∈ (inOpenOrder ctx.positionLe (state.attachedItems host)).filter
          (fun item => (ctx.program.boundary? item.element).isSome), Stored state item := fun item inside => by
        have attached := (List.mem_filter.mp inside).1
        rw [Laws.State.mem_inOpenOrder, Laws.State.attachedItems_def, Laws.State.itemsIn_def] at attached
        obtain ⟨key, -, filtered⟩ := List.mem_filterMap.mp attached
        exact .of_mem (Laws.State.mem_itemList.mpr ⟨key, (Option.filter_eq_some_iff.mp filtered).1⟩)
      have kept := foldlM_holds (holds := fun pair => ((inv pair.1 ∧ pair.1.scopes = state.scopes ∧
        pair.1.occurrences = state.occurrences) ∧ ∀ item ∈ (inOpenOrder ctx.positionLe
          (state.attachedItems host)).filter (fun item => (ctx.program.boundary? item.element).isSome), Stored pair.1 item) ∧
            ∀ item ∈ pair.2, item.kind.view.conditional.isSome = true ∧ Stored pair.1 item)
        _ ?_ _ _ ⟨⟨⟨holds, rfl, rfl⟩, open_⟩, fun _ inside => by cases inside⟩ ran
      · exact ⟨kept.1.1.1, kept.1.1.2.1, kept.1.1.2.2, kept.2⟩
      intro ⟨current, earlier⟩ item next inside ⟨⟨⟨kept, scopes, occurrences⟩, stored⟩, found⟩ stepped
      dsimp only at stepped
      split at stepped
      · cases stepped
        exact ⟨⟨⟨kept, scopes, occurrences⟩, stored⟩, found⟩
      · obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
        cases stepped
        obtain ⟨scopesKept, occurrencesKept, -⟩ := evaluateItem_frame evaluation
        refine ⟨⟨⟨evaluateItem_keeps ops kept (stored item inside) evaluation, scopesKept.trans scopes,
          occurrencesKept.trans occurrences⟩, fun other member => evaluateItem_stored evaluation (stored other member)⟩,
          fun other member => ?_⟩
        split at member
        · rcases List.mem_append.mp member with old | new
          · exact ⟨(found other old).1, evaluateItem_stored evaluation (found other old).2⟩
          · rw [List.mem_singleton.mp new]
            exact ⟨evaluateItem_fires (‹fires = true› ▸ evaluation), evaluateItem_stored evaluation (stored item inside)⟩
        · exact ⟨(found other member).1, evaluateItem_stored evaluation (found other member).2⟩
  · cases ran
    exact ⟨holds, rfl, rfl, fun _ inside => by cases inside⟩

/-- `subscribeFired` keeps `inv` and what the arming keeps beside it, when queuing a signal keeps that too. -/
theorem subscribeFired_frame {inv : State → Prop} (ops : SubscriptionsOps program inv) {α : Type} {ctx : Ctx}
    {state after : State} {prior : List OpenItem} {entries : List α} {answered : List OpenItem}
    {each : State → α → Except Failure (State × Option OpenItem)} (stable : State → Prop)
    (holds : inv state ∧ stable state)
    (found : ∀ item ∈ prior, item.kind.view.conditional.isSome = true ∧ Stored state item)
    (step : ∀ current entry next fired, entry ∈ entries → inv current ∧ stable current →
      each current entry = .ok (next, fired) → inv next ∧ stable next)
    (stores : ∀ current entry next fired, entry ∈ entries → inv current ∧ stable current →
      each current entry = .ok (next, fired) → (∀ item, Stored current item → Stored next item) ∧
        ∀ item, fired = some item → item.kind.view.conditional.isSome = true ∧ Stored next item)
    (signalled : ∀ current key write, stable current → stable (current.signal (.fire key (.condition write))))
    (ran : Feature.Subscriptions.subscribeFired ctx state prior entries each = .ok (after, answered)) :
    inv after ∧ stable after := by
  refine ⟨subscribeFired_keeps ops stable holds found step stores ran, ?_⟩
  unfold Feature.Subscriptions.subscribeFired at ran
  obtain ⟨⟨subscribed, fired⟩, folded, ran⟩ := ok_bind ran
  obtain ⟨firings, _, ran⟩ := ok_bind ran
  cases ran
  have kept := foldlM_holds (holds := fun pair => inv pair.1 ∧ stable pair.1) _
    (fun ⟨current, earlier⟩ entry next inside kept stepped => by
      obtain ⟨⟨opened, item⟩, subscribing, stepped⟩ := ok_bind stepped
      cases stepped
      exact step _ _ _ _ inside kept subscribing) _ _ holds folded
  unfold Feature.Subscriptions.fireAll
  exact foldl_inv (P := stable) _ (fun current item _ held => signalled current _ _ held) _ kept.2

/-! ## The frame of an arming inside a begin -/

/-- What an arming inside a begin (`Feature.Subscriptions.armBegun`) changes against the state `before` it began from:
it adds fresh unbegun reservations and items on them, hung only on occurrences begun before, rekinds items in place and
queues only firings; scope occurrences, feature slots, tokens and counters stay. Transitive, so each subscription of
the arming proves it alone (`ArmFrame.trans`), and it gives the begin's frame (`ArmFrame.begin`). -/
structure ArmFrame (before after : State) : Prop where
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  instances : ∀ x, after.instanceOf x = before.instanceOf x
  slots : after.slots = before.slots
  tokens : Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens before
  signals : ∀ signal ∈ Laws.State.allSignals after, signal ∈ Laws.State.allSignals before ∨ ∃ key fired, signal = .fire key fired
  kept : ∀ occurrence ∈ before.occurrences, occurrence ∈ after.occurrences
  added : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences ∨
    (¬ Laws.State.OccurrenceIssued before occurrence.id ∧ occurrence.begun = false)
  items : ∀ item ∈ itemList after.openItems,
    (∃ old ∈ itemList before.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo) ∨
      (¬ Laws.State.OccurrenceIssued before item.id.occurrence ∧ ∀ host, item.attachedTo = some host →
        ∃ occurrence ∈ before.occurrences, occurrence.id = host ∧ occurrence.begun = true)
  issued : Laws.State.OccurrenceGrows before after
  grows : Laws.State.ScopeGrows before after

theorem ArmFrame.refl (state : State) : ArmFrame state state :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, fun _ inside => .inl inside, fun _ inside => inside, fun _ inside => .inl inside,
    fun item inside => .inl ⟨item, inside, rfl, rfl⟩, .refl _, .refl _⟩

theorem ArmFrame.trans {a b c : State} (first : ArmFrame a b) (second : ArmFrame b c) : ArmFrame a c := by
  have unissued : ∀ id, ¬ Laws.State.OccurrenceIssued b id → ¬ Laws.State.OccurrenceIssued a id :=
    fun id fresh issued => fresh (first.issued id issued)
  refine ⟨second.scopeMap.trans first.scopeMap, second.scopeOrdinals.trans first.scopeOrdinals,
    fun x => (second.instances x).trans (first.instances x), second.slots.trans first.slots,
    second.tokens.trans first.tokens, fun signal inside => ?_, fun _ inside => second.kept _ (first.kept _ inside),
    fun occurrence inside => ?_, fun item inside => ?_, first.issued.trans second.issued, first.grows.trans second.grows⟩
  · rcases second.signals signal inside with old | fire
    · exact first.signals signal old
    · exact .inr fire
  · rcases second.added occurrence inside with old | ⟨fresh, unbegun⟩
    · exact first.added occurrence old
    · exact .inr ⟨unissued _ fresh, unbegun⟩
  · rcases second.items item inside with ⟨old, present, named, hung⟩ | ⟨fresh, hosts⟩
    · rcases first.items old present with ⟨older, present, named', hung'⟩ | ⟨fresh, hosts⟩
      · exact .inl ⟨older, present, named'.trans named, hung'.trans hung⟩
      · exact .inr ⟨named ▸ fresh, fun host attached => hosts host (hung.trans attached)⟩
    · refine .inr ⟨unissued _ fresh, fun host attached => ?_⟩
      obtain ⟨occurrence, present, named, begun⟩ := hosts host attached
      rcases first.added occurrence present with old | ⟨_, unbegun⟩
      · exact ⟨occurrence, old, named, begun⟩
      · rw [begun] at unbegun
        cases unbegun

/-- An arming's frame is the begin's: its reservations are fresh and unbegun, so no settled occurrence or beginnable
reservation reads them, and it queues no begin and no completion. -/
theorem ArmFrame.begin {before after : State} (frame : ArmFrame before after) : Laws.Step.BeginFrame before after := by
  have queued : ∀ request, Laws.State.Queued after request → Laws.State.Queued before request :=
    fun _ held => Laws.Step.queued_unfired frame.signals frame.tokens held
  have scopes : after.scopes = before.scopes := Laws.State.scopes_congr frame.scopeMap
  refine ⟨scopes, frame.kept, fun occurrence inside issued => ?_, frame.slots, frame.grows,
    fun _ settled => settled.transport frame.issued (fun occurrence inside _ => ?_) queued,
    fun scope id ready free => ⟨Laws.Step.beginnable_grow ready frame.issued frame.added frame.items scopes
      frame.instances, Laws.Step.unclaimed_unfired frame.slots frame.signals frame.tokens free⟩⟩
  · rcases frame.added occurrence inside with old | ⟨fresh, _⟩
    · exact old
    · exact absurd issued fresh
  · rcases frame.added occurrence inside with old | ⟨fresh, _⟩
    · exact .inl old
    · exact .inr fresh

private theorem mem_itemList_insert_sub {m : OpenItems} {key : ItemKey} {new item : OpenItem}
    (member : item ∈ itemList (m.insert key new)) : item = new ∨ item ∈ itemList m := by
  obtain ⟨k, found⟩ := Laws.State.mem_itemList.mp member
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inl (Option.some.inj found).symm
  · exact .inr (Laws.State.mem_itemList.mpr ⟨k, found⟩)

/-- Queuing a firing keeps an arming's frame. -/
theorem ArmFrame.fire {before state : State} (frame : ArmFrame before state) (key : ItemKey) (fired : Fired) :
    ArmFrame before (state.signal (.fire key fired)) := by
  have grows := Laws.State.signal_grows state (.fire key fired)
  rw [Laws.State.signal_eq] at grows ⊢
  have occurrences := Laws.State.occurrences_congr (s := state)
    (t := { state with batchSignals := state.batchSignals ++ [.fire key fired] }) rfl
  refine frame.trans ⟨rfl, rfl, Laws.State.instanceOf_congr rfl rfl, rfl, rfl, fun signal inside => ?_, fun _ inside => occurrences ▸ inside,
    fun _ inside => .inl (occurrences ▸ inside), fun item inside => .inl ⟨item, inside, rfl, rfl⟩, ?_, grows⟩
  rotate_left
  · exact .of_same rfl rfl rfl (.of_eq rfl)
  rcases List.mem_append.mp (show signal ∈ Laws.State.allSignals state ++ [.fire key fired] by
      simpa only [Laws.State.allSignals, List.append_assoc] using inside) with old | new
  · exact .inl old
  · exact .inr ⟨key, fired, List.mem_singleton.mp new⟩

/-- Rekinding an item in place keeps an arming's frame. -/
theorem ArmFrame.rekind (state : State) (id : ItemKey) (kind : OpenKind) : ArmFrame state (state.rekindItem id kind) := by
  rw [Laws.State.rekindItem_eq]
  have occurrences := Laws.State.occurrences_congr (s := state) (t := { state with
      openItems := state.openItems.modify id fun item => { item with kind }
      reachIn := reachUnmark (reachMark state.reachIn ((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }))
        ((state.openItems[id]?).toList.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }) ++
        (state.openItems[id]?).toList.flatMap OpenItem.elementReach).map (·.1)) }) rfl
  refine ⟨rfl, rfl, Laws.State.instanceOf_congr rfl rfl, rfl, by simp only [Laws.State.allQueuedTokens], fun _ inside => .inl ?_,
    fun _ inside => occurrences ▸ inside, fun _ inside => .inl (occurrences ▸ inside), fun item inside => ?_,
    .of_same rfl rfl rfl (.of_eq rfl), .of_same rfl rfl (.of_eq rfl)⟩
  · simpa only [Laws.State.allSignals] using inside
  obtain ⟨k, found⟩ := Laws.State.mem_itemList.mp inside
  dsimp only at found
  rw [Std.ExtTreeMap.getElem?_modify] at found
  split at found
  · obtain ⟨old, present, rfl⟩ := Option.map_eq_some_iff.mp found
    exact .inl ⟨old, Laws.State.mem_itemList.mpr ⟨_, present⟩, rfl, by simp [Laws.State.openItem_attachedTo_def]⟩
  · exact .inl ⟨item, Laws.State.mem_itemList.mpr ⟨k, found⟩, rfl, rfl⟩

/-- An item's evaluation keeps an arming's frame. -/
theorem evaluateItem_armFrame {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {state after : State}
    {fires : Bool} (ran : Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires)) :
    ArmFrame state after := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact .refl _ | exact .rekind _ _ _

/-- A subscription opened in a scope occurrence that stands, hung on nothing or on a begun occurrence, keeps an arming's
frame. -/
theorem openSubscription_armFrame {state : State} (fresh : Laws.State.IssuerFresh state) (kind : OpenKind)
    (element : ElementId) {scope : ScopeOccurrenceId} (stands : scope ∈ Laws.State.standingKeys state) (site : ItemSite)
    (hosted : ∀ host, site.host? = some host → ∃ occurrence ∈ state.occurrences, occurrence.id = host ∧
      occurrence.begun = true) :
    ArmFrame state (state.openSubscription kind element scope site).1 := by
  have grows := Laws.State.openSubscription_grows state kind element scope site fresh
  rw [Laws.State.openSubscription_eq state kind element scope site] at grows ⊢
  have reserves := Laws.State.reserve_reserves state element scope site.role
  generalize state.reserve element scope site.role = pair at reserves grows
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves grows ⊢
  have unissued : ¬ Laws.State.OccurrenceIssued state reservation.id := reserves.fresh fresh (reserves.placed ▸ stands)
  rw [Laws.State.putItem_eq] at grows ⊢
  refine ⟨reserves.scopeMap, reserves.scopeOrdinals, fun x => by
      rw [← reserves.instances x]; refine Laws.State.instanceOf_congr ?_ ?_ x <;> rfl, reserves.slots, reserves.tokens, fun _ inside => .inl (reserves.signals ▸ inside),
    fun _ inside => reserves.mem_of inside, fun occurrence inside => ?_, fun item inside => ?_,
    (reserves.occurrenceGrows fresh).trans (.of_same rfl rfl rfl
      (Laws.State.TableGrows.insert_insert (reserves.issuer fresh) rfl)), grows⟩
  · rcases reserves.mem_occurrences inside with old | new
    · exact .inl old
    · rw [new]
      exact .inr ⟨unissued, reserves.unbegun⟩
  · rcases mem_itemList_insert_sub inside with new | old
    · rw [new]
      exact .inr ⟨unissued, fun host attached => hosted host (by rwa [Laws.State.openItem_attachedTo_def] at attached)⟩
    · exact .inl ⟨item, reserves.itemMap.1 ▸ old, rfl, rfl⟩

/-- A subscription of an arming keeps its frame, under a well-formed issuer, in a scope occurrence that stands, hung on
nothing or on a begun occurrence. -/
theorem subscribe_armFrame {ctx : Ctx} {arming : Feature.Subscriptions.Arming} {state after : State}
    {subscription : Subscription} {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite}
    {evaluate : Bool} {fired : Option OpenItem} (fresh : Laws.State.IssuerFresh state)
    (stands : scope ∈ Laws.State.standingKeys state)
    (hosted : ∀ host, site.host? = some host → ∃ occurrence ∈ state.occurrences, occurrence.id = host ∧
      occurrence.begun = true)
    (ran : Feature.Subscriptions.subscribe ctx arming state subscription element scope site evaluate =
      .ok (after, fired)) : ArmFrame state after := by
  unfold Feature.Subscriptions.subscribe at ran
  obtain ⟨kind?, _, ran⟩ := ok_bind ran
  split at ran
  · cases ran
    exact .refl _
  · have opened := openSubscription_armFrame fresh ‹_› element stands site hosted
    dsimp only at ran
    split at ran
    · obtain ⟨⟨evaluated, fires⟩, evaluation, ran⟩ := ok_bind ran
      cases ran
      unfold Feature.Subscriptions.armed at evaluation
      split at evaluation
      · exact opened.trans (evaluateItem_armFrame evaluation)
      · cases evaluation
        exact opened
    · cases ran
      exact opened

/-- The Conditional boundaries evaluated at a scope's opening keep its frame. -/
theorem enabledBoundaries_armFrame {ctx : Ctx} {scope : ScopeOccurrenceId} {state after : State}
    {fired : List OpenItem} (ran : Feature.Subscriptions.enabledBoundaries ctx scope state = .ok (after, fired)) :
    ArmFrame state after := by
  unfold Feature.Subscriptions.enabledBoundaries at ran
  split at ran
  · split at ran
    · cases ran
      exact .refl _
    · refine foldlM_holds (holds := fun pair => ArmFrame state pair.1) _ ?_ _ _ (.refl _) ran
      intro ⟨current, earlier⟩ item next _ kept stepped
      dsimp only at stepped
      split at stepped
      · cases stepped
        exact kept
      · obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
        cases stepped
        exact kept.trans (evaluateItem_armFrame evaluation)
  · cases ran
    exact .refl _

/-- An Event Sub-Process start's item found for evaluation is an open item. -/
theorem evaluateStanding_ran {ctx : Ctx} {start : ElementId} {scope : ScopeOccurrenceId} {state after : State}
    {fired : Option OpenItem} (ran : Feature.Subscriptions.evaluateStanding ctx start scope state = .ok (after, fired)) :
    (after = state ∧ fired = none) ∨ ∃ item trigger fires, Stored state item ∧
      Feature.Subscriptions.evaluateItem ctx item trigger state = .ok (after, fires) ∧
        fired = if fires then some item else none := by
  unfold Feature.Subscriptions.evaluateStanding at ran
  dsimp only at ran
  split at ran
  · rename_i item trigger found _
    obtain ⟨⟨evaluated, fires⟩, evaluation, ran⟩ := ok_bind ran
    cases ran
    have member := List.mem_of_find?_eq_some found
    rw [Laws.State.itemsIn_def] at member
    obtain ⟨key, -, filtered⟩ := List.mem_filterMap.mp member
    exact .inr ⟨item, trigger, fires,
      .of_mem (Laws.State.mem_itemList.mpr ⟨key, (Option.filter_eq_some_iff.mp filtered).1⟩), evaluation, rfl⟩
  · cases ran
    exact .inl ⟨rfl, rfl⟩

/-- The Event Sub-Process starts of a scope occurrence that stands, opened, evaluated or both, keep `inv` and an
arming's frame: the scope occurrence anchors them. -/
theorem armStarts_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {stage : Feature.Subscriptions.StartsStage} {scope : ScopeOccurrenceId} {prior : List OpenItem}
    {state after : State} {fired : List OpenItem} (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (opens : OpensKeep inv)
    (holds : inv state) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (found : ∀ item ∈ prior, item.kind.view.conditional.isSome = true ∧ Stored state item)
    (ran : Feature.Subscriptions.armStarts ctx stage scope prior state = .ok (after, fired)) :
    inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.armStarts at ran
  have result := subscribeFired_frame ops (fun current => (Hosted scope none current ∧ current.scopes = state.scopes ∧
      current.slots.instances = state.slots.instances) ∧ Laws.State.ScopeGrows state current ∧ ArmFrame state current)
    ⟨holds, ⟨⟨stands, nofun⟩, rfl, rfl⟩, .refl _, .refl _⟩ found
    (fun current child _ _ inside held subscribing => ?_) (fun current child _ _ _ held subscribing => ?_)
    (fun current key write held => by
      have fired := held.2.2.fire key (.condition write)
      rw [Laws.State.signal_eq] at fired ⊢
      exact ⟨held.1, held.2.1, fired⟩) ran
  · exact ⟨result.1, result.2.2.2⟩
  rotate_left
  · dsimp only at subscribing
    split at subscribing
    · cases subscribing
      exact ⟨fun _ => id, fun _ none_ => by cases none_⟩
    rename_i eventSubProcess subscription interrupting _
    have opened : ∀ {evaluate next answered}, Feature.Subscriptions.openStart ctx scope evaluate current
        (Feature.Subscriptions.startEvent? ctx eventSubProcess) subscription interrupting = .ok (next, answered) →
          (∀ item, Stored current item → Stored next item) ∧
            ∀ item, answered = some item → item.kind.view.conditional.isSome = true ∧ Stored next item := by
      intro evaluate next answered entering
      unfold Feature.Subscriptions.openStart at entering
      obtain ⟨kind?, _, entering⟩ := ok_bind entering
      split at entering
      · exact subscribe_stored opens held.1 held.2.1.1.1 entering
      · cases entering
        exact ⟨fun _ => id, fun _ none_ => by cases none_⟩
      · cases entering
    split at subscribing
    · exact opened subscribing
    · exact opened subscribing
    cases started : Feature.Subscriptions.startEvent? ctx eventSubProcess with
    | none =>
      simp only [started, Option.map_none, Option.getD_none] at subscribing
      cases subscribing
      exact ⟨fun _ => id, fun _ none_ => by cases none_⟩
    | some start =>
      simp only [started, Option.map_some, Option.getD_some] at subscribing
      rcases evaluateStanding_ran subscribing with ⟨rfl, rfl⟩ | ⟨item, trigger, fires, ⟨stored, evaluation, rfl⟩⟩
      · exact ⟨fun _ => id, fun _ none_ => by cases none_⟩
      · refine ⟨fun _ => evaluateItem_stored evaluation, fun other answered => ?_⟩
        split at answered
        · cases answered
          exact ⟨evaluateItem_fires (‹fires = true› ▸ evaluation), evaluateItem_stored evaluation stored⟩
        · cases answered
  dsimp only at subscribing
  split at subscribing
  · cases subscribing
    exact held
  rename_i eventSubProcess subscription interrupting typed
  obtain ⟨⟨header, payload⟩, declared, started⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.mp started
  have named : child.header.id = eventSubProcess := by
    rw [Laws.Step.scope?_header declared]
    exact congrArg Prod.fst same
  have opened : ∀ {evaluate next answered}, Feature.Subscriptions.openStart ctx scope evaluate current
      (Feature.Subscriptions.startEvent? ctx eventSubProcess) subscription interrupting = .ok (next, answered) →
        inv next ∧ (Hosted scope none next ∧ next.scopes = state.scopes ∧ next.slots.instances = state.slots.instances) ∧
          Laws.State.ScopeGrows state next ∧ ArmFrame state next := by
    intro evaluate next answered entering
    unfold Feature.Subscriptions.openStart at entering
    obtain ⟨kind?, _, entering⟩ := ok_bind entering
    split at entering
    · rename_i start _ found _
      have next := subscribe_covers ops (by simp) (by simp) ⟨held.1, held.2.1⟩ (startEvent_reservable found)
        (startEvent_declared found) (fun _ => startEvent_repeatable found)
        (Laws.Flow.Anchored.held holds held.2.2.1 (fun _ inside => held.2.1.2.1 ▸ inside)
          (fun _ _ inside => held.2.1.2.2 ▸ inside) (startEvent_child found)
          (.inl (.inr (.inr (.inl ⟨stands, child, inside, named⟩))))) entering
      have standing : scope ∈ Laws.State.standingKeys _ :=
        have ⟨entry, present, same⟩ := held.2.1.1.1
        List.mem_map.mpr ⟨entry, present, same⟩
      exact ⟨next.1, next.2, held.2.2.1.trans (subscribe_grows (issuer _ held.1) entering),
        held.2.2.2.trans (subscribe_armFrame (issuer _ held.1) standing (fun _ none_ => by simp at none_) entering)⟩
    · cases entering
      exact held
    · cases entering
  split at subscribing
  · exact opened subscribing
  · exact opened subscribing
  cases started : Feature.Subscriptions.startEvent? ctx eventSubProcess with
  | none =>
    simp only [started, Option.map_none, Option.getD_none] at subscribing
    cases subscribing
    exact held
  | some start =>
    simp only [started, Option.map_some, Option.getD_some] at subscribing
    rcases evaluateStanding_ran subscribing with ⟨rfl, _⟩ | ⟨item, trigger, fires, ⟨stored, evaluation, _⟩⟩
    · exact held
    · obtain ⟨scopes, occurrences, instances⟩ := evaluateItem_frame evaluation
      exact ⟨evaluateItem_keeps ops held.1 stored evaluation,
        ⟨held.2.1.1.congr scopes fun _ inside => occurrences ▸ inside, scopes.trans held.2.1.2.1,
          instances.trans held.2.1.2.2⟩,
        held.2.2.1.trans (evaluateItem_grows evaluation), held.2.2.2.trans (evaluateItem_armFrame evaluation)⟩

/-- `Hooks.openRoot` keeps `inv` and an arming's frame for a root that stands. -/
theorem openRoot_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {state after : State}
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (opens : OpensKeep inv) (holds : inv state)
    (stands : ∃ entry ∈ state.scopes, entry.id = State.root)
    (ran : Feature.Subscriptions.openRoot ctx state = .ok after) : inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.openRoot at ran
  simp only [Functor.map, Except.map] at ran
  split at ran <;> cases ran
  rename_i arming
  exact armStarts_frame ops issuer opens holds stands (fun _ inside => by cases inside) arming

/-- A begin's work on the Event Sub-Process starts of the scope occurrence its entry opened keeps `inv` and an arming's
frame for a scope occurrence that stands. -/
theorem armOpened_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {stage : Feature.Subscriptions.StartsStage} {scope : ScopeOccurrenceId}
    {state after : State} {fired : List OpenItem} (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (opens : OpensKeep inv)
    (holds : inv state) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Subscriptions.armOpened ctx stage (some scope) state = .ok (after, fired)) :
    inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.armOpened at ran
  obtain ⟨⟨evaluated, boundaries⟩, evaluation, ran⟩ := ok_bind ran
  obtain ⟨kept, scopes, _, found⟩ := enabledBoundaries_keeps ops holds evaluation
  have result := armStarts_frame ops issuer opens kept (scopes ▸ stands) found ran
  exact ⟨result.1, (enabledBoundaries_armFrame evaluation).trans result.2⟩

/-- An Event-Based Gateway's arms opened inside its occurrence's begin keep `inv` and an arming's frame, the occurrence
begun and standing in a scope occurrence that stands, which anchors the catch Events its flows reach. -/
theorem gatewayArms_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {host : Occurrence}
    {header : Header} {payload : GatewayPayload} {state after : State} {fired : List OpenItem}
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (opens : OpensKeep inv) (holds : inv state)
    (member : host ∈ state.occurrences) (begun : host.begun = true) (stands : ∃ entry ∈ state.scopes, entry.id = host.scope)
    (found : (ctx.program.element? host.element).bind (·.gateway?) = some (header, payload))
    (ran : Feature.Subscriptions.gatewayArms ctx host payload state = .ok (after, fired)) :
    inv after ∧ after.scopes = state.scopes ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.gatewayArms at ran
  obtain ⟨located, locatedIs, typed⟩ := Option.bind_eq_some_iff.mp found
  have hosted : Hosted host.scope (some host.id) state :=
    ⟨stands, fun id same => by cases same; exact ⟨host, member, rfl, begun, rfl⟩⟩
  have framed := subscribeFired_frame ops (fun current => (Hosted host.scope (some host.id) current ∧
      current.scopes = state.scopes ∧ current.slots.instances = state.slots.instances) ∧
      Laws.State.ScopeGrows state current ∧ ArmFrame state current)
    ⟨holds, ⟨hosted, rfl, rfl⟩, .of_same rfl rfl (.of_eq rfl), .refl _⟩
    (fun _ inside => by cases inside)
    (fun current flow _ _ inside kept subscribing => by
      dsimp only at subscribing
      split at subscribing
      · rename_i element subscription arm
        have next := subscribe_covers ops (by simp) (by simp) ⟨kept.1, kept.2.1⟩ (gatewayArm_reservable arm)
          (gatewayArm_declared arm) (fun repeated => by simp at repeated)
          (Laws.Flow.Anchored.held holds kept.2.2.1 (fun _ held => kept.2.1.2.1 ▸ held)
            (fun _ _ held => kept.2.1.2.2 ▸ held)
            (.inr (.inr (.inr (.inr (.inl ⟨flow, .inl ⟨located, locatedIs, .inr (.inr ⟨_, payload, typed, .inl inside⟩)⟩,
              gatewayArm_target arm⟩)))))
            (.inl (.inl ⟨host, member, rfl, rfl⟩))) subscribing
        have standing : host.scope ∈ Laws.State.standingKeys current :=
          have ⟨entry, present, same⟩ := kept.2.1.1.1
          List.mem_map.mpr ⟨entry, present, same⟩
        have begunHost : ∀ id, ItemSite.host? (.arm host.id) = some id → ∃ occurrence ∈ current.occurrences,
            occurrence.id = id ∧ occurrence.begun = true := fun id named =>
          have ⟨occurrence, present, same, ⟨flag, _⟩⟩ := kept.2.1.1.2 id (by simpa using named)
          ⟨occurrence, present, same, flag⟩
        exact ⟨next.1, next.2, kept.2.2.1.trans (subscribe_grows (issuer _ kept.1) subscribing),
          kept.2.2.2.trans (subscribe_armFrame (issuer _ kept.1) standing begunHost subscribing)⟩
      · cases subscribing)
    (fun _ _ _ _ _ kept subscribing => by
      dsimp only at subscribing
      split at subscribing
      · exact subscribe_stored opens kept.1 kept.2.1.1.1 subscribing
      · cases subscribing)
    (fun current key write kept => by
      have fired := kept.2.2.fire key (.condition write)
      rw [Laws.State.signal_eq] at fired ⊢
      exact ⟨kept.1, kept.2.1, fired⟩)
    ran
  exact ⟨framed.1, framed.2.1.2.1, framed.2.2.2⟩

/-- `Hooks.armBegun` keeps `inv` and an arming's frame for a begun host that stands in a scope occurrence that stands, and a scope occurrence
its entry entered that stands: the host anchors the boundaries or arms it opens, and the entered scope occurrence anchors
its Event Sub-Process starts (`armOpened_frame`). -/
theorem armBegun_frame {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv) {host : Occurrence}
    {boundaries : Bool} {opened : Option ScopeOccurrenceId} {state after : State} {interrupted : Bool}
    (issuer : ∀ s, inv s → Laws.State.IssuerFresh s) (opens : OpensKeep inv) (holds : inv state)
    (member : host ∈ state.occurrences) (begun : host.begun = true) (stands : ∃ entry ∈ state.scopes, entry.id = host.scope)
    (entered : ∀ scope, opened = some scope → ∃ entry ∈ state.scopes, entry.id = scope)
    (ran : Feature.Subscriptions.armBegun ctx host boundaries opened state = .ok (after, interrupted)) :
    inv after ∧ ArmFrame state after := by
  unfold Feature.Subscriptions.armBegun at ran
  obtain ⟨⟨armed, hostFired⟩, boundaried, ran⟩ := ok_bind ran
  have first : inv armed ∧ armed.scopes = state.scopes ∧ ArmFrame state armed := by
    unfold Feature.Subscriptions.armHost at boundaried
    split at boundaried
    · cases boundaried
      exact ⟨holds, rfl, .refl _⟩
    split at boundaried
    · split at boundaried
      · rename_i payload gated
        exact gatewayArms_frame ops issuer opens holds member begun stands gated boundaried
      · cases boundaried
    rename_i envelope found
    obtain ⟨located, locatedIs, has⟩ := Option.bind_eq_some_iff.mp found
    have hosted : Hosted host.scope (some host.id) state :=
      ⟨stands, fun id same => by cases same; exact ⟨host, member, rfl, begun, rfl⟩⟩
    have framed := subscribeFired_frame ops (fun current => (Hosted host.scope (some host.id) current ∧
        current.scopes = state.scopes ∧ current.slots.instances = state.slots.instances) ∧
        Laws.State.ScopeGrows state current ∧ ArmFrame state current)
      ⟨holds, ⟨hosted, rfl, rfl⟩, .of_same rfl rfl (.of_eq rfl), .refl _⟩
      (fun _ inside => by cases inside)
      (fun current boundary _ _ inside kept subscribing =>
        have next := subscribe_covers ops (by simp) (by simp) ⟨kept.1, kept.2.1⟩
          (.inl (Laws.IL.boundaryOf_envelope found inside))
          (show Laws.State.Declares ctx.program (.boundary host.id) boundary.id from
            Laws.IL.boundary?_isSome (Laws.IL.element?_mem locatedIs) has inside)
          (fun _ => .inl (Laws.IL.boundaryOf_envelope found inside))
          (Laws.Flow.Anchored.held holds kept.2.2.1 (fun _ held => kept.2.1.2.1 ▸ held)
            (fun _ _ held => kept.2.1.2.2 ▸ held)
            (.inr (.inr (.inr (.inl ⟨located, envelope, locatedIs, has, boundary, inside, rfl⟩))))
            (.inl (.inl ⟨host, member, rfl, rfl⟩))) subscribing
        have standing : host.scope ∈ Laws.State.standingKeys current :=
          have ⟨entry, present, same⟩ := kept.2.1.1.1
          List.mem_map.mpr ⟨entry, present, same⟩
        have begunHost : ∀ id, ItemSite.host? (.boundary host.id) = some id → ∃ occurrence ∈ current.occurrences,
            occurrence.id = id ∧ occurrence.begun = true := fun id named =>
          have ⟨occurrence, present, same, ⟨flag, _⟩⟩ := kept.2.1.1.2 id (by simpa using named)
          ⟨occurrence, present, same, flag⟩
        ⟨next.1, next.2, kept.2.2.1.trans (subscribe_grows (issuer _ kept.1) subscribing),
          kept.2.2.2.trans (subscribe_armFrame (issuer _ kept.1) standing begunHost subscribing)⟩)
      (fun _ _ _ _ _ kept subscribing => subscribe_stored opens kept.1 kept.2.1.1.1 subscribing)
      (fun current key write kept => by
        have fired := kept.2.2.fire key (.condition write)
        rw [Laws.State.signal_eq] at fired ⊢
        exact ⟨kept.1, kept.2.1, fired⟩)
      boundaried
    exact ⟨framed.1, framed.2.1.2.1, framed.2.2.2⟩
  dsimp only at ran
  obtain ⟨⟨opening, scopeFired⟩, scoping, ran⟩ := ok_bind ran
  cases ran
  cases opened with
  | none =>
    unfold Feature.Subscriptions.armOpened at scoping
    cases scoping
    exact ⟨first.1, first.2.2⟩
  | some scope =>
  obtain ⟨scopeEntry, inside, named⟩ := entered scope rfl
  have second := armOpened_frame ops issuer opens first.1 ⟨scopeEntry, first.2.1 ▸ inside, named⟩ scoping
  exact ⟨second.1, first.2.2.trans second.2⟩

/-- Queuing firings keeps an arming's frame. -/
theorem fireAll_armFrame {before state : State} (frame : ArmFrame before state) (write : Option WriteEvent)
    (items : List OpenItem) : ArmFrame before (Feature.Subscriptions.fireAll write items state) := by
  unfold Feature.Subscriptions.fireAll
  induction items generalizing state with
  | nil => exact frame
  | cons item rest next => exact next (frame.fire _ _)

/-- `Hooks.written` keeps an arming's frame: it evaluates open items in place and queues their firings. -/
theorem offerWrites_armFrame {ctx : Ctx} {writes : List WriteEvent} {state after : State}
    (ran : Feature.Subscriptions.offerWrites ctx writes state = .ok after) : ArmFrame state after := by
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨offered, _⟩, folded, ran⟩ := ok_bind ran
  cases ran
  refine foldlM_holds (holds := fun pair => ArmFrame state pair.1) _ ?_ _ _ (.refl _) folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := ok_bind stepped
  obtain ⟨firings, resolved, stepped⟩ := ok_bind stepped
  cases stepped
  have evaluatedFrame := foldlM_holds (holds := fun pair => ArmFrame state pair.1) _ ?step _ _ kept inner
  · exact fireAll_armFrame evaluatedFrame _ _
  case step =>
    intro ⟨current, fired⟩ ⟨item, trigger⟩ next _ kept stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    exact kept.trans (evaluateItem_armFrame evaluation)

/-- `Hooks.written` told of no writes changes nothing: what the T57 join and scope-entry diamonds ask of their hooks
(`Proofs.Step.registered_unwritten`). -/
theorem offerWrites_nil (ctx : Ctx) (state : State) : Feature.Subscriptions.offerWrites ctx [] state = .ok state := by
  unfold Feature.Subscriptions.offerWrites
  rfl

/-- `Hooks.written` keeps `inv`. -/
theorem offerWrites_keeps {inv : State → Prop} (ops : SubscriptionsOps program inv) {ctx : Ctx} {writes : List WriteEvent}
    {state after : State} (holds : inv state) (ran : Feature.Subscriptions.offerWrites ctx writes state = .ok after) :
    inv after := by
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨offered, _⟩, folded, ran⟩ := ok_bind ran
  cases ran
  refine foldlM_holds (holds := fun pair => inv pair.1) _ ?_ _ _ holds folded
  intro ⟨current, earlier⟩ write next _ kept stepped
  obtain ⟨⟨evaluated, fired⟩, inner, stepped⟩ := ok_bind stepped
  obtain ⟨firings, resolved, stepped⟩ := ok_bind stepped
  cases stepped
  have evaluated := foldlM_holds (holds := fun pair => (inv pair.1 ∧
    ∀ offer ∈ Feature.Subscriptions.writeCandidates ctx current write, Stored pair.1 offer.1) ∧
      ∀ item ∈ pair.2, item.kind.view.conditional.isSome = true ∧ Stored pair.1 item) _ ?step _ _
    ⟨⟨kept, fun offer inside => ?candidate⟩, fun _ inside => by cases inside⟩ inner
  · refine fireAll_keeps ops _ _ _ evaluated.1.1 fun item inside => ?_
    obtain ⟨source, member, same⟩ := resolveContests_keys resolved item inside
    exact (evaluated.2 source member).2.fireable (evaluated.2 source member).1 same
  case step =>
    intro ⟨state, fired⟩ ⟨item, trigger⟩ next inside ⟨⟨kept, stored⟩, found⟩ stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := ok_bind stepped
    cases stepped
    have candidate := List.mem_mergeSort.mp inside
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

/-- `Hooks.trigger` keeps `inv` for an item that is open. -/
theorem trigger_keeps {inv : State → Prop} {ctx : Ctx} (ops : SubscriptionsOps ctx.program inv)
    {hooks : Feature.Subscriptions.SubscriptionsHooks} {item : OpenItem} {fired : Fired} {state after : State}
    (holds : inv state) (member : item ∈ itemList state.openItems)
    (first : ∀ at_, fired = .timer at_ → Laws.State.InputStart state)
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
          cases ran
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
      · split at ran
        · split at ran
          · cases ran
            exact ops.jobHandler _ _ _ holds member ‹item.site = _› ‹item.scope.parent? = some _›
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
      dsimp only at ran
      split at ran
      · split at ran
        · cases ran
        · cases ran
          rw [Laws.Hooks.fire_eq]
          split
          · exact ops.interruptComplete _ _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same => by
              cases same; exact fun _ inside => boundary_lists ‹_› inside
          · contradiction
      · rcases afterFiring_cases state item with same | same | ⟨detail, timed, same⟩ <;> rw [same] at ran <;> cases ran <;>
          rw [Laws.Hooks.fire_eq] <;> split <;> first | contradiction | skip
        · exact ops.occur _ _ _ _ _ holds member (named ▸ bounded) named fun _ same => by
            cases same; exact fun _ inside => boundary_lists ‹_› inside
        · exact ops.closeComplete _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same => by
            cases same; exact fun _ inside => boundary_lists ‹_› inside
        · exact ops.reopenComplete _ _ _ _ _ holds member timed (by simp [‹item.site = _›]) (.inl bounded) (.inl bounded) fun _ same => by cases same; exact fun _ inside => boundary_lists ‹_› inside
    · cases ran
  · rename_i gateway sited
    split at ran
    · unfold Feature.Subscriptions.fireCatch at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      cases ran
      exact ops.gatewayComplete _ _ _ _ _ holds member (by rw [Laws.State.openItem_attachedTo_def, sited]; simp)
        fun _ same => by cases same
    · cases ran
  · split at ran
    · unfold Feature.Subscriptions.fireCatch at ran
      obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
      cases admitFiring_state admission
      cases ran
      exact ops.closeComplete _ _ _ _ holds member (by simp [‹item.site = _›]) fun _ same => by cases same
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
        exact .inr ⟨found, Laws.IL.element?_mem located, Laws.IL.element?_header located, by rw [started]; rfl⟩
      unfold Feature.Subscriptions.fireEventStart at ran
      dsimp only at ran
      split at ran
      · cases ran
      · obtain ⟨⟨admitted, values⟩, admission, ran⟩ := ok_bind ran
        cases admitFiring_state admission
        dsimp only at ran
        split at ran
        · cases ran
          exact ops.insideBegin _ _ _ _ holds member ‹item.site = _› start linked
        · rcases afterFiring_cases state item with same | same | ⟨detail, timed, same⟩ <;> rw [same] at ran <;> cases ran
          · exact ops.bareBegin _ _ _ _ holds member linked
          · exact ops.closeBegin _ _ _ _ holds member ‹item.site = _› start linked
          · exact ops.reopenBegin _ _ _ _ _ holds member timed ‹item.site = _› start reservable repeatable linked
    · cases ran

/-! ## Checks a well-formed state never reaches

What `Laws.State.ItemsSited` says of where an open item's kind, site and job phase stand makes some of
`Feature.Subscriptions`' invariant failures unreachable; the code keeps each check. -/

/-- A `before` job's flow ends at its element (`JobPhase.Stands`), so its run begins the element afresh:
`job-arrival-elsewhere` is unreachable from a well-formed state. -/
theorem fireJob_before {ctx : Ctx} {state : State} {item : OpenItem} {job : JobDetail} {incoming : Option FlowId}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (found : item.kind.view.job = some job) (phase : job.phase = .before incoming) :
    Feature.Subscriptions.fireJob ctx item job state =
      .ok (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) [] .outward)).signal
        (.begin { element := item.element, scope := item.scope, incoming })) := by
  obtain ⟨_, stands⟩ := Laws.State.job_stands formed member found
  unfold Feature.Subscriptions.fireJob
  rw [phase] at stands ⊢
  have ends := (Laws.State.stands_before.mp stands).2
  cases incoming with
  | none => simp
  | some flow => simp [ends flow rfl]

/-- A `finish` job's element has no outgoing flow (`JobPhase.Stands`), so its run completes its anchor by none:
`job-finish-with-outflow` is unreachable from a well-formed state. -/
theorem fireJob_finish {ctx : Ctx} {state : State} {item : OpenItem} {job : JobDetail}
    (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (found : item.kind.view.job = some job) (phase : job.phase = .finish) :
    Feature.Subscriptions.fireJob ctx item job state =
      .ok ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) [] .outward)) := by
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
      .ok (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) [] .outward)).signal
        (.begin { element := item.element, scope := item.scope, continuation := .compensation run })) := by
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

/-- An open item's anchor stands (`Laws.State.Owned.itemOccurrences`), so an instance's job finds its held
reservation: `job-instance-without-anchor` is unreachable from a well-formed state (R-01). -/
theorem fireInstance_anchored {program : Program} {state : State} {item : OpenItem}
    (formed : Laws.State.WellFormed program state) (member : item ∈ itemList state.openItems) :
    (state.occurrence? item.id.occurrence).isSome = true := by
  obtain ⟨occurrence, present, named, -⟩ := formed.owned.itemOccurrences item member
  rw [Laws.State.occurrence?_find formed.distinct.occurrencesKeyed]
  exact List.find?_isSome.mpr ⟨occurrence, present, by simp [named]⟩

/-- A cycle Timer stands where a Timer may repeat (`Laws.State.Repeatable`): a boundary, or a start Event that
`Program.element?` finds under identifiers the program keeps distinct (`Laws.MultiInstance.IdsUnique.headers`, the model
premise), so its first failure arms its next occurrence: `timer-follow-up-without-subscription` is unreachable from a
well-formed state. -/
theorem setJobRetries_follows {ctx : Ctx} {state : State} {item : OpenItem} {timer next : TimerDetail} {retries : Nat}
    {dueMs : Option Nat} (formed : Laws.State.WellFormed ctx.program state)
    (headers : (ctx.program.elements.map (·.header.id)).Nodup) (member : item ∈ itemList state.openItems)
    (unjobbed : item.kind.view.job = none) (found : item.kind.view.timer = some timer)
    (follows : Feature.Subscriptions.followUp timer = some next) :
    ∃ after, Feature.Subscriptions.setJobRetries ctx item retries dueMs state = .ok after := by
  have recurs : timer.recurrence.isSome = true := by
    unfold Feature.Subscriptions.followUp at follows
    split at follows <;> simp_all
  have repeatable := ((formed.sited item member).1.timer found).2 recurs
  unfold Feature.Subscriptions.setJobRetries
  rw [unjobbed, found]
  dsimp only
  rw [follows]
  dsimp only
  cases bounded : ctx.program.boundary? item.element with
  | some _ => exact ⟨_, rfl⟩
  | none =>
    have started : ((ctx.program.element? item.element).bind (·.start?)).isSome = true := by
      rcases repeatable with ⟨host, hostIn, envelope, declared⟩ | ⟨start, startIn, named, isStart⟩
      · obtain ⟨has, boundary, inside, named⟩ := declared
        have boundaryFound := Laws.IL.boundary?_isSome hostIn has inside
        simp [named, bounded] at boundaryFound
      · rw [Laws.IL.element?_unique startIn named fun other otherIn same =>
          Laws.State.nodup_map_eq headers otherIn startIn (same.trans named.symm)]
        exact isStart
    obtain ⟨_, start⟩ := Option.isSome_iff_exists.mp started
    rw [start]
    exact ⟨_, rfl⟩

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
  obtain ⟨job, same⟩ := fits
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
  obtain ⟨found, bounded⟩ := Option.isSome_iff_exists.mp fits.2
  refine ⟨found, bounded, ?_⟩
  unfold Feature.Subscriptions.trigger
  simp only [site, bounded]

/-- An Event-Based Gateway arm's site declares a catch Event, so its firing fires it and completes the gateway. -/
theorem trigger_arm {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} {gateway : OccurrenceId} (formed : Laws.State.WellFormed ctx.program state)
    (member : item ∈ itemList state.openItems) (site : item.site = .arm gateway) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
        else Feature.Subscriptions.fireCatch hooks ctx subscription (some gateway) item fired state := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨subscription, caught⟩ := Option.isSome_iff_exists.mp fits.2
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
fires it. -/
theorem trigger_wait {hooks : Feature.Subscriptions.SubscriptionsHooks} {ctx : Ctx} {state : State} {item : OpenItem}
    {fired : Fired} (formed : Laws.State.WellFormed ctx.program state) (member : item ∈ itemList state.openItems)
    (site : item.site = .wait) (subscribed : Laws.State.Subscribed item.kind)
    (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    ∃ subscription, ((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?) = some subscription ∧
      Feature.Subscriptions.trigger hooks ctx item fired state =
        if Feature.Subscriptions.retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted")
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
  obtain ⟨job, jobbed⟩ := placed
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
write's scope occurrence, or is attached to the occurrence that owns it (`Owned.attachments`, `OwnedBelow`). -/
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
  unfold Feature.Subscriptions.homeScope at walked
  cases hung : item.attachedTo with
  | none =>
    simp only [hung] at walked
    exact byRange (inSubtree_within walked)
  | some host =>
    simp only [hung, ownScope_eq] at walked
    cases local_ : (s.ownedBy host).find? (·.calledInstance.isNone) with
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
        rw [attachedItems_eq formed.attached host]
        refine List.mem_map.mpr ⟨item, List.mem_filter.mpr ⟨listed, by simp [hung]⟩, keyed⟩
      · obtain ⟨occurrence, present, named, facts⟩ := formed.owned.attachments item listed host hung
        have placed := facts.2
        have link := formed.ownedBelow entry inScopes occurrence present (by rw [owner, named])
        have up : entry.id.parent? = some item.scope := by rw [← placed]; exact link
        exact byRange (atOrBelow_parent up within same)

end Offered


/-! ## What a subscription opens with reads only the names its trigger declares -/

open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

section Reads

variable {ctx : Ctx} {context : EvalContext} {variables : List (String × Value)}

/-- **What a subscription waits for reads only `armingReads`**, its Timer value in one context and its name in the other. -/
theorem waitKind_reads (declared : Declared ctx) {values names : EvalContext} {own outer : List (String × Value)} {repeats : Bool}
    {subscription : Subscription} (inside : SameAt (armingReads subscription.trigger) values.variables own)
    (around : SameAt (armingReads subscription.trigger) names.variables outer) :
    Feature.Subscriptions.waitKind ctx { values := { values with variables := own }, names := { names with variables := outer }, repeats } subscription =
      Feature.Subscriptions.waitKind ctx { values, names, repeats } subscription := by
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
    cases schedule : payload.schedule <;> rw [schedule] at text <;> simp only [Laws.IL.schedule_value] at text <;>
      simp only [Feature.Subscriptions.timerDetail, schedule, text]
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

end Kernel.Laws.Subscriptions
