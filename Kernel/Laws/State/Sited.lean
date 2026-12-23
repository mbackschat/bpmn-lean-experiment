module

public import Kernel.State.Tree
public import Kernel.Laws.IL.Sites

/-! # Laws of the kernel state: where an open item stands

The clause of the state invariant (`Kernel.Laws.State.WellFormed.sited`) that places every open item: where its kind
may stand (`Sited`), where its site may (`SiteFits`), and, for a job, where its anchor does, as its phase says
(`JobPhase.Stands` at `jobPlace`), so that the readers of an item's kind, site and phase find what they read. Split
from `Kernel.Laws.State.Invariant` along that contract (guard 10). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- What an item waits for is a trigger, not work: no effect result or incident command closes it. An asynchronous
continuation's job waits for its job input, as a Timer for its fire, so it awaits a trigger on an unbegun anchor. -/
def AwaitsTrigger (kind : OpenKind) : Prop := kind.view.effect = none ∧ kind.view.incident = none

/-- Where a repeating Timer may wait: a boundary, a start Event (`Feature.Subscriptions.Arming.repeats`), or a User Task
with a timeout listener. -/
def Repeatable (program : Program) (element : ElementId) : Prop :=
  Laws.IL.BoundaryOf program element ∨ (∃ start ∈ program.elements, start.header.id = element ∧ start.start?.isSome = true) ∨
    Laws.IL.TimesOut program element

/-- Where an item of `kind` stands at `element` (opener reshape P, owner 2026-12-11; hub class H4): a User Task at an
Activity, a Message at an Activity or a subscription's element, a Signal at a subscription's element, a Timer there
or at a User Task with a timeout listener (which of them its site says, `TimerStands`), a
repeating one `Repeatable`, an effect or incident at an Activity or an Event. Where a job stands depends on its anchor too,
which `ItemsSited` reads (`JobPhase.Stands`). -/
def Sited (program : Program) (kind : OpenKind) (element : ElementId) : Prop :=
  let activity := ((program.element? element).bind (·.activity?)).isSome = true
  (kind.view.userTask.isSome = true → activity) ∧ (kind.view.channel.isSome = true → activity ∨ Laws.IL.Reservable program element) ∧
    (kind.view.signal.isSome = true → Laws.IL.Reservable program element) ∧
    (kind.view.timer.isSome = true → Laws.IL.Reservable program element ∨ Laws.IL.TimesOut program element) ∧
    (kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true → activity ∨ ((program.element? element).bind (·.event?)).isSome = true) ∧
    ∀ timer, kind.view.timer = some timer → timer.recurrence.isSome = true → Repeatable program element

/-- The element a subscription's site names declares that site's subscription, read as `Feature.Subscriptions.trigger`
reads it: a boundary's is a boundary (`Program.boundary?`), an Event-Based Gateway arm's or a catch Event's own wait's
a catch Event, an Event Sub-Process start's a start Event whose header names a parent. A start is placed among the
program's elements, since `Feature.Subscriptions.openStarts` finds it among its Event Sub-Process's children, not
through `Program.element?`. A job's site and a timeout listener's are no subscription's. -/
def Declares (program : Program) : ItemSite → ElementId → Prop
  | .boundary _, element => (program.boundary? element).isSome = true
  | .arm _, element | .wait, element => (((program.element? element).bind (·.event?)).bind (·.2.catch?)).isSome = true
  | .start, element => ∃ start ∈ program.elements, start.header.id = element ∧ (start.start?.bind (·.1.parent)).isSome = true
  | .job, _ | .staged, _ | .timeout _ _, _ | .delivery _, _ => False

/-- What an item at `site`, of `element`, needs of the element of the occurrence it hangs on, `host`: a boundary's
envelope declares the boundary, an Event-Based Gateway's arm hangs on a Gateway. Subscriptions is the one feature that opens
at either site (`Feature.Subscriptions.openHost`); no other site's opener reads its host's element. -/
def HangsOn (program : Program) (site : ItemSite) (host element : ElementId) : Prop :=
  match site with
  | .boundary _ => ∃ envelope, (program.element? host).bind (·.envelope?) = some envelope ∧
      ∃ boundary ∈ envelope.boundaries, boundary.id = element
  | .arm _ => ((program.element? host).bind (·.gateway?)).isSome = true
  | .wait | .start | .job | .staged | .timeout _ _ | .delivery _ => True

/-- A kind whose firing a subscription's input names (`Step.fireItem`): a Message's or a Signal's delivery, a Timer's
fire, a Conditional's firing. A job's fire names a job, which only a job's site holds (`SiteFits`). -/
def Subscribed (kind : OpenKind) : Prop :=
  kind.view.channel.isSome = true ∨ kind.view.signal.isSome = true ∨ kind.view.timer.isSome = true ∨
    kind.view.conditional.isSome = true

/-- Whether `fired` is what an item of `kind` waits for (hub class H8): a Timer's fire a Timer or a job, a Message's
delivery a Message, a Signal's firing, which a Signal delivery or throw carries, a Signal, a Conditional's firing a
Conditional. Every firing `Step.fireItem` hands on fits its item: a queued one by `FireSound`, a delivery's and a Timer
or job firing's by the lookup that finds its item (`Laws.Subscriptions.delivered_fits`, `Proofs.Step.timerFire_fits`);
so `Feature.Subscriptions.admitFiring` takes no arm whose detail is missing, nor `Feature.Work.triggerActivity` for a
Message. -/
def FiredFits (fired : Fired) (kind : OpenKind) : Prop :=
  match fired with
  | .timer _ => kind.view.timer.isSome = true ∨ kind.view.job.isSome = true
  | .message _ => kind.view.channel.isSome = true
  | .signal firing => kind.view.signal.isSome = true ∧ ∃ address reach, firing.trigger = .signal address reach
  | .condition _ => kind.view.conditional.isSome = true

/-- What a queued `Signal.fire` of the key `id` and the firing `fired` keeps of `s` (`QueueSound.fires`, hub class H8): a
fresh key's issue stays tabled, so an opener's fresh key is never `id` (`State.issue`), and an open item under `id`
waits for `fired` (`FiredFits`), so a wait it stands at is a subscription's (`FiredFits.subscribed`) and `SiteFits`
finds the catch Event `Feature.Subscriptions.trigger` reads for it off an Activity (`Step.fireItem`). A rekind keeps an
item's site and element, and keeps a job, a Timer or a Conditional one, so what fits it (`rekindItem_wellFormed`). -/
def FireSound (s : State) (id : ItemKey) (fired : Fired) : Prop :=
  (∀ unit index, id.ordinal = .fresh unit index → s.issued[Issue.fresh unit index]? = some (.item id.occurrence)) ∧
    ∀ item ∈ itemList s.openItems, item.id = id → FiredFits fired item.kind

/-- A queued firing stays sound through a change that keeps the issue table and whose open items under its key were
open before or wait for it. -/
theorem FireSound.keep {s t : State} {id : ItemKey} {fired : Fired} (sound : FireSound s id fired)
    (table : ∀ (issue : Issue) (slot : ClaimSlot), s.issued[issue]? = some slot → t.issued[issue]? = some slot)
    (items : ∀ item ∈ itemList t.openItems, item.id = id → item ∈ itemList s.openItems ∨ FiredFits fired item.kind) :
    FireSound t id fired :=
  ⟨fun unit index fresh => table _ _ (sound.1 unit index fresh), fun item member named =>
    (items item member named).elim (fun old => sound.2 item old named) fun fits => fits⟩

/-- An item no job that waits for a firing is of a subscription's kind. -/
theorem FiredFits.subscribed {fired : Fired} {kind : OpenKind} (fits : FiredFits fired kind)
    (unjobbed : kind.view.job = none) : Subscribed kind := by
  cases fired with
  | timer _ => exact .inr (.inr (.inl (fits.resolve_right (by simp [unjobbed]))))
  | message _ => exact .inl fits
  | signal _ => exact .inr (.inl fits.1)
  | condition _ => exact .inr (.inr (.inr fits))

/-- Where an item of `kind` at `site` stands at `element`, so that every arm of `Feature.Subscriptions.trigger` finds
what it reads (hub class H8): a job's site holds a job and no other site one, so a Timer's fire reaching
`Feature.Subscriptions.admitFiring` names a Timer, and never a Signal delivery job, which stands at its own site; a boundary's, an arm's and a start's declare their subscription
(`Declares`), and a wait, when a subscription's input fires it (`Subscribed`), stands at an Activity, whose firing goes
back to it (`Step.fireItem`), or at a catch Event. Of a host only its element is read (`HangsOn`), which a renaming keeps. -/
def SiteFits (program : Program) (site : ItemSite) (kind : OpenKind) (element : ElementId) : Prop :=
  match site with
  | .job => ∃ job, kind = .job job ∧ job.phase ≠ .delivery
  | .staged => ∃ job, kind = .job job ∧ job.phase = .staged
  | .wait => kind.view.job = none ∧ (Subscribed kind →
    ((program.element? element).bind (·.activity?)).isSome = true ∨ Declares program .wait element)
  | .boundary host => kind.view.job = none ∧ Declares program (.boundary host) element ∧
      HangsOn program (.boundary host) host.element element
  | .arm gateway => kind.view.job = none ∧ Declares program (.arm gateway) element ∧
      HangsOn program (.arm gateway) gateway.element element
  | .start => kind.view.job = none ∧ Declares program .start element
  | .timeout _ listener => (∃ timer, kind = .timer timer) ∧ (Laws.IL.timeoutsOf program element).any (·.id == listener) = true
  | .delivery _ => ∃ job, kind = .job job ∧ job.phase = .delivery

/-- The counter a Timer's reservation numbers on: its element's own, at a subscription's element, or, for a timeout
listener's, its User Task's job counter. -/
def TimerStands (program : Program) (site : ItemSite) (element : ElementId) : Prop :=
  site.role = .element ∧ Laws.IL.Reservable program element ∨ ∃ task listener, site = .timeout task listener

/-- The element a scope occurrence was entered for, off its key; `none` for the process root's. -/
def enteredFor (scope : ScopeOccurrenceId) : Option ElementId := scope.segments.head?.map (·.element)

/-- Where a job stands whose anchor numbers on the counter `role`, continues as `continuation` and lies in `scope`: the one
reading of a place, so an opener and an open item name theirs by what they know of the anchor. -/
def placeFor (role : ActivationRole) (continuation : Continuation) (scope : ScopeOccurrenceId) : JobPlace :=
  { role, intoBody := continuation.body?.isSome, entered := enteredFor scope }

/-- Where a job anchored on `occurrence` stands, as far as its phase may fix it (`JobPhase.Stands`). -/
def jobPlace (occurrence : Occurrence) : JobPlace := placeFor occurrence.role occurrence.continuation occurrence.scope

/-- Every item stands where its kind says, a job on an unbegun anchor, on the counter its site names, where its phase
says (`JobPhase.Stands`), which the job's run reads (`Feature.Subscriptions.fireJob`), a Timer where `TimerStands` says,
and every item where its site says (`SiteFits`). -/
def ItemsSited (program : Program) (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, Sited program item.kind item.element ∧ (∀ job, item.kind.view.job = some job →
    ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence → occurrence.begun = false ∧
      occurrence.role = item.site.role ∧ job.phase.Stands program occurrence.element (jobPlace occurrence)) ∧
    (item.kind.view.timer.isSome = true → TimerStands program item.site item.element) ∧ SiteFits program item.site item.kind item.element

/-- An input's first work (R-01): its unit has queued nothing, journalled nothing and run no other unit, as `Step.step`
hands a `timerFire` input's item to `Step.fireItem` from the reset state. A job's run, which only such an input makes
(`Laws.State.QueueSound.fires`), is the input's first start. -/
def InputStart (s : State) : Prop :=
  s.batchSignals = [] ∧ s.queuedSignals.isEmpty = true ∧ s.queuedTokens.isEmpty = true ∧ s.transitions.isEmpty = true ∧
    s.draft.started = [] ∧ s.issued = ∅

/-- A staged instance's reservation (R-01): unbegun, under the element role, continuing into a Multi-Instance body.
Keyed on the role and the continuation together: `State.openInstanceJob` is the one opener that sets that continuation on
an element-role reservation, while `State.openInstanceAfterJob` sets it on a job-role one, an instance's `asyncAfter`
anchor (R-04), which is no staged instance. -/
def StagedInstance (occurrence : Occurrence) : Prop :=
  occurrence.begun = false ∧ occurrence.role = .element ∧ ∃ body, occurrence.continuation = .multiInstance body

/-- The item on a staged reservation is its one instance job (R-01): every other opener opens on a begun occurrence
(`State.openItem`) or on a fresh reservation continuing by its flows (`State.openSubscription`), and a rekind keeps an
item's site; so a firing, a completion or a begin that names another item's anchor names no staged reservation. No item
hangs on one, since a host is begun (`Owned.attachments`). -/
def StagedItems (s : State) : Prop :=
  ∀ occurrence ∈ s.occurrences, StagedInstance occurrence → ∀ item ∈ itemList s.openItems,
    item.id.occurrence = occurrence.id →
      item.site = .staged ∧ ∀ other ∈ itemList s.openItems, other.id.occurrence = occurrence.id → other = item

/-- Held items stay single through a change that adds no item and no staged reservation. -/
theorem StagedItems.transport {s t : State} (held : StagedItems s)
    (kept : ∀ occurrence ∈ t.occurrences, StagedInstance occurrence → occurrence ∈ s.occurrences)
    (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems) : StagedItems t := by
  intro occurrence member holds item inside anchored
  obtain ⟨site, single⟩ := held occurrence (kept occurrence member holds) holds item (items item inside) anchored
  exact ⟨site, fun other present same => single other (items other present) same⟩

/-- Staged items stay single through a change of item kinds that keeps every item's identity and site. -/
theorem StagedItems.rekind {s t : State} (staged : StagedItems s) (same : t.occurrences = s.occurrences)
    {change : OpenItem → OpenItem} (kept : ∀ item, (change item).id = item.id ∧ (change item).site = item.site)
    (back : ∀ item ∈ itemList t.openItems, ∃ old ∈ itemList s.openItems, change old = item) : StagedItems t := by
  intro occurrence member holds item inside named
  obtain ⟨old, oldIn, rfl⟩ := back item inside
  obtain ⟨site, single⟩ := staged occurrence (same ▸ member) holds old oldIn (by rw [← (kept old).1]; exact named)
  refine ⟨(kept old).2.trans site, fun other otherIn at_ => ?_⟩
  obtain ⟨older, olderIn, rfl⟩ := back other otherIn
  rw [single older olderIn (by rw [← (kept older).1]; exact at_)]

theorem StagedItems.shrink {s t : State} (held : StagedItems s) (kept : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences)
    (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems) : StagedItems t :=
  held.transport (fun occurrence member _ => kept occurrence member) items

end Kernel.Laws.State
