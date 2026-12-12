module

public import Kernel.State.Tree
public import Kernel.Laws.IL.Sites

/-! # Laws of the kernel state: where an open item stands

The clause of the state invariant (`Kernel.Laws.State.WellFormed.sited`) that places every open item: where its kind
may stand (`Sited`), and where its site may (`SiteFits`), so that the readers of an item's kind and site find what
they read in the program. Split from `Kernel.Laws.State.Invariant` along that contract (guard 10). Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- What an item waits for is a trigger, not work: no effect result or incident command closes it. An asynchronous
continuation's job waits for its job input, as a Timer for its fire, so it awaits a trigger on an unbegun anchor. -/
def AwaitsTrigger (kind : OpenKind) : Prop := kind.view.effect = none ∧ kind.view.incident = none

/-- Where a repeating Timer may wait: a boundary, or a start Event (`Feature.Subscriptions.Arming.repeats`). -/
def Repeatable (program : Program) (element : ElementId) : Prop :=
  Laws.IL.BoundaryOf program element ∨ ∃ start ∈ program.elements, start.header.id = element ∧ start.start?.isSome = true

/-- Where an item of `kind` stands at `element` (opener reshape P, owner 2026-12-11; hub class H4): a User Task at an
Activity, a Message at an Activity or a subscription's element, a Signal or Timer at a subscription's element, a
repeating one `Repeatable`, an effect or incident at an Activity or an Event, a job where one may anchor, a `before`
job where its flow ends, a `finish` job where none leaves; an `after` job's flow `fireJob` checks. -/
def Sited (program : Program) (kind : OpenKind) (element : ElementId) : Prop :=
  let activity := ((program.element? element).bind (·.activity?)).isSome = true
  (kind.view.userTask.isSome = true → activity) ∧ (kind.view.channel.isSome = true → activity ∨ Laws.IL.Reservable program element) ∧
    (kind.view.signal.isSome = true ∨ kind.view.timer.isSome = true → Laws.IL.Reservable program element) ∧
    (kind.view.effect.isSome = true ∨ kind.view.incident.isSome = true → activity ∨ ((program.element? element).bind (·.event?)).isSome = true) ∧
    (∀ timer, kind.view.timer = some timer → timer.recurrence.isSome = true → Repeatable program element) ∧
    ∀ job, kind.view.job = some job → Laws.IL.JobAnchorable program element ∧
      (∀ incoming, job.phase = .before incoming → program.target? incoming = some element) ∧
      (job.phase = .finish → (program.outgoing? element).any (·.isEmpty) = true)

/-- The element a subscription's site names declares that site's subscription, read as `Feature.Subscriptions.trigger`
reads it: a boundary's is a boundary (`Program.boundary?`), an Event-Based Gateway arm's or a catch Event's own wait's
a catch Event, an Event Sub-Process start's a start Event whose header names a parent. A start is placed among the
program's elements, since `Feature.Subscriptions.armScope` finds it among its Event Sub-Process's children, not
through `Program.element?`. A job's site is no subscription's. -/
def Declares (program : Program) : ItemSite → ElementId → Prop
  | .boundary _, element => (program.boundary? element).isSome = true
  | .arm _, element | .wait, element => (((program.element? element).bind (·.event?)).bind (·.2.catch?)).isSome = true
  | .start, element => ∃ start ∈ program.elements, start.header.id = element ∧ (start.start?.bind (·.1.parent)).isSome = true
  | .job, _ => False

/-- A kind whose firing a subscription's input names (`Step.fireItem`): a Message's or a Signal's delivery, a Timer's
fire, a Conditional's firing. A job's fire names a job, which only a job's site holds (`SiteFits`). -/
def Subscribed (kind : OpenKind) : Prop :=
  kind.view.channel.isSome = true ∨ kind.view.signal.isSome = true ∨ kind.view.timer.isSome = true ∨
    kind.view.conditional.isSome = true

/-- What a queued `Signal.fire` of the key `id` keeps of `s` (`QueueSound.fires`, hub class H8): a fresh key's issue
stays tabled, so an opener's fresh key is never `id` (`State.issue`), and an open item under `id` at a wait is of a
subscription's kind (`Subscribed`), so `SiteFits` finds the catch Event `Feature.Subscriptions.trigger` reads for it
off an Activity (`Step.fireItem`). A rekind keeps an item's site and element, and no rekind changes whether a kind is a
subscription's. -/
def FireSound (s : State) (id : ItemKey) : Prop :=
  (∀ unit index, id.ordinal = .fresh unit index → s.issued[Issue.fresh unit index]? = some (.item id.occurrence)) ∧
    ∀ item ∈ itemList s.openItems, item.id = id → item.site = .wait → Subscribed item.kind

/-- A queued firing stays sound through a change that keeps the issue table and whose open items under its key at a
wait were open before or are of a subscription's kind. -/
theorem FireSound.keep {s t : State} {id : ItemKey} (sound : FireSound s id)
    (table : ∀ (issue : Issue) (slot : ClaimSlot), s.issued[issue]? = some slot → t.issued[issue]? = some slot)
    (items : ∀ item ∈ itemList t.openItems, item.id = id → item.site = .wait →
      item ∈ itemList s.openItems ∨ Subscribed item.kind) : FireSound t id :=
  ⟨fun unit index fresh => table _ _ (sound.1 unit index fresh), fun item member named waits =>
    (items item member named waits).elim (fun old => sound.2 item old named waits) fun subscribed => subscribed⟩

/-- Where an item of `kind` at `site` stands at `element`, so that every arm of `Feature.Subscriptions.trigger` finds
what it reads (hub class H8): a job's site holds a job, a boundary's, an arm's and a start's declare their subscription
(`Declares`), and a wait holds no job and, when a subscription's input fires it (`Subscribed`), stands at an Activity,
whose firing goes back to it (`Step.fireItem`), or at a catch Event. No host is read, so renaming one keeps it. -/
def SiteFits (program : Program) (site : ItemSite) (kind : OpenKind) (element : ElementId) : Prop :=
  match site with
  | .job => ∃ job, kind = .job job
  | .wait => kind.view.job = none ∧ (Subscribed kind →
    ((program.element? element).bind (·.activity?)).isSome = true ∨ Declares program .wait element)
  | .boundary host => Declares program (.boundary host) element
  | .arm gateway => Declares program (.arm gateway) element
  | .start => Declares program .start element

/-- Every item stands where its kind says, a job on an unbegun anchor on its job counter per phase (R-01 adds one), a
Timer on a site numbering on the element counter, and every item where its site says (`SiteFits`). -/
def ItemsSited (program : Program) (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, Sited program item.kind item.element ∧ (∀ job, item.kind.view.job = some job →
    ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence → occurrence.begun = false ∧
      (∀ incoming, job.phase = .before incoming → occurrence.role = .job) ∧
      (∀ flow, job.phase = .after flow → occurrence.role = .job) ∧ (job.phase = .finish → occurrence.role = .job)) ∧
    (item.kind.view.timer.isSome = true → item.site.role = .element) ∧ SiteFits program item.site item.kind item.element

end Kernel.Laws.State
