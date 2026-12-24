module

public import Opens
public import Priced
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.IL.Reads
import all Kernel.Laws.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): telling the subscriptions a begin opens, and the account that covers them.

Each opening of a run is one subscription of the element the unit enters (`Laws.Flow.Held`), declared at the element the item names.
What it reads and opens then follows from the law's own clauses for an entry (`Laws.Flow.Lifetime`), whichever kind of host it hangs on. -/

@[expose] public section

namespace K5bHung

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked Visit Anchors ProgramCatching)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-- A wait for a Signal is for the Signal its subscription names, at the address the program's text gives. -/
theorem waitKind_signal {arming : Arming} {subscription : Subscription} {kind : OpenKind} (opens : waitKind ctx arming subscription = .ok (some kind))
    {detail : SignalWaitDetail} (waits : kind.view.signal = some detail) :
    ∃ signal, (triggerView subscription.trigger).signal = some signal ∧
      (ctx.program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address) := by
  unfold waitKind at opens
  cases trigger : subscription.trigger with
  | signal payload =>
    refine ⟨payload, by rw [Laws.IL.triggerView_signal], fun named => ?_⟩
    rw [trigger] at opens
    simp only [signalAddress, named, bind, Except.bind, pure, Except.pure] at opens
    cases ref : payload.signalRef with
    | none => simp only [ref] at opens; cases opens
    | some text => simp only [ref] at opens; cases opens; cases waits; rfl
  | timer payload =>
    simp only [trigger, Functor.map, Except.map, Function.comp_def] at opens
    cases made : timerDetail ctx arming payload with
    | error e => simp only [made] at opens; cases opens
    | ok timer => simp only [made] at opens; cases opens; rw [Laws.State.timer_unsignalled] at waits; cases waits
  | message payload =>
    simp only [trigger, bind, Except.bind, pure, Except.pure] at opens
    cases made : resolveName ctx arming.names payload.name with
    | error e => simp only [made] at opens; cases opens
    | ok name =>
      simp only [made] at opens
      by_cases many : payload.correlation.length > 1
      · simp only [many, ite_true, throw, throwThe, MonadExceptOf.throw] at opens; cases opens
      · simp only [many, ite_false] at opens; cases opens; rw [Laws.State.message_unsignalled] at waits; cases waits
  | condition => simp only [trigger] at opens; cases opens; rw [Laws.State.conditional_unsignalled] at waits; cases waits
  | error | escalation | compensation | cancel | unlisted => simp only [trigger] at opens; cases opens

/-- The opening `one` is the subscription `subscription` of the entered element `owner`, which `visit` resumes. -/
structure Subscribes (ctx : Ctx) (owner : Element) (one : Opened) (subscription : Subscription) (visit : Visit) : Prop where
  held : Laws.Flow.Held ctx.program true owner subscription
  declared : Kernel.subscription? ctx one.element = some subscription
  catching : ∀ picks : Subscription → Prop, picks subscription → ProgramCatching ctx.program picks visit
  hangs : ∀ item : OpenItem, item.element = one.element → item.site = one.site → HangsOn ctx.program item owner.header.id
  anchors : ∀ item : OpenItem, item.element = one.element → item.site = one.site → ∀ id, HangsOn ctx.program item id → Anchors ctx.program visit id
  picks : ∀ s kind released, one.pick s = .ok (some (kind, released)) → ∃ arming, waitKind ctx arming subscription = .ok (some kind)

/-- What opening subscriptions of `owner` at `place` does: it reads what each evaluates as it opens and what its condition reads, at
every scope, and opens what hangs on `owner`. -/
def openingEffect (ctx : Ctx) (owner : Element) (place : Place) : Effect where
  opens thing := thing = .subscriptions owner.header.id
  uses _ := False
  ends _ := False
  reads cell := ∃ subscription, Laws.Flow.Held ctx.program true owner subscription ∧ (Laws.IL.Holds (armingReads subscription.trigger) cell.2 ∨
    ∃ trigger, subscription.trigger.condition? = some trigger ∧ Laws.IL.Holds (expressionReads trigger.condition) cell.2)
  writes _ := False
  removes _ := False
  places := (· = place)

/-- A kind waits for no Signal but its own, whatever a job definition's suspension marks as it is created. -/
theorem created_signal {kind : OpenKind} {suspended : JobDefinitionRef → Bool} {element : ElementId} {detail : SignalWaitDetail}
    (waits : (kind.created suspended element).view.signal = some detail) : kind.view.signal = some detail := by
  cases own : kind.view.signal with
  | none => rw [Laws.State.created_unsignalled suspended element own] at waits; cases waits
  | some other =>
    cases kind with
    | signal => rw [← own]; exact waits
    | timer => rw [Laws.State.timer_unsignalled] at own; cases own
    | job => unfold OpenKind.view at own; dsimp only at own; split at own <;> cases own
    | _ => cases own

/-- `effect` does at least what opening subscriptions of `owner` at `place` does. -/
structure Covers (ctx : Ctx) (owner : Element) (place : Place) (effect : Effect) : Prop where
  opens : ∀ thing, (openingEffect ctx owner place).opens thing → effect.opens thing
  reads : ∀ cell, (openingEffect ctx owner place).reads cell → effect.reads cell
  places : effect.places place

theorem Covers.self {owner : Element} {place : Place} : Covers ctx owner place (openingEffect ctx owner place) := ⟨fun _ => id, fun _ => id, rfl⟩

/-- **The scans an opened item enters are told**, by any effect that covers opening subscriptions of its element. -/
theorem Subscribes.wrote {owner : Element} {place : Place} {unit : UnitKey} {effect : Effect} (covers : Covers ctx owner place effect) {one : Opened} {subscription : Subscription}
    {visit : Visit} (of : Subscribes ctx owner one subscription visit) {arming : Arming} {kind : OpenKind} (waited : waitKind ctx arming subscription = .ok (some kind))
    {item : OpenItem} {p : OpenItem → Bool} (anchored : Of unit item.id.occurrence.ordinal) (element : item.element = one.element) (site : item.site = one.site)
    {suspended : JobDefinitionRef → Bool} {created : ElementId} (made : item.kind = kind.created suspended created) (hit : p item = true) :
    Wrote (conditionReads ctx) ctx.program unit s effect (.itemsWhere p) := by
  refine .opened (.inl anchored) (fun detail waits => ?_) ⟨_, of.hangs item element site, covers.opens _ rfl⟩ (fun name named at_ => ?_) hit
  · rw [made] at waits
    obtain ⟨signal, declared, address⟩ := waitKind_signal waited (created_signal waits)
    exact ⟨visit, signal, of.catching _ declared, address, of.anchors item element site⟩
  · obtain ⟨trigger, condition, holds⟩ := named
    unfold conditionOf? at condition
    rw [element, of.declared, Option.bind_some] at condition
    exact covers.reads _ ⟨subscription, of.held, .inr ⟨trigger, condition, holds⟩⟩

/-- **A run of openings is told**, where the hook's own reads, the places it opens in and each host's index are, by any effect of the unit
that covers the openings'. -/
theorem run_told {R : Cell → Prop} {run : List Opened} {owner : Element} {place : Place} {unit : UnitKey} {effect : Effect} (covers : Covers ctx owner place effect)
    (each : ∀ one ∈ run, ∀ kind released, one.pick s = .ok (some (kind, released)) → ∃ subscription visit, Subscribes ctx owner one subscription visit)
    (placed : ∀ one ∈ run, ∀ c, Placed s one.scope c → Read (conditionReads ctx) ctx.program unit s effect c)
    (reads : ∀ c, R c → Read (conditionReads ctx) ctx.program unit s effect c)
    (hosts : ∀ one ∈ run, ∀ host, one.site.host? = some host → Read (conditionReads ctx) ctx.program unit s effect (.attached host) ∧
      Wrote (conditionReads ctx) ctx.program unit s effect (.attached host)) :
    Told (conditionReads ctx) ctx.program unit s effect ⟨RunReads unit R run s, RunWrites unit run s⟩ where
  reads c read := by
    cases read with
    | picks read => exact reads c read
    | opens inside read =>
      cases read with
      | own owned => exact .own owned
      | placed at_ => exact placed _ inside c at_
      | hosted hangs => exact (hosts _ inside _ hangs).1
  writes c written := by
    obtain ⟨one, inside, kind, released, picked, writes⟩ := written
    obtain ⟨subscription, visit, of⟩ := each one inside kind released picked
    cases writes with
    | own owned => exact .own owned
    | hosted hangs => exact (hosts _ inside _ hangs).2
    | @scanned p item anchored element _ site opens hit =>
      obtain ⟨suspended, made⟩ := opens
      obtain ⟨arming, waited⟩ := of.picks s kind released picked
      exact of.wrote covers waited anchored element site made hit

/-- **The account of any unit that enters the element covers it.** -/
theorem opening_sound (wired : Wired ctx) {owner : Element} {place : Place} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit}
    {chain : List ElementId} (walked : Walked ctx.program unit (.enters owner) chain) :
    Sound ctx.program bounded (unit.account ctx.program) (openingEffect ctx owner place) where
  reads cell read := by
    obtain ⟨subscription, held, evaluated | ⟨trigger, condition, holds⟩⟩ := read
    · exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.evaluates held), rfl⟩⟩, evaluated⟩
    · refine ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.opens held condition), rfl⟩⟩, ?_⟩
      rw [wired.edge]
      exact holds
  writes _ written := written.elim
  opens thing opened := by cases opened; exact ⟨owner, rfl, _, walked⟩
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removes := removes.elim

end K5bHung

#print axioms K5bHung.run_told
#print axioms K5bHung.opening_sound
