module

public import Survive
public import Kernel.Proofs.Former.Calls
import all Survive
import all Kinds
import all Tells
import all Strangers
import all Fired
import all Fires
import all Disarms
import all Breaks
import all Cancels
import all Kernel.State
import all Kernel.State.Items
import all Kernel.IL.Types
import all Kernel.State.Wait
import all Kernel.Laws.State

/-! # Spike (K5b, second trial): what a pending unit needs, from the invariant

What `Known` (Kinds) asks where a unit waits, derived from the state's laws. What no law says is a hypothesis with a name of its own
(`Heard`, `Unconditional`, the `closed` premise of `passBare_of`): each is what its own opener or its own firing knows, and is true at every state the probe reached. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bFires K5bDisarms K5bBreaks K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Sole (EntersOnce)

variable {ctx : Ctx} {s : State} {host : OccurrenceId} {item : OpenItem}

/-! ## The state's own part -/

/-- **No called instance is entered twice**: the called-instance lane has it, with the placement `Mixed` carries. -/
theorem calledOnce_of {program : Program} (formed : WellFormed program s) (calls : Proofs.Former.CallsFormed program s) (placed : Proofs.Former.Placed program s)
    (apart : Proofs.Former.PublicIdsApart program) : CalledOnce s := fun x y one two name found found' named named' => by
  have same := Proofs.Former.identitiesApart_of formed calls (Proofs.Former.ownersPlaced_of formed calls placed apart) one (mem_scopeList.mpr ⟨x, found⟩) two (mem_scopeList.mpr ⟨y, found'⟩)
    (by rw [named]; rfl) (named.trans named'.symm)
  rw [← formed.distinct.scopesKeyed _ _ found, ← formed.distinct.scopesKeyed _ _ found', same]

/-! ## What hangs on a host -/

theorem occurrence_at (formed : WellFormed ctx.program s) {o : Occurrence} (inside : o ∈ s.occurrences) : s.occurrenceMap[o.id]? = some o := by
  obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
  rw [formed.distinct.occurrencesKeyed _ _ found]; exact found

/-- A reservation no begin has taken yet: nothing hangs on it, it owns nothing and runs no loop. -/
theorem unbegun_bare (formed : WellFormed ctx.program s) {o : Occurrence} (inside : o ∈ s.occurrences) (unbegun : o.begun = false) :
    (∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some o.id) ∧
      (∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some o.id) ∧ s.slots.multiInstanceMap[o.id]? = none := by
  have one : ∀ p ∈ s.occurrences, p.id = o.id → p.begun = false := fun p at_ same => by
    have := occurrence_at formed at_; rw [same, occurrence_at formed inside] at this; cases this; exact unbegun
  have unowned : ∀ entry ∈ s.scopes, entry.occurrence ≠ some o.id := fun entry at_ owns => by
    obtain ⟨p, there, same, begun⟩ := formed.owned.scopeOwners entry at_ _ owns
    rw [one p there same] at begun; cases begun
  refine ⟨fun key other found hangs => ?_, fun x entry found => unowned entry (mem_scopeList.mpr ⟨x, found⟩), ?_⟩
  · obtain ⟨p, there, same, begun, _⟩ := formed.owned.attachments other (mem_itemList.mpr ⟨key, found⟩) _ hangs
    rw [one p there same] at begun; cases begun
  · cases found : s.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some run =>
      obtain ⟨stands, owned⟩ := formed.covered.bodies _ _ found
      obtain ⟨entry, at_, named⟩ := List.mem_map.mp stands
      exact absurd (owned entry at_ named).2 (unowned entry at_)

/-- **An item that hangs on a host waits alone on a reservation of its own.** -/
theorem hung_alone (formed : WellFormed ctx.program s) (hung : Hung host s item) :
    (∃ o, s.occurrenceMap[item.id.occurrence]? = some o) ∧ (∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id) ∧
      (∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some item.id.occurrence) ∧
      (∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence) ∧ s.slots.multiInstanceMap[item.id.occurrence]? = none := by
  have listed : item ∈ itemList s.openItems := mem_itemList.mpr ⟨_, hung.1⟩
  have hangs : item.attachedTo.isSome = true := by rw [hung.2]; rfl
  obtain ⟨o, inside, named, _⟩ := formed.owned.itemOccurrences item listed
  have unbegun := formed.attachedReserved item listed hangs o inside named
  have bare := unbegun_bare formed inside unbegun
  rw [named] at bare
  refine ⟨⟨o, named ▸ occurrence_at formed inside⟩, fun key other found same => ?_, bare⟩
  have keyed := formed.distinct.items _ _ found
  have := formed.claimed.attached item listed hangs ⟨o, inside, named, unbegun⟩ other (mem_itemList.mpr ⟨key, found⟩) (by rw [keyed]; exact same)
  rw [← keyed, this]

/-- What an item's opener knew of its Signal: the address its element names. No law of the state says it. -/
def Heard (ctx : Ctx) (s : State) : Prop := ∀ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item → Addressed UsedAt ctx.program item

/-- A timeout's or a delivery's item waits at an element that has no Conditional subscription. -/
def Unconditional (ctx : Ctx) (s : State) : Prop :=
  ∀ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item → ((∃ task listener, item.site = .timeout task listener) ∨ ∃ o, item.site = .delivery o) → Kernel.Feature.Subscriptions.conditionOf? ctx item.element = none

/-- A host that has boundaries: an Activity or a Sub-Process. -/
def Enveloped (ctx : Ctx) (host : OccurrenceId) : Prop := ((ctx.program.element? host.element).bind (·.envelope?)).isSome = true

/-- **An open item of a begun occurrence is its wait**, and hangs on nothing. -/
theorem waits_of (formed : WellFormed ctx.program s) (unique : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {o : Occurrence} (record : s.occurrenceMap[host]? = some o)
    (begun : o.begun = true) {key : ItemKey} {other : OpenItem} (found : s.openItems[key]? = some other) (at_ : other.id.occurrence = host) : other.site = .wait ∧ other.attachedTo = none ∧ o.element = other.element := by
  have listed : other ∈ itemList s.openItems := mem_itemList.mpr ⟨_, found⟩
  obtain ⟨p, there, named, element, _⟩ := formed.owned.itemOccurrences other listed
  have same : p = o := by have := occurrence_at formed there; rw [named, at_, record] at this; exact (Option.some.inj this).symm
  subst same
  have free : other.attachedTo = none := by
    cases hangs : other.attachedTo with
    | none => rfl
    | some h => have := formed.attachedReserved other listed (by rw [hangs]; rfl) p there named; rw [begun] at this; cases this
  obtain ⟨_, jobs, _, fits⟩ := formed.sited other listed
  have waits : other.site = .wait := by
    unfold OpenItem.attachedTo at free
    cases site : other.site with
    | wait => rfl
    | start =>
      rw [site] at fits
      obtain ⟨_, declares⟩ := fits
      have started : ((ctx.program.element? other.element).bind (·.start?)).isSome = true := by
        obtain ⟨start, member, same, parent⟩ := declares
        rw [← same, unique start member]
        cases begins : start.start? with
        | none => rw [begins] at parent; cases parent
        | some _ => simp [begins]
      have := (formed.typed other listed started).1 p there named
      rw [begun] at this; cases this
    | job =>
      rw [site] at fits
      obtain ⟨job, kind, _⟩ := fits
      have := (jobs job (by rw [kind]; unfold OpenKind.view; dsimp only; split <;> rfl) p there named).1; rw [begun] at this; cases this
    | staged =>
      rw [site] at fits
      obtain ⟨job, kind, _⟩ := fits
      have := (jobs job (by rw [kind]; unfold OpenKind.view; dsimp only; split <;> rfl) p there named).1; rw [begun] at this; cases this
    | boundary h => rw [site] at free; cases free
    | arm h => rw [site] at free; cases free
    | timeout a b => rw [site] at free; cases free
    | delivery a => rw [site] at free; cases free
  exact ⟨waits, free, element⟩

/-- **A begun host that stands is seized.** -/
theorem seized_of (formed : WellFormed ctx.program s) (heard : Heard ctx s) (calm : Unconditional ctx s) (unique : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) (enveloped : Enveloped ctx host) {o : Occurrence} (record : s.occurrenceMap[host]? = some o)
    (begun : o.begun = true) : Seized ctx s host := by
  have inside : o ∈ s.occurrences := mem_occurrenceList.mpr ⟨_, record⟩
  have keyed : o.id = host := formed.distinct.occurrencesKeyed _ _ record
  refine ⟨⟨o, record⟩, ?_, fun other hung => ?_, fun other found at_ => ?_⟩
  · have := formed.owned.occurrenceScopes o inside
    rw [← formed.owned.occurrenceKeys o inside, keyed] at this
    obtain ⟨entry, there, named⟩ := List.mem_map.mp this
    obtain ⟨k, found⟩ := mem_scopeList.mp there
    rw [formed.distinct.scopesKeyed _ _ found] at named
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [← named, found]; rfl)
  · obtain ⟨there, alone, bare, unowning, _⟩ := hung_alone formed hung
    have listed : other ∈ itemList s.openItems := mem_itemList.mpr ⟨_, hung.1⟩
    obtain ⟨_, _, _, fits⟩ := formed.sited other listed
    have hangs := hung.2
    unfold OpenItem.attachedTo at hangs
    cases site : other.site with
    | boundary h =>
      rw [site] at hangs; cases hangs
      exact .inl ⟨⟨there, heard _ _ hung.1, alone, fun key x found on => absurd on (bare key x found), unowning⟩, .boundary site⟩
    | arm h =>
      rw [site] at hangs fits; cases hangs
      obtain ⟨_, _, gates⟩ := fits
      unfold Enveloped at enveloped
      simp only [Kernel.Laws.State.HangsOn] at gates
      cases found : ctx.program.element? host.element with
      | none => rw [found] at gates; cases gates
      | some element => rw [found] at gates enveloped; cases element <;> simp [Element.envelope?, Element.gateway?] at gates enveloped
    | timeout task listener =>
      rw [site] at fits
      obtain ⟨⟨timer, kind⟩, _⟩ := fits
      exact .inr ⟨.inr (by rw [kind]; unfold OpenKind.view; dsimp only; split <;> rfl), fun id used => by cases used <;> simp_all, calm _ _ hung.1 (.inl ⟨_, _, site⟩), there, alone, bare, unowning⟩
    | delivery at_ =>
      rw [site] at fits
      obtain ⟨job, kind, _⟩ := fits
      exact .inr ⟨.inl (by rw [kind]; unfold OpenKind.view; dsimp only; split <;> rfl), fun id used => by cases used <;> simp_all, calm _ _ hung.1 (.inr ⟨_, site⟩), there, alone, bare, unowning⟩
    | wait => rw [site] at hangs; cases hangs
    | start => rw [site] at hangs; cases hangs
    | job => rw [site] at hangs; cases hangs
    | staged => rw [site] at hangs; cases hangs
  · obtain ⟨waits, free, element⟩ := waits_of formed unique record begun found at_
    refine ⟨heard _ _ found, ?_, free⟩
    have : host.element = other.element := by rw [← keyed, formed.owned.occurrenceElements o inside, element]
    rw [this]; exact .wait waits

/-! ## What a host owns -/

/-- **What a host with boundaries owns is of a Scope or an Activity.** A called root's own element is the Call's: `EntersOnce.element` leaves that case out. -/
theorem interior_of (formed : WellFormed ctx.program s) (once : EntersOnce ctx.program s) (enveloped : Enveloped ctx host)
    (called : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence = some host → entry.calledInstance.isSome = true → entry.element = some host.element) :
    ∀ y ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry := fun y inside entry found id named => by
  have owned := (formed.owners.members _ _).mp inside
  unfold ownerIn at owned
  rw [found] at owned
  have element : entry.element = some host.element := by
    cases calls : entry.calledInstance with
    | none => exact once.element entry (mem_scopeList.mpr ⟨y, found⟩) host owned calls
    | some name => exact called y entry found owned (by rw [calls]; rfl)
  rw [element] at named; cases named
  unfold Enveloped at enveloped
  cases there : ctx.program.element? host.element with
  | none => rw [there] at enveloped; cases enveloped
  | some element => rw [there] at enveloped; refine ⟨element, rfl, ?_⟩; cases element <;> simp [Element.envelope?, Element.scope?, Element.activity?] at enveloped ⊢

/-- **A host owns at most one scope occurrence**, where it owns no frame. That it owns one is false of a host that is held or has no body. -/
theorem owned_le_one (formed : WellFormed ctx.program s) (once : EntersOnce ctx.program s)
    (unframed : ∀ entry ∈ s.scopes, entry.occurrence = some host → entry.calledInstance = none → entry.frame = false)
    (single : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, a.occurrence = some host → b.occurrence = some host → a.calledInstance.isSome = true → b.calledInstance.isSome = true → a.id = b.id) :
    ∀ x ∈ s.owners.getD host ∅, ∀ y ∈ s.owners.getD host ∅, x = y := fun x inside y inside' => by
  have at_ : ∀ {z}, z ∈ s.owners.getD host ∅ → ∃ entry ∈ s.scopes, entry.id = z ∧ entry.occurrence = some host := fun {z} inside => by
    have owned := (formed.owners.members _ _).mp inside
    unfold ownerIn at owned
    obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
    exact ⟨entry, mem_scopeList.mpr ⟨z, found⟩, formed.distinct.scopesKeyed _ _ found, owns⟩
  obtain ⟨a, inA, rfl, ownsA⟩ := at_ inside
  obtain ⟨b, inB, rfl, ownsB⟩ := at_ inside'
  cases callsA : a.calledInstance with
  | none => exact (once.lone a inA b inB host ownsA ownsB callsA (unframed a inA ownsA callsA)).symm
  | some _ =>
    cases callsB : b.calledInstance with
    | none => exact once.lone b inB a inA host ownsB ownsA callsB (unframed b inB ownsB callsB)
    | some _ => exact single a inA b inB ownsA ownsB (by rw [callsA]; rfl) (by rw [callsB]; rfl)

/-! ## A fired boundary's occurrence -/

/-- **A reservation whose item its firing closed completes bare.** `closed` is what no law says of a queued completion. -/
theorem passBare_of (formed : WellFormed ctx.program s) {o : Occurrence} (record : s.occurrenceMap[o.id]? = some o) (unbegun : o.begun = false)
    (closed : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id) :
    (∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id) ∧ s.owners.getD o.id ∅ = ∅ ∧ s.slots.multiInstanceMap[o.id]? = none ∧ o.scope ∈ s.scopeMap := by
  have inside : o ∈ s.occurrences := mem_occurrenceList.mpr ⟨_, record⟩
  obtain ⟨bare, unowning, unlooped⟩ := unbegun_bare formed inside unbegun
  refine ⟨fun item listed => ⟨closed item listed, ?_⟩, ?_, unlooped, ?_⟩
  · obtain ⟨key, found⟩ := mem_itemList.mp listed; exact bare key item found
  · refine Std.ExtTreeMap.ext_getElem? fun y => ?_
    cases found : (s.owners.getD o.id ∅)[y]? with
    | none => simp
    | some a =>
      have owned := (formed.owners.members _ _).mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
      unfold ownerIn at owned
      obtain ⟨entry, there, owns⟩ := Option.bind_eq_some_iff.mp owned
      exact absurd owns (unowning y entry there)
  · obtain ⟨entry, there, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes o inside)
    obtain ⟨k, found⟩ := mem_scopeList.mp there
    rw [formed.distinct.scopesKeyed _ _ found] at named
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [← named, found]; rfl)

end K5bGeneral
