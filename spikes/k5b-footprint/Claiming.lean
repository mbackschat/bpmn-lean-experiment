module

public import Besieging
public import Family
public import Swaps
public import Moves
public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
public import Framing
public import Joining
import all Homing
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer
import all Moves
import all Tying
import all Swaps
import all Always
import all Swaps
import all Homing
import all Arriving
import all Shifting
import all Queued
import all Mingling
import all Mixing
import all Exchange
import all Ties
import all Due
import all Paths
import all Closes
import all Squares
import all Acting
import all Freely
import all Stilled
import all Removing
import all Withdrawing
import all Besieging
import all Family
import all Leaving
import all Interrupting
import all Placing
import all Framing
import all Joining

/-!
# Spike (K5b, sixteenth pilot): the claims proved so far, each by what it reads

Each names its holding and is shown to read nothing else. No step is mentioned.
-/

@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (conditionReads)
open K5bClosers K5bGeneral K5bAlways

local instance waitsClaiming : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {σ x y z : ScopeOccurrenceId} {program : Program} {Loose : ElementId → Prop}

/-- One occurrence and a key. -/
def one (id : OccurrenceId) (rooms : ScopeOccurrenceId → Prop) (key : UnitKey → Prop) : Hold := ⟨(· = id), rooms, fun _ => False, key⟩

section
variable {H : Hold} (same : ∀ f, H.Guards f → (f.In s ↔ f.In t))
include same

theorem was {f : Fact} (guarded : H.Guards f) (now : f.In t) : f.In s := (same f guarded).mpr now
theorem still {f : Fact} (guarded : H.Guards f) (here : f.In s) : f.In t := (same f guarded).mp here

variable {id : OccurrenceId} (has : H.occ id)
include has

theorem named {f : Fact} (names_ : f.Names id) : H.Guards f := .inl ⟨id, has, names_⟩

theorem record_same {o : Occurrence} (here : s.occurrenceMap[id]? = some o) : t.occurrenceMap[id]? = some o := still same (f := .record id o) (named same has rfl) here

theorem unheld_same (none_ : s.slots.heldMap[id]? = none) : t.slots.heldMap[id]? = none := by
  cases found : t.slots.heldMap[id]? with
  | none => rfl
  | some r => exact nomatch none_.symm.trans (was same (f := .held id r) (named same has rfl) found)

theorem unparked_same (none_ : s.slots.parkedMap[id]? = none) : t.slots.parkedMap[id]? = none := by
  cases found : t.slots.parkedMap[id]? with
  | none => rfl
  | some r => exact nomatch none_.symm.trans (was same (f := .parked id r) (named same has rfl) found)

theorem unlooped_same (none_ : s.slots.multiInstanceMap[id]? = none) : t.slots.multiInstanceMap[id]? = none :=
  Classical.byContradiction fun some_ => was same (f := .loop id) (named same has rfl) some_ none_

end

/-! ## A Sub-Process that will complete -/

/-- **All of `Room` but `tidy`** is read under its owner, itself and its key. `tidy` reads a whole level, where others work: it is no reading of the claim's own. -/
theorem room_local {entry : ScopeOccurrence} {o : Occurrence} : ∀ s t, (∀ f, (one o.id (· = y) (· = v)).Guards f → (f.In s ↔ f.In t)) → Room ctx Loose y entry v o s → Tidy t y → Room ctx Loose y entry v o t := fun s t same room tidy => {
  unit := room.unit, uncalled := room.uncalled, owner := room.owner, element := room.element, begun := room.begun, role := room.role, continues := room.continues, strict := room.strict, tidy := tidy
  unrun := Classical.byContradiction fun some_ => was same (f := .ran v) (.inr (.inr (.inr ⟨v, rfl, rfl⟩))) some_ room.unrun
  record := record_same same rfl room.record
  unhosted := fun key item found => ⟨fun at_ => (room.unhosted key item (was same (f := .item key item) (named same rfl (.inl at_)) found)).1 at_, fun hangs => (room.unhosted key item (was same (f := .item key item) (named same rfl (.inr hangs)) found)).2 hangs⟩
  unheld := unheld_same same rfl room.unheld
  unlooped := unlooped_same same rfl room.unlooped
  unmarked := Classical.byContradiction fun some_ => was same (f := .mark y) (.inr (.inl ⟨y, rfl, rfl⟩)) some_ room.unmarked
  unparked := unparked_same same rfl room.unparked
  unnamed := fun key signal found names_ => room.unnamed key signal (was same (f := .signal key signal) (named same rfl names_) found) names_
  alone := fun z r found owns => room.alone z r (was same (f := .room z r) (named same rfl owns) found) owns }

/-! ## An occurrence that goes on by itself -/

theorem lone_local {o : Occurrence} {rooms : ScopeOccurrenceId → Prop} {key : UnitKey → Prop} : ∀ s t, (∀ f, (one o.id rooms key).Guards f → (f.In s ↔ f.In t)) → Lone o s → Lone o t := fun s t same lone => {
  record := record_same same rfl lone.record, begun := lone.begun, role := lone.role, continues := lone.continues
  unhosted := fun key item found => ⟨fun at_ => (lone.unhosted key item (was same (f := .item key item) (named same rfl (.inl at_)) found)).1 at_, fun hangs => (lone.unhosted key item (was same (f := .item key item) (named same rfl (.inr hangs)) found)).2 hangs⟩
  unheld := unheld_same same rfl lone.unheld
  unlooped := unlooped_same same rfl lone.unlooped
  unowned := fun z r found owns => lone.unowned z r (was same (f := .room z r) (named same rfl owns) found) owns }

theorem unnamed_local {id : OccurrenceId} {rooms : ScopeOccurrenceId → Prop} {key : UnitKey → Prop} {but : UnitKey → Prop} : ∀ s t, (∀ f, (one id rooms key).Guards f → (f.In s ↔ f.In t)) →
    (∀ (k : UnitKey) signal, s.queuedSignals[k]? = some signal → names signal = some id → but k) → ∀ (k : UnitKey) signal, t.queuedSignals[k]? = some signal → names signal = some id → but k :=
  fun s t same old k signal found names_ => old k signal (was same (f := .signal k signal) (named same rfl names_) found) names_

/-- A completion that waits. `OccurrenceIssued` follows of any state at rest from the record. -/
theorem departing_local {goes : ElementId → List FlowId → Prop} {o : Occurrence} {flows : List FlowId} : ∀ s t, WellFormed program t → (∀ f, (one o.id (fun _ => False) (· = v)).Guards f → (f.In s ↔ f.In t)) →
    Departing ctx goes s (.signal v (K5bPasses.passes o flows)) → Departing ctx goes t (.signal v (K5bPasses.passes o flows)) := fun s t formed same ⟨unoffered, o', flows', is_, inside, _, lone, unparked, only⟩ => by
  have same_ : o.id = o'.id := Option.some.inj (congrArg K5bAlways.names is_)
  rw [same_] at same
  have lone := lone_local (rooms := fun _ => False) (key := (· = v)) s t same lone
  exact ⟨unoffered, o', flows', is_, inside, formed.issued.occurrences o' (mem_occurrenceList.mpr ⟨_, lone.record⟩), lone, unparked_same same rfl unparked, unnamed_local s t same only⟩

/-- An arrival at a join. -/
theorem arrived_local {at_ : ElementId → Prop} {id : OccurrenceId} {flow : FlowId} : ∀ s t, (∀ f, (one id (fun _ => False) (fun _ => False)).Guards f → (f.In s ↔ f.In t)) → Arrived_ at_ s (.arrival id flow) → Arrived_ at_ t (.arrival id flow) := fun s t same ⟨o, is_, inside, lone, unnamed⟩ => by
  subst is_
  exact ⟨o, rfl, inside, lone_local s t same lone, fun k signal found names_ => unnamed_local (but := fun _ => False) s t same (fun k signal found names_ => unnamed k signal found names_) k signal found names_⟩

/-- A start that waits relies on its scope occurrence, and holds nothing. -/
theorem beginning_local {opens : ElementId → Prop} {e : ElementId} {scope : ScopeOccurrenceId} : ∀ s t, (∀ f, (⟨fun _ => False, (· = scope), fun _ => False, (· = v)⟩ : Hold).Guards f → (f.In s ↔ f.In t)) →
    Beginning opens s (.signal v (.begin (K5bBegun.asks e scope))) → Beginning opens t (.signal v (.begin (K5bBegun.asks e scope))) := fun s t same ⟨e', scope', is_, inside, proper, r, stands, uncalled⟩ => by
  have : scope' = scope := by have := congrArg (fun | Signal.begin r => r.scope | _ => scope') is_; exact this.symm
  subst this
  exact ⟨e', _, is_, inside, proper, r, still same (f := .room _ r) (.inr (.inl ⟨_, rfl, rfl⟩)) stands, uncalled⟩

/-! ## A host that waits to end -/

/-- The host, what hangs on it, and all in the scope occurrence it owns. -/
def sieged (occ : OccurrenceId → Prop) (x : ScopeOccurrenceId) (v : UnitKey) : Hold := ⟨occ, (· = x), (· = x), (· = v)⟩

section
variable {occ : OccurrenceId → Prop} {r : ScopeOccurrence}

theorem held_local {H : Hold} {o : Occurrence} {signal : Signal} {owns : Thing → Prop} {waits hung : ItemKey → Prop} (has : H.occ o.id) (keyed : H.key v) (hangs : ∀ key : ItemKey, hung key → H.occ key.occurrence) (rooms : ∀ x r, owns (.room x r) → H.occ o.id) (none_ : ∀ th, owns th → ∃ x r, th = .room x r) :
    ∀ s t, WellFormed program t → (∀ f, H.Guards f → (f.In s ↔ f.In t)) → (∀ key item, t.openItems[key]? = some item → item.attachedTo = some o.id → hung key → s.openItems[key]? = some item) →
    Held_ s o (.signal v signal) owns waits hung → Held_ t o (.signal v signal) owns waits hung := fun s t formed same _ held => {
  record := record_same same has held.record
  there := still same (f := .signal v signal) (.inr (.inr (.inr ⟨v, keyed, rfl⟩))) held.there
  seat := held.seat
  waits := fun key item found at_ => held.waits key item (was same (f := .item key item) (named same has (.inl at_)) found) at_
  hung := fun key item found at_ => held.hung key item (was same (f := .item key item) (named same has (.inr at_)) found) at_
  unheld := unheld_same same has held.unheld
  unlooped := unlooped_same same has held.unlooped
  sole := fun th there onto => by
    rcases onto with on_ | ⟨key, item, fired, it, rfl, found, hangs_⟩
    · cases th with
      | token => cases on_
      | signal k sig => exact held.sole _ (was same (f := .signal k sig) (named same has on_) there) (.inl on_)
      | room z e => exact held.sole _ ⟨was same (f := .room z e) (named same has on_) there.1, there.2⟩ (.inl on_)
      | arrival k flow => exact held.sole _ (was same (f := .parked k flow) (named same has (Option.some.inj on_)) there) (.inl on_)
    · have before := was same (f := .item item it) (named same has (.inr hangs_)) found
      have known := held.hung item it before hangs_
      have queued := was same (f := .signal key (.fire item fired)) (named same (hangs item known) rfl) there
      exact held.sole _ queued (.inr ⟨key, item, fired, it, rfl, before, hangs_⟩) }

theorem inside {H : Hold} (has : H.under x) {f : Fact} (at_ : f.place = some z) (above : Above z x) : H.Guards f := .inr (.inr (.inl ⟨z, x, has, .inl at_, above⟩))

theorem naming {H : Hold} (has : H.under x) {f : Fact} {id : OccurrenceId} (names_ : f.Names id) (above : Above id.scope x) : H.Guards f := .inr (.inr (.inl ⟨_, x, has, .inr ⟨id, names_, rfl⟩, above⟩))

theorem fort_local (ctx : Ctx) {H : Hold} (has : H.under x) : ∀ s t, WellFormed ctx.program s → WellFormed ctx.program t → (∀ f, H.Guards f → (f.In s ↔ f.In t)) → Fort s x r → Fort t x r := fun s t formed formed' same fort => {
  stands := ⟨still same (f := .room x r) (inside has rfl List.suffix_rfl) fort.stands.1, fort.stands.2⟩
  busy := by
    obtain ⟨p, o, record, scope, at_, begun⟩ := fort.busy
    exact ⟨p, o, still same (f := .record p o) (inside has rfl (scope ▸ List.suffix_rfl)) record, scope, at_, begun⟩
  empty := fun th there z sat seen above => by
    cases th with
    | token k one => exact fort.empty (.token k one) (was same (f := .token k one) (inside has sat above) there) z sat (.inr fun _ _ => Thing.noConfusion) above
    | signal k one =>
      have seen : z ∈ s.scopeMap := by
        obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (seen.resolve_right fun none_ => none_ k one rfl))
        exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [was same (f := .room z e) (inside has rfl above) found]; rfl)
      exact fort.empty (.signal k one) (was same (f := .signal k one) (inside has sat above) there) z sat (.inl seen) above
    | room => cases sat
    | arrival k flow => exact fort.empty (.arrival k flow) (was same (f := .parked k flow) (inside has sat above) there) z sat (.inr fun _ _ => Thing.noConfusion) above
  inner := fun th there id o onto found at_ => by
    have found' := was same (f := .record id o) (inside has rfl (at_ ▸ List.suffix_rfl)) found
    have lies : Above id.scope x := at_ ▸ List.suffix_rfl
    rcases onto with on_ | ⟨key, item, fired, it, rfl, stood, hangs⟩
    · cases th with
      | token => cases on_
      | signal k one => exact fort.inner (.signal k one) (was same (f := .signal k one) (naming has on_ lies) there) id o (.inl on_) found' at_
      | room z e => exact fort.inner (.room z e) ⟨was same (f := .room z e) (naming has on_ lies) there.1, there.2⟩ id o (.inl on_) found' at_
      | arrival k flow => cases on_; exact fort.inner (.arrival _ flow) (was same (f := .parked _ flow) (naming has rfl lies) there) _ o (.inl rfl) found' at_
    · have before := was same (f := .item item it) (naming has (.inr hangs) lies) stood
      have scope : item.occurrence.scope = id.scope := by
        have formed := formed'
        have named_ := formed.distinct.items _ _ stood
        obtain ⟨b, record⟩ := waits_at formed (by rw [named_]; exact stood)
        rw [← named_]
        have seat := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
        rw [formed.distinct.occurrencesKeyed _ _ record] at seat
        exact seat.trans (K5bDisarms.hung_scope formed ⟨by rw [named_]; exact stood, hangs⟩ record)
      have queued := was same (f := .signal key (.fire item fired)) (naming has (id := item.occurrence) rfl (scope ▸ lies)) there
      exact fort.inner (.signal key (.fire item fired)) queued id o (.inr ⟨key, item, fired, it, rfl, before, hangs⟩) found' at_
  leaf := fun z e found above => fort.leaf z e (was same (f := .room z e) (inside has rfl above) found) above }

end

end K5bFrame

#print axioms K5bFrame.room_local
#print axioms K5bFrame.departing_local
#print axioms K5bFrame.arrived_local
#print axioms K5bFrame.beginning_local
#print axioms K5bFrame.fort_local
#print axioms K5bFrame.held_local
