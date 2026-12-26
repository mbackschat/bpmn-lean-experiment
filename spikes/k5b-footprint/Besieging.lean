module

public import Withdrawing
public import Swaps
public import Moves
public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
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

/-!
# Spike (K5b, fifteenth pilot): claims on a host that will be interrupted

A pending firing and a pending cancellation are claims on state facts alone: the scope occurrence the host owns is only waited for from outside (`Fort`), and what
rests on an occurrence is told (`Held`). One lemma each keeps them beside any step (`Stepped`), whatever kind of unit took it.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bSignalled K5bCancels K5bFired K5bWipes K5bDisarms K5bInterrupts K5bCarried K5bBreaks
open K5bPasses (Passer PassStart passes pass_leaves passed)
open K5bAccuracy (Wired)

local instance waitsBesieging : K5bAccuracy.Waits := .all


variable {ctx : Ctx} {s t : State} {v : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} {σ x : ScopeOccurrenceId} {r : ScopeOccurrence}

/-- **A scope occurrence that only its owner's end will end**: a record in it keeps it busy, and nothing waits there, stands below it or rests on what is in it. -/
structure Fort (s : State) (x : ScopeOccurrenceId) (r : ScopeOccurrence) : Prop where
  stands : There s (.room x r)
  busy : ∃ (p : OccurrenceId) (o : Occurrence), s.occurrenceMap[p]? = some o ∧ p.scope = x ∧ o.scope = x ∧ o.begun = true
  empty : ∀ th, There s th → ∀ z, sits th = some z → (z ∈ s.scopeMap ∨ ∀ key signal, th ≠ .signal key signal) → ¬ Above z x
  inner : ∀ th, There s th → ∀ (id : OccurrenceId) (o : Occurrence), Onto s th id → s.occurrenceMap[id]? = some o → id.scope ≠ x
  leaf : ∀ (z : ScopeOccurrenceId) (e : ScopeOccurrence), s.scopeMap[z]? = some e → Above z x → z = x

theorem Fort.idles (fort : Fort s x r) (always : Always ctx s) {entry : ScopeOccurrence} (idle : Idling s entry) : entry.id ≠ x := by
  obtain ⟨p, o, record, _, scope, begun⟩ := fort.busy
  exact idle.away always ⟨_, .record record begun scope⟩

theorem parent_ne {y p : ScopeOccurrenceId} (parent : y.parent? = some p) : y ≠ p := fun same => by
  obtain ⟨_, longer⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  have := congrArg List.length longer
  rw [same] at this; simp at this

theorem above_parent_no {y p : ScopeOccurrenceId} (parent : y.parent? = some p) (above : Above p y) : False := by
  obtain ⟨_, longer⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  have := above.length_le
  rw [longer] at this; simp at this; omega

/-- The scope occurrence around one that stands, stands. -/
theorem parent_there {program : Program} (formed : WellFormed program s) {z p : ScopeOccurrenceId} {e : ScopeOccurrence} (found : s.scopeMap[z]? = some e) (parent : e.parent = some p) : ∃ e', s.scopeMap[p]? = some e' := by
  have member : e ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  obtain ⟨e', inside, same⟩ := List.mem_map.mp (Laws.State.parent_mem formed.rooted member parent)
  obtain ⟨k, stands⟩ := mem_scopeList.mp (by rwa [scopes_eq] at inside)
  exact ⟨e', by rw [← same, formed.distinct.scopesKeyed _ _ stands]; exact stands⟩

theorem parent_of {program : Program} (formed : WellFormed program s) {z p : ScopeOccurrenceId} {e : ScopeOccurrence} (found : s.scopeMap[z]? = some e) (parent : e.parent = some p) : z.parent? = some p := by
  rw [← formed.distinct.scopesKeyed _ _ found]; exact parent

/-- A step elsewhere accounts for nothing in it, and works elsewhere. -/
theorem Fort.apart (fort : Fort s x r) (always : Always ctx s) (always' : Always ctx t) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.room x r)) :
    ¬ Above σ x ∧ ∀ id o, s.occurrenceMap[id]? = some o → id.scope = x → ¬ mine id := by
  have formed := always.rest.formed
  have stood := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (show (s.scopeMap[x]?).isSome = true by rw [fort.stands.1]; rfl)
  refine ⟨fun above => ?_, fun id o record at_ taken => ?_⟩
  · obtain ⟨th, there, takes, sat | ⟨y, entry, rfl, parent⟩⟩ := moved.seat
    · exact fort.empty _ there _ sat (moved.stands.imp (fun h => h) fun none_ key signal is_ => none_ key signal (is_ ▸ takes)) above
    · obtain rfl := fort.leaf _ _ there.1 (above.trans (K5bCounts.above_of_parent parent))
      exact above_parent_no parent above
  · obtain ⟨th, there, takes, onto | ⟨key, item, h, found, onto, hangs, same⟩ | ⟨y, entry, rfl, inside⟩⟩ := moved.owed id taken
    · exact fort.inner th there id o onto record at_
    · have named := formed.distinct.items _ _ found
      have hung : K5bDisarms.Hung h s item := ⟨by rw [named]; exact found, hangs⟩
      have here : s.occurrenceMap[item.id.occurrence]? = some o := by rw [named, same]; exact record
      obtain ⟨_, inside, keyed, _⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, found⟩) _ hangs
      obtain ⟨k, stands⟩ := mem_occurrenceList.mp inside
      have := formed.distinct.occurrencesKeyed _ _ stands
      refine fort.inner th there h _ onto (by rw [← keyed, this]; exact stands) ?_
      rw [← K5bDisarms.hung_scope formed hung here, ← formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩), formed.distinct.occurrencesKeyed _ _ record]
      exact at_
    · exact moved.outside (.room x r) fort.stands unspent x rfl stood y entry takes there (at_ ▸ inside)

theorem new_below {program : Program} (formed : WellFormed program t) (moved : Moved Loose Cls spent mine v σ s t) (away : ¬ Above σ x) (leaf : ∀ (z : ScopeOccurrenceId) (e : ScopeOccurrence), s.scopeMap[z]? = some e → Above z x → z = x)
    {z : ScopeOccurrenceId} {e : ScopeOccurrence} (found : t.scopeMap[z]? = some e) (parent : e.parent = some σ) (above : Above z x) : z = x := by
  obtain ⟨e', stands⟩ := parent_there formed found parent
  rcases above_or_eq above (parent_of formed found parent) with above | one
  · rcases moved.scopes σ e' stands with was | ⟨loop, _⟩
    · exact (away above).elim
    · exact (parent_ne (parent_of formed stands loop) rfl).elim
  · exact one.symm

theorem Fort.unsignalled {program : Program} (fort : Fort s x r) (formed : WellFormed program t) (moved : Moved Loose Cls spent mine v σ s t) (away : ¬ Above σ x) {k : UnitKey} {signal : Signal} (there : t.queuedSignals[k]? = some signal)
    {z : ScopeOccurrenceId} (sat : home signal = some z) (seen : z ∈ t.scopeMap) (above : Above z x) : False := by
  have stands : s.scopeMap[z]? ≠ none := by
    obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp seen)
    rcases moved.scopes z e found with was | ⟨parent, _⟩
    · rw [was]; exact nofun
    · rw [new_below formed moved away fort.leaf found parent above, fort.stands.1]; exact nofun
  rcases moved.signals k signal there with was | ⟨_, _, at_⟩
  · exact fort.empty (.signal k signal) was z sat (.inl (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr stands))) above
  · exact (at_ _ sat).elim (fun same => away (same ▸ above)) stands

/-- **It lasts beside any step that does not take it.** -/
theorem Fort.keeps (fort : Fort s x r) (always : Always ctx s) (always' : Always ctx t) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.room x r)) : Fort t x r := by
  obtain ⟨away, free⟩ := fort.apart always always' moved unspent
  have formed := always.rest.formed
  have stood : ∃ entry, s.scopeMap[x]? = some entry := ⟨_, fort.stands.1⟩
  obtain ⟨p, o, record, scope, at_, begun⟩ := fort.busy
  have old : ∀ {id : OccurrenceId} {o}, t.occurrenceMap[id]? = some o → id.scope = x → s.occurrenceMap[id]? = some o := fun {id o} found at_ => (moved.records id o found).elim (fun was => was) fun same =>
    (away ((show σ = x by rw [← same, ← always'.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, found⟩), always'.rest.formed.distinct.occurrencesKeyed _ _ found]; exact at_) ▸ List.suffix_rfl)).elim
  have never : ∀ {id : OccurrenceId} {o}, t.occurrenceMap[id]? = some o → id.scope = x → ¬ (mine id ∨ s.occurrenceMap[id]? = none) := fun found at_ gone =>
    gone.elim (free _ _ (old found at_) at_) fun none_ => nomatch none_.symm.trans (old found at_)
  refine ⟨moved.keeps _ fort.stands unspent, ⟨p, o, moved.held _ _ record (free _ _ record scope), scope, at_, begun⟩, fun th there z sat seen above => ?_, fun th there id o onto found at_ => ?_, fun z e found above => ?_⟩
  · cases th with
    | token k token => exact (moved.tokens k token there).elim (fun was => fort.empty (.token k token) was z sat (.inr fun _ _ => Thing.noConfusion) above) fun ⟨at_, _⟩ => away (at_.symm.trans (Option.some.inj sat) ▸ above)
    | signal k signal =>
      exact fort.unsignalled always'.rest.formed moved.toMoved away there sat (seen.resolve_right fun none_ => none_ k signal rfl) above
    | room => cases sat
    | arrival k flow => exact (moved.parked k flow there).elim (fun was => fort.empty (.arrival k flow) was z sat (.inr fun _ _ => Thing.noConfusion) above) fun ⟨at_, _⟩ => away (at_.symm.trans (Option.some.inj sat) ▸ above)
  · have no := never found at_
    have here := old found at_
    rcases onto with rests | ⟨k, item, fired, one, rfl, stands, hangs⟩
    · cases th with
      | token => cases rests
      | signal k signal => exact (moved.signals k signal there).elim (fun was => fort.inner (.signal k signal) was id o (.inl rests) here at_) fun ⟨_, named, _⟩ => no (named _ rests)
      | room y e => exact (moved.scopes y e there.1).elim (fun was => fort.inner (.room y e) ⟨was, there.2⟩ id o (.inl rests) here at_) fun ⟨_, owns⟩ => no (owns _ rests)
      | arrival k flow => exact (moved.parked k flow there).elim (fun was => fort.inner (.arrival k flow) was id o (.inl rests) here at_) fun ⟨_, gone⟩ => no (Option.some.inj rests ▸ gone)
    · rcases moved.items item one stands with was | ⟨_, _, hung⟩
      · rcases moved.signals k _ there with waited | ⟨_, named, _⟩
        · exact fort.inner (.signal k (.fire item fired)) waited id o (.inr ⟨k, item, fired, one, rfl, was, hangs⟩) here at_
        · have key := formed.distinct.items _ _ was
          obtain ⟨o', record'⟩ := waits_at formed (by rw [key]; exact was)
          rw [key] at record'
          have lies : item.occurrence.scope = x := by
            rw [← formed.distinct.occurrencesKeyed _ _ record', formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record'⟩), K5bDisarms.hung_scope formed ⟨by rw [key]; exact was, hangs⟩ (by rw [key]; exact record')]
            exact at_
          exact (named _ rfl).elim (free _ _ record' lies) fun none_ => nomatch none_.symm.trans record'
      · exact no (hung _ hangs)
  · rcases moved.scopes z e found with was | ⟨parent, _⟩
    · exact fort.leaf z e was above
    · exact new_below always'.rest.formed moved.toMoved away fort.leaf found parent above

/-- **What is known of an occurrence that rests on what waits**: `one` waits for it, and `owns` tells the scope occurrences it owns, `waits` its own items, `hung` those that hang on it. -/
structure Held_ (s : State) (o : Occurrence) (one : Thing) (owns : Thing → Prop) (waits hung : ItemKey → Prop) : Prop where
  record : s.occurrenceMap[o.id]? = some o
  there : There s one
  seat : sits one = some o.id.scope
  sole : ∀ th, There s th → Onto s th o.id → th = one ∨ owns th
  waits : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence = o.id → waits key
  hung : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.attachedTo = some o.id → hung key
  unheld : s.slots.heldMap[o.id]? = none
  unlooped : s.slots.multiInstanceMap[o.id]? = none

variable {o : Occurrence} {one : Thing} {owns : Thing → Prop} {waits hung : ItemKey → Prop}

/-- It lasts beside a step that does not account for it, nor for what hangs on it. -/
theorem Held_.keeps (held : Held_ s o one owns waits hung) (always : Always ctx s) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent one) (free : ¬ mine o.id) (freed : ∀ key, hung key → ¬ mine key.occurrence) :
    Held_ t o one owns waits hung := by
  have formed := always.rest.formed
  have no : ¬ (mine o.id ∨ s.occurrenceMap[o.id]? = none) := fun gone => gone.elim free fun none_ => nomatch none_.symm.trans held.record
  refine ⟨moved.held _ _ held.record free, moved.keeps _ held.there unspent, held.seat, fun th there onto => ?_, fun key item found at_ => ?_, fun key item found at_ => ?_, ?_, ?_⟩
  · rcases onto with rests | ⟨k, item, fired, other, rfl, stands, hangs⟩
    · cases th with
      | token => cases rests
      | signal k signal => exact (moved.signals k signal there).elim (fun was => held.sole (.signal k signal) was (.inl rests)) fun ⟨_, named, _⟩ => (no (named _ rests)).elim
      | room y e => exact (moved.scopes y e there.1).elim (fun was => held.sole (.room y e) ⟨was, there.2⟩ (.inl rests)) fun ⟨_, owned⟩ => (no (owned _ rests)).elim
      | arrival k flow => exact (moved.parked k flow there).elim (fun was => held.sole (.arrival k flow) was (.inl rests)) fun ⟨_, gone⟩ => (no (Option.some.inj rests ▸ gone)).elim
    · rcases moved.items item other stands with was | ⟨_, _, hung⟩
      · rcases moved.signals k _ there with waited | ⟨_, named, _⟩
        · exact held.sole (.signal k (.fire item fired)) waited (.inr ⟨k, item, fired, other, rfl, was, hangs⟩)
        · have key := formed.distinct.items _ _ was
          obtain ⟨_, record⟩ := waits_at formed (by rw [key]; exact was)
          rw [key] at record
          exact ((named _ rfl).elim (freed _ (held.hung _ _ was hangs)) fun none_ => nomatch none_.symm.trans record).elim
      · exact (no (hung _ hangs)).elim
  · exact (moved.items key item found).elim (fun was => held.waits key item was at_) fun ⟨gone, _⟩ => (no (at_ ▸ gone)).elim
  · exact (moved.items key item found).elim (fun was => held.hung key item was at_) fun ⟨_, _, hung⟩ => (no (hung _ at_)).elim
  · cases found : t.slots.heldMap[o.id]? with
    | none => rfl
    | some r => exact (moved.waiting _ r found).elim (fun was => nomatch held.unheld.symm.trans was) fun ⟨_, gone⟩ => (no gone).elim
  · cases found : t.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some r => exact (moved.bodies _ r found).elim (fun ⟨_, was⟩ => nomatch held.unlooped.symm.trans was) fun gone => (no gone).elim

/-- **A host that waits to end is no step's but its own**, nor is the scope occurrence it owns. -/
theorem Fort.guarded (fort : Fort s x r) (held : Held_ s o one (· = .room x r) (fun _ => False) hung) (rooms : ∀ y e, one ≠ .room y e) (always : Always ctx s) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent one) (owned : r.occurrence = some o.id) :
    ¬ spent (.room x r) ∧ ¬ mine o.id := by
  have formed := always.rest.formed
  obtain ⟨home, homes⟩ : ∃ e, s.scopeMap[o.id.scope]? = some e := by
    obtain ⟨e', at_⟩ := parent_there formed fort.stands.1 (show r.parent = some o.id.scope from (congrArg ScopeOccurrenceId.parent? (formed.distinct.scopesKeyed _ _ fort.stands.1)).trans (owned_parent formed fort.stands.1 owned))
    exact ⟨e', at_⟩
  have stood := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (show (s.scopeMap[o.id.scope]?).isSome = true by rw [homes]; rfl)
  have lies_ : lies one = some o.id.scope := by
    cases one with
    | room y e => exact (rooms y e rfl).elim
    | _ => exact held.seat
  have beside : ∀ y e, spent (.room y e) → There s (.room y e) → ¬ Above o.id.scope y := fun y e takes there => moved.outside one held.there unspent _ lies_ stood y e takes there
  have safe : ¬ spent (.room x r) := fun takes => by
    rcases (moved.rooms x r takes fort.stands).2 with idle | ⟨th, z, e, h, there, takes', free, onto, stands, taken, owns, above⟩
    · exact fort.idles always idle (formed.distinct.scopesKeyed _ _ fort.stands.1)
    · by_cases same : z = x
      · subst same
        obtain rfl := Option.some.inj (stands.1.symm.trans fort.stands.1)
        obtain rfl := Option.some.inj (owns.symm.trans owned)
        exact (held.sole th there onto).elim (fun is_ => unspent (is_ ▸ takes')) fun is_ => free _ _ is_
      · exact (above_or_eq above (owned_parent formed fort.stands.1 owned)).elim (beside z e taken stands) fun is_ => same is_
  refine ⟨safe, fun taken => ?_⟩
  obtain ⟨th, there, takes, onto | ⟨key, item, h, found, onto, hangs, same⟩ | ⟨y, entry, rfl, inside⟩⟩ := moved.owed _ taken
  · exact (held.sole th there onto).elim (fun is_ => unspent (is_ ▸ takes)) fun is_ => safe (is_ ▸ takes)
  · exact held.waits key item found same
  · exact beside y entry takes there inside

/-- An occurrence that goes on by itself is no step's but its own. -/
theorem Held_.guarded (held : Held_ s o one (fun _ => False) waits (fun _ => False)) (rooms : ∀ y e, one ≠ .room y e) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent one) (stood : o.id.scope ∈ s.scopeMap)
    (waited : ∀ (key : ItemKey) item h, s.openItems[key]? = some item → waits key → item.attachedTo = some h → ∀ th, There s th → Onto s th h → ¬ spent th) : ¬ mine o.id := fun taken => by
  have lies_ : lies one = some o.id.scope := by
    cases one with
    | room y e => exact (rooms y e rfl).elim
    | _ => exact held.seat
  obtain ⟨th, there, takes, onto | ⟨key, item, h, found, onto, hangs, same⟩ | ⟨y, entry, rfl, inside⟩⟩ := moved.owed _ taken
  · exact (held.sole th there onto).elim (fun is_ => unspent (is_ ▸ takes)) id
  · exact waited key item h found (held.waits key item found same) hangs th there onto takes
  · exact moved.outside one held.there unspent _ lies_ stood y entry takes there inside

end K5bAlways

#print axioms K5bAlways.Fort.guarded
#print axioms K5bAlways.Held_.keeps
#print axioms K5bAlways.Held_.guarded
#print axioms K5bAlways.Fort.keeps
