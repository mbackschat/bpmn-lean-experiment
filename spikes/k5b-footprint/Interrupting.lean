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

/-!
# Spike (K5b, fifteenth pilot): an interrupting boundary, as three kinds of the class

The firing, the host's cancellation and the boundary's own completion, each a claim on the state while it waits, kept beside any step, and a unit any other may stand
beside. The three share one lemma (`ending_acts`): what they take and account for is read off their footprint.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bClosers (closerEffect known_neighbour)
open K5bTies (ranUnit)
open K5bGeneral K5bSignalled K5bCancels K5bFired K5bWipes K5bDisarms K5bInterrupts K5bCarried K5bBreaks
open K5bPasses (Passer PassStart passes pass_leaves passed)
open K5bAccuracy (Wired)

local instance waitsInterrupting : K5bAccuracy.Waits := .all



variable {ctx : Ctx} {s t : State} {v : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} {σ x : ScopeOccurrenceId} {r : ScopeOccurrence}
variable {o b : Occurrence} {one : Thing} {owns : Thing → Prop} {waits hung : ItemKey → Prop} {signal : Signal} {key : UnitKey}

/-- **A host that waits to end**, and the scope occurrence it owns. -/
structure Walled (ctx : Ctx) (s : State) (x : ScopeOccurrenceId) (r : ScopeOccurrence) (o : Occurrence) (one : Thing) (hung : ItemKey → Prop) : Prop where
  fort : Fort s x r
  owned : r.occurrence = some o.id
  interior : Interior ctx.program r
  mute : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence.scope = x → ∀ name, ¬ conditionReads ctx item.element name
  unmarked : s.interrupted[x]? = none
  host : Held_ s o one (· = .room x r) (fun _ => False) hung

theorem Walled.shut (walled : Walled ctx s x r o (.signal key signal) hung) (rests : Onto s (.signal key signal) o.id) : Shut s x :=
  .inr ⟨key, signal, r, o.id, walled.host.there, rests, walled.fort.stands.1, walled.owned⟩

theorem Walled.guarded (walled : Walled ctx s x r o (.signal key signal) hung) (rests : Onto s (.signal key signal) o.id) (always : Always ctx s) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.signal key signal)) :
    ¬ spent (.room x r) ∧ ¬ mine o.id :=
  walled.fort.guarded walled.host (fun _ _ => Thing.noConfusion) always moved unspent walled.owned (walled.shut rests) rests

theorem Walled.keeps (walled : Walled ctx s x r o (.signal key signal) hung) (rests : Onto s (.signal key signal) o.id) (always : Always ctx s) (always' : Always ctx t) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.signal key signal))
    (freed : ∀ key, hung key → ¬ mine key.occurrence) : Walled ctx t x r o (.signal key signal) hung := by
  obtain ⟨safe, free⟩ := walled.guarded rests always moved unspent
  have shut := walled.shut rests
  obtain ⟨away, inside⟩ := walled.fort.apart always shut moved safe
  refine ⟨walled.fort.keeps always always' shut moved safe, walled.owned, walled.interior, fun k item found at_ => ?_, ?_, walled.host.keeps always moved unspent free freed⟩
  · rcases moved.items k item found with was | ⟨gone, new, _⟩
    · exact walled.mute k item was at_
    · have formed' := always'.rest.formed
      have named := formed'.distinct.items _ _ found
      obtain ⟨o', record⟩ := waits_at formed' (by rw [named]; exact found)
      rw [named] at record
      rcases moved.records _ _ record with was | new
      · exact (gone.elim (inside _ _ was at_) fun none_ => nomatch none_.symm.trans was).elim
      · refine (new.clear shut (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [walled.fort.stands.1]; rfl)) away ?_).elim
        rw [← formed'.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩), formed'.distinct.occurrencesKeyed _ _ record, at_]
        exact List.suffix_rfl
  · exact (moved.marks x).elim id fun same => same.1.trans walled.unmarked

theorem Always.untokened (always : Always ctx s) (waits : s.queuedSignals[v]? = some signal) : s.queuedTokens[v]? = none := by
  cases found : s.queuedTokens[v]? with
  | none => rfl
  | some token => obtain ⟨p, i, same⟩ := always.tokenKeys _ _ found; exact ((always.signalKeys _ _ waits).1 p i same).elim

/-- The root has no owner. -/
theorem unrooted {program : Program} (formed : WellFormed program s) {y : ScopeOccurrenceId} {e : ScopeOccurrence} {h : OccurrenceId} (found : s.scopeMap[y]? = some e) (owns : e.occurrence = some h) : y ≠ State.root := fun same => by
  have := owned_parent formed found owns
  rw [same] at this; simp [State.root] at this

/-- What an occurrence owns, by the record. -/
theorem region_iff {program : Program} (formed : WellFormed program s) {h : OccurrenceId} {y : ScopeOccurrenceId} : y ∈ s.owners.getD h ∅ ↔ ∃ e, s.scopeMap[y]? = some e ∧ e.occurrence = some h := by
  rw [formed.owners.members]
  unfold ownerIn
  exact Option.bind_eq_some_iff

theorem singleton_of {l : List ScopeOccurrenceId} (nodup : l.Nodup) (all : ∀ y ∈ l, y = x) (inside : x ∈ l) : l = [x] := by
  cases l with
  | nil => cases inside
  | cons a rest =>
    obtain rfl := all a (.head _)
    cases rest with
    | nil => rfl
    | cons c _ => exact ((List.nodup_cons.mp nodup).1 (all c (.tail _ (.head _)) ▸ .head _)).elim

theorem Walled.region (walled : Walled ctx s x r o one hung) (rooms : ∀ y e, one ≠ .room y e) (always : Always ctx s) {y : ScopeOccurrenceId} : y ∈ s.owners.getD o.id ∅ ↔ y = x := by
  have formed := always.rest.formed
  refine (region_iff formed).trans ⟨fun ⟨e, found, owns⟩ => ?_, fun same => ⟨r, same ▸ walled.fort.stands.1, walled.owned⟩⟩
  exact (walled.host.sole (.room y e) ⟨found, unrooted formed found owns⟩ (.inl owns)).elim (fun is_ => (rooms y e is_.symm).elim) fun is_ => (Thing.room.inj is_).1

theorem Walled.owner (walled : Walled ctx s x r o one hung) (rooms : ∀ y e, one ≠ .room y e) (always : Always ctx s) : (s.ownedBy o.id).map (·.id) = [x] := by
  rw [owned_ids always.rest.formed]
  exact singleton_of Std.ExtTreeMap.nodup_keys (fun y inside => (walled.region rooms always).mp (Std.ExtTreeMap.mem_keys.mp inside)) (Std.ExtTreeMap.mem_keys.mpr ((walled.region rooms always).mpr rfl))

/-! ## The cancellation -/

theorem Walled.cancels (walled : Walled ctx s x r o (.signal v (.cancel o.id)) fun _ => False) (always : Always ctx s) (asked : K5bDue.Asked ctx.program) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) :
    (Kind.cancel o.id x o).Known ctx v s := by
  have formed := always.rest.formed
  have waits : s.queuedSignals[v]? = some (.cancel o.id) := walled.host.there
  refine ⟨unseeded, ⟨always.rest, waits, unrun⟩, ⟨⟨alike_self formed (always.runless asked), walled.host.record, walled.owner (fun _ _ => Thing.noConfusion) always, .refl _ _⟩, rfl, ⟨⟨o, walled.host.record⟩, ?_, fun other hung => ?_, fun other found at_ => ?_⟩, fun y inside entry found => ?_⟩, walled.host.unheld, always.untokened waits⟩
  · rw [formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, walled.host.record⟩)]
    exact scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, walled.host.record⟩))
  · exact (walled.host.hung _ _ hung.1 hung.2).elim
  · exact (walled.host.waits _ _ found at_).elim
  · obtain rfl := (walled.region (fun _ _ => Thing.noConfusion) always).mp inside
    cases found.symm.trans walled.fort.stands.1; exact walled.interior

/-! ## What such a unit takes, once for all of them -/

/-- **A unit that goes on with an occurrence and may end what it owns**: `rooms` tells that each scope occurrence it owns is held by it alone. -/
structure Ender (s : State) (v : UnitKey) (q : K5bGeneral.Own) (signal : Signal) (o : Occurrence) (owns : Thing → Prop) (waits hung : ItemKey → Prop) : Prop where
  home : q.home = o.id.scope
  acts : q.acts = some o.id
  held : Held_ s o (.signal v signal) owns waits hung
  rests : Onto s (.signal v signal) o.id
  whose : ∀ th, owns th → ∃ y e, th = .room y e ∧ e.occurrence = some o.id
  rooms : ∀ y e, There s (.room y e) → e.occurrence = some o.id → Fort s y e ∧ s.interrupted[y]? = none
  only : ∀ h x e, Onto s (.signal v signal) h → There s (.room x e) → e.occurrence = some h → h = o.id
  freed : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.attachedTo = some o.id → ∀ th, There s th → on s th = some key.occurrence → th = .signal v signal

namespace Ender

variable {q : K5bGeneral.Own}

theorem region (ender : Ender s v q signal o owns waits hung) (formed : WellFormed ctx.program s) {y : ScopeOccurrenceId} (within : q.region s y) : ∃ e, There s (.room y e) ∧ e.occurrence = some o.id := by
  obtain ⟨h, acts, inside⟩ := within
  obtain rfl := Option.some.inj (ender.acts.symm.trans acts)
  obtain ⟨e, found, owned⟩ := (region_iff formed).mp inside
  exact ⟨e, ⟨found, unrooted formed found owned⟩, owned⟩

theorem regioned (ender : Ender s v q signal o owns waits hung) (formed : WellFormed ctx.program s) {y : ScopeOccurrenceId} {e : ScopeOccurrence} (there : There s (.room y e)) (owned : e.occurrence = some o.id) : Within q s y :=
  ⟨y, ⟨o.id, ender.acts, (region_iff formed).mpr ⟨e, there.1, owned⟩⟩, List.suffix_rfl⟩

/-- What stands in what it may end is that itself. -/
theorem inside (ender : Ender s v q signal o owns waits hung) (formed : WellFormed ctx.program s) {z : ScopeOccurrenceId} (within : Within q s z) {e : ScopeOccurrence} (found : s.scopeMap[z]? = some e) : e.occurrence = some o.id ∧ Fort s z e ∧ s.interrupted[z]? = none := by
  obtain ⟨y, there, above⟩ := within
  obtain ⟨e', room, owned⟩ := ender.region formed there
  obtain rfl := (ender.rooms y e' room owned).1.leaf z e found above
  cases room.1.symm.trans found
  exact ⟨owned, ender.rooms _ _ room owned⟩

theorem empty (ender : Ender s v q signal o owns waits hung) (formed : WellFormed ctx.program s) {th : Thing} (there : There s th) {z : ScopeOccurrenceId} (sat : sits th = some z) (seen : z ∈ s.scopeMap ∨ ∀ key signal, th ≠ .signal key signal) : ¬ Within q s z := fun ⟨y, within, above⟩ => by
  obtain ⟨e, room, owned⟩ := ender.region formed within; exact (ender.rooms y e room owned).1.empty th there z sat seen above

/-- Nothing else rests on its occurrence but what it takes. -/
theorem takes (ender : Ender s v q signal o owns waits hung) (formed : WellFormed ctx.program s) {th : Thing} (there : There s th) (onto : Onto s th o.id) : Takes_ q s (.signal v signal) th := by
  rcases ender.held.sole th there onto with is_ | is_
  · exact .inl is_
  · obtain ⟨y, e, rfl, owned⟩ := ender.whose th is_; exact .inr ⟨y, e, rfl, ender.regioned formed there owned⟩

theorem spares (ender : Ender s v q signal o owns waits hung) (always : Always ctx s) : Spares_ q s (.signal v signal) := by
  have formed := always.rest.formed
  refine ⟨fun th there _ z sat seen => ender.empty formed there sat seen, fun th there other id named taken => ?_, fun z within => ?_⟩
  · rcases taken with here | ⟨here | within | ⟨key, item, h, found, here, hangs, same⟩, o', record⟩
    · obtain rfl := Option.some.inj (here.symm.trans ender.acts); exact other (ender.takes formed there (.inl named))
    · obtain rfl := Option.some.inj (here.symm.trans ender.acts); exact other (ender.takes formed there (.inl named))
    · have stands : id.scope ∈ scopeIds s := by
        have := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
        rw [formed.distinct.occurrencesKeyed _ _ record] at this; rw [this]; exact formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, record⟩)
      obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct stands))
      exact (ender.inside formed within found).2.1.inner th there id o' (.inl named) record rfl
    · obtain rfl := Option.some.inj (here.symm.trans ender.acts)
      exact other (.inl (ender.freed key item found hangs th there (same ▸ named)))
  · rcases always.marks z with none_ | ⟨e, found⟩
    · exact none_
    · exact (ender.inside formed within found).2.2

/-- What waits beside it is none of what it takes. -/
theorem leaves (ender : Ender s v q signal o owns waits hung) (always : Always ctx s) {e' : Enabled} (waits' : Waits s e') (other : thing e' ≠ .signal v signal) : ¬ Takes_ q s (.signal v signal) (thing e') := fun taken => by
  rcases taken with same | ⟨y, e, same, within⟩
  · exact other same
  · cases e' with
    | token => cases same
    | signal => cases same
    | idle entry => cases same; exact (ender.inside always.rest.formed within (entry_at always waits'.1)).2.1.idles always waits' rfl

theorem clear (ender : Ender s v q signal o owns waits hung) (always : Always ctx s) {y : ScopeOccurrenceId} (within : q.region s y) {e' : Enabled} (waits' : Waits s e') :
    (∀ z, sits (thing e') = some z → z ∈ scopeIds s → ¬ Above z y) ∧ ∀ entry, e' = .idle entry → ¬ Above entry.id y := by
  refine ⟨fun z sat stands above => ender.empty always.rest.formed (waits'.there always) sat (.inl (scopeMap_of_ids always.rest.formed.distinct stands)) ⟨y, within, above⟩, fun entry is_ above => ?_⟩
  subst is_
  exact (ender.inside always.rest.formed ⟨y, within, above⟩ (entry_at always waits'.1)).2.1.idles always waits' rfl

theorem owed (ender : Ender s v q signal o owns waits hung) (always : Always ctx s) {id : OccurrenceId} (taken : Mine_ q s id) : Onto s (.signal v signal) id ∨ (∃ (key : ItemKey) (item : OpenItem) (h : OccurrenceId), s.openItems[key]? = some item ∧ Onto s (.signal v signal) h ∧ item.attachedTo = some h ∧ key.occurrence = id) ∨
    ∃ y entry, Takes_ q s (.signal v signal) (.room y entry) ∧ There s (.room y entry) ∧ Above id.scope y := by
  rcases taken with here | ⟨here | ⟨y, within, above⟩ | ⟨key, item, h, found, here, hangs, same⟩, _⟩
  · obtain rfl := Option.some.inj (ender.acts.symm.trans here); exact .inl ender.rests
  · obtain rfl := Option.some.inj (ender.acts.symm.trans here); exact .inl ender.rests
  · obtain ⟨e, room, _⟩ := ender.region always.rest.formed within; exact .inr (.inr ⟨y, e, .inr ⟨y, e, rfl, y, within, List.suffix_rfl⟩, room, above⟩)
  · obtain rfl := Option.some.inj (ender.acts.symm.trans here); exact .inr (.inl ⟨key, item, _, found, ender.rests, hangs, same⟩)

theorem beside (ender : Ender s v q signal o owns waits hung) (always : Always ctx s) {y : ScopeOccurrenceId} {e : ScopeOccurrence} (within : Within q s y) {th : Thing} (there : There s th) (other : ¬ Takes_ q s (.signal v signal) th)
    {z : ScopeOccurrenceId} (lies_ : lies th = some z) (stands : z ∈ s.scopeMap) : ¬ Above z y := fun above => by
  have deep : Within q s z := within.elim fun w ⟨there', at_⟩ => ⟨w, there', at_.trans above⟩
  cases th with
  | room z' e' => cases lies_; exact other (.inr ⟨_, _, rfl, deep⟩)
  | token => exact ender.empty always.rest.formed there lies_ (.inl stands) deep
  | signal => exact ender.empty always.rest.formed there lies_ (.inl stands) deep
  | arrival => exact ender.empty always.rest.formed there lies_ (.inl stands) deep

/-- **So it is one any other may stand beside.** -/
theorem unit (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) {k : Kind} (known : k.Known ctx v s) (next : k.next = .signal signal) (ender : Ender s v k.own signal o owns waits hung)
    (unread : ∀ o' writes, (∀ x, k.own.region s x → ¬ Above o'.scope x) → Apart' (closerEffect o' writes) (k.effect ctx s))
    (moves : ∀ t, act ctx v signal s = .ok t → Shrinks v k.own s t ∧ (∀ i token, t.queuedTokens[v.tokenUnit i]? = some token → Cls t (.token (v.tokenUnit i) token)) ∧
      (∀ i one, t.queuedSignals[v.signalUnit i]? = some one → Cls t (.signal (v.signalUnit i) one)) ∧ ∀ y e, t.scopeMap[y]? = some e → Within k.own s y → Cls t (.room y e)) : Acts ctx Loose Cls v (.signal v signal (batchOf v)) s := by
  have always := good.always
  have formed := always.rest.formed
  have beside := known_neighbour wired asked always.whole known
  have record := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, ender.held.record⟩)
  have running : ∀ u y, ranUnit Registry.hooks ctx (.signal v signal (batchOf v)) u = some y ↔ k.next.run ctx v u = .ok y := fun u y => by rw [next]; exact K5bLanes.signal_run
  refine .unit (spent := Takes_ k.own s (.signal v signal)) (mine := Mine_ k.own s) beside running (ender.held.seat.trans (by rw [ender.home])) (by rw [ender.home, record]; exact formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, ender.held.record⟩))
    ⟨.inl rfl, fun _ _ taken => taken.elim (fun same => same) fun ⟨_, _, same, _⟩ => nomatch same⟩ (fun e' waits' other => ender.leaves always waits' other)
    ⟨fun _ => .inl, fun id o' record within => .inr ⟨.inr (.inl within), o', record⟩⟩ (fun y within e' waits' _ => ender.clear always within waits') (.inr fun id acts => ?_) unread
    (fun id taken => (ender.owed always taken).imp_right (Or.imp_right .inl)) (fun _ h x e onto there owned => .inr ⟨x, e, rfl, ender.regioned formed there (ender.only h x e onto there owned ▸ owned)⟩) (fun y e taken there => ?_) fun t ran => ?_
  · obtain rfl := Option.some.inj (ender.acts.symm.trans acts)
    exact ⟨ender.rests, fun e' waits' other onto => ender.leaves always waits' other (ender.takes formed (waits'.there always) onto)⟩
  · rcases taken with same | ⟨_, _, same, within⟩
    · cases same
    · cases same
      have owned := (ender.inside formed within there.1).1
      exact ⟨fun h owns => .inl (ender.acts.trans (owned.symm.trans owns)), .inr ⟨y, e, o.id, ender.rests, there, .inr ⟨y, e, rfl, within⟩, owned, List.suffix_rfl⟩, fun th at_ other z lies_ stands => ender.beside always (e := e) within at_ other lies_ stands⟩
  · obtain ⟨shrinks, bornT, bornS, bornR⟩ := moves t (K5bLanes.signal_run.mp ran)
    exact spoiled_moved always beside ((running s t).mp ran) ender.held.there (ender.held.seat.trans (by rw [ender.home])) shrinks (ender.spares always) bornT bornS bornR

end Ender

/-! ## The three units -/

/-- What a unit that takes a host away does is apart from a completion elsewhere: no condition is heard in what it takes. -/
theorem host_unread {e : ElementId} {host : OccurrenceId} {element : ScopeOccurrenceId → ElementId}
    (mute : ∀ x ∈ s.owners.getD host ∅, ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope x → ∀ name, ¬ conditionReads ctx item.element name) {o' : Occurrence} {writes : List (String × Value)}
    (outside : ∀ x ∈ s.owners.getD host ∅, ¬ Above o'.scope x) : Kernel.Proofs.Concurrency.Bridge.Apart' (closerEffect o' writes) (K5bFired.hostEffect ctx e host element s) := by
  refine ⟨fun cell => ⟨fun no => ?_, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun removed place => ⟨fun no => no.1.elim, fun ⟨removes, places, reached⟩ => ?_⟩⟩
  · rcases no.2 with ⟨x, inside, key, item, found, above, reads⟩ | no
    · exact mute x inside key item found above _ reads
    · exact no
  · obtain ⟨x, inside, rfl⟩ := removes
    cases places; exact outside x inside reached.2.1

theorem Walled.unread (walled : Walled ctx s x r o one hung) (rooms : ∀ y e, one ≠ .room y e) (always : Always ctx s) {e : ElementId} {element : ScopeOccurrenceId → ElementId} {o' : Occurrence} {writes : List (String × Value)}
    (outside : ∀ x ∈ s.owners.getD o.id ∅, ¬ Above o'.scope x) : Kernel.Proofs.Concurrency.Bridge.Apart' (closerEffect o' writes) (K5bFired.hostEffect ctx e o.id element s) := by
  have formed := always.rest.formed
  refine host_unread (fun y inside key item found above => ?_) outside
  obtain rfl := (walled.region rooms always).mp inside
  obtain ⟨o'', record⟩ := waits_at formed (by rw [formed.distinct.items _ _ found]; exact found)
  rw [formed.distinct.items _ _ found] at record
  have stands : key.occurrence.scope ∈ scopeIds s := by
    have := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
    rw [formed.distinct.occurrencesKeyed _ _ record] at this; rw [this]; exact formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, record⟩)
  obtain ⟨e', there⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct stands))
  exact walled.mute key item found (walled.fort.leaf _ _ there above)

theorem Walled.rooms (walled : Walled ctx s x r o one hung) (rooms : ∀ y e, one ≠ .room y e) (always : Always ctx s) (y : ScopeOccurrenceId) (e : ScopeOccurrence) (there : There s (.room y e)) (owned : e.occurrence = some o.id) :
    Fort s y e ∧ s.interrupted[y]? = none := by
  obtain rfl := (walled.region rooms always).mp ((region_iff always.rest.formed).mpr ⟨e, there.1, owned⟩)
  cases there.1.symm.trans walled.fort.stands.1; exact ⟨walled.fort, walled.unmarked⟩

theorem tokenless (always : Always ctx s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (i : Nat) : s.queuedTokens[v.tokenUnit i]? = none := by
  have none_ : ¬ K5bDue.Hung s (v.tokenUnit i) := fun hung => (hung v _ rfl).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded
  cases found : s.queuedTokens[v.tokenUnit i]? with
  | none => rfl
  | some _ => exact (none_ (always.whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))).elim

theorem signalless (always : Always ctx s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (i : Nat) : s.queuedSignals[v.signalUnit i]? = none := (childless always.whole.mixed unseeded unrun i).2.2

/-- **The host's cancellation.** -/
theorem Walled.cancel_acts (walled : Walled ctx s x r o (.signal v (.cancel o.id)) fun _ => False) (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) :
    Acts ctx Loose Cls v (.signal v (.cancel o.id) (batchOf v)) s := by
  have always := good.always
  have known := walled.cancels always asked unrun unseeded
  refine Ender.unit (k := .cancel o.id x o) wired asked good known rfl ⟨rfl, rfl, walled.host, .inl rfl, fun _ same => ⟨x, r, same, walled.owned⟩, walled.rooms (fun _ _ => Thing.noConfusion) always, fun h _ _ onto _ _ => ?_, fun key item found hangs => (walled.host.hung key item found hangs).elim⟩
    (fun o' writes outside => walled.unread (fun _ _ => Thing.noConfusion) always fun x inside => outside x ⟨_, rfl, inside⟩) fun t ran => ?_
  · rcases onto with same | ⟨_, _, _, _, same, _⟩
    · exact (Option.some.inj same).symm
    · cases same
  · obtain ⟨tokens, signals, gone⟩ := cancel_queues wired known ran
    refine ⟨cancel_shrinks wired known ran, fun i token found => ?_, fun i one found => ?_, fun y e found ⟨z, ⟨_, same, inside⟩, above⟩ => ?_⟩
    · exact absurd (tokens _ _ found) (by rw [tokenless always unseeded unrun i]; nofun)
    · have := (K5bLanes.erased_back (signals ▸ found)).2; rw [signalless always unseeded unrun i] at this; cases this
    · cases same
      obtain rfl := (walled.region (fun _ _ => Thing.noConfusion) always).mp inside
      obtain rfl := walled.fort.leaf y e ((cancel_shrinks wired known ran).scopes y e found) above
      rw [gone] at found; cases found

/-- **A boundary that waits to complete.** -/
structure Passing_ (ctx : Ctx) (s : State) (v : UnitKey) (b : Occurrence) (flows : List FlowId) (type_ : String) : Prop where
  passer : Passer ctx b type_
  held : Held_ s b (.signal v (passes b flows)) (fun _ => False) (fun _ => False) fun _ => False

theorem home_stands (always : Always ctx s) (held : Held_ s o one owns waits hung) : o.id.scope = o.scope ∧ o.scope ∈ s.scopeMap := by
  have formed := always.rest.formed
  exact ⟨formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, held.record⟩), scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, held.record⟩))⟩

/-- What nothing rests on but its own signal owns nothing. -/
theorem Held_.unowning (held : Held_ s o (.signal key signal) (fun _ => False) waits hung) (always : Always ctx s) (y : ScopeOccurrenceId) (e : ScopeOccurrence) (found : s.scopeMap[y]? = some e) : e.occurrence ≠ some o.id := fun owned =>
  (held.sole (.room y e) ⟨found, unrooted always.rest.formed found owned⟩ (.inl owned)).elim (fun same => nomatch same) id

theorem Passing_.known {flows : List FlowId} {type_ : String} (passing : Passing_ ctx s v b flows type_) (always : Always ctx s) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : (Kind.pass b flows type_).Known ctx v s := by
  have formed := always.rest.formed
  refine ⟨unseeded, passing.passer, ⟨⟨always.rest, passing.held.there, unrun⟩, passing.held.record, fun item inside => ?_, ?_, passing.held.unlooped⟩, (home_stands always passing.held).2, passing.held.unheld, always.untokened passing.held.there⟩
  · obtain ⟨key, found⟩ := mem_itemList.mp inside
    exact ⟨fun at_ => passing.held.waits key item found (formed.distinct.items _ _ found ▸ at_), fun at_ => passing.held.hung key item found at_⟩
  · refine Std.ExtTreeMap.ext_getElem? fun y => ?_
    cases at_ : (s.owners.getD b.id ∅)[y]? with
    | none => simp
    | some _ =>
      obtain ⟨e, found, owned⟩ := (region_iff formed).mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (show ((s.owners.getD b.id ∅)[y]?).isSome = true by rw [at_]; rfl))
      exact (passing.held.unowning always y e found owned).elim

theorem Passing_.keeps {flows : List FlowId} {type_ : String} (passing : Passing_ ctx s key b flows type_) (always : Always ctx s) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.signal key (passes b flows))) : Passing_ ctx t key b flows type_ :=
  ⟨passing.passer, passing.held.keeps always moved unspent (passing.held.guarded (fun _ _ => Thing.noConfusion) moved unspent (by rw [(home_stands always passing.held).1]; exact (home_stands always passing.held).2) (.inl rfl) fun _ _ _ _ no => no.elim) fun _ no => no.elim⟩

/-- **The boundary's own completion.** -/
theorem Passing_.acts {flows : List FlowId} {type_ : String} (passing : Passing_ ctx s v b flows type_) (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    (onward : Lands Cls v (Feature.Flow.queued ctx false flows)) : Acts ctx Loose Cls v (.signal v (passes b flows) (batchOf v)) s := by
  have always := good.always
  have known := passing.known always unrun unseeded
  have bare : ∀ {x}, x ∉ s.owners.getD b.id ∅ := fun {x} inside => by rw [known.start.unowning] at inside; exact Std.ExtTreeMap.not_mem_empty inside
  have only : ∀ {h}, Onto s (.signal v (passes b flows)) h → h = b.id := fun onto => by
    rcases onto with same | ⟨_, _, _, _, same, _⟩
    · exact (Option.some.inj same).symm
    · cases same
  refine Ender.unit (k := .pass b flows type_) wired asked good known rfl ⟨(home_stands always passing.held).1.symm, rfl, passing.held, .inl rfl, fun _ no => no.elim, fun y e there owned => (passing.held.unowning always y e there.1 owned).elim, fun h _ _ onto _ _ => only onto,
    fun key item found hangs => (passing.held.hung key item found hangs).elim⟩ (fun o' writes _ => closer_idles) fun t ran => ?_
  have on_ := passed_on wired known ran
  refine ⟨pass_shrinks wired known ran, fun i token found => ?_, fun i one found => ?_, fun y e found ⟨z, ⟨_, same, inside⟩, above⟩ => ?_⟩
  · rcases on_.back _ _ found with was | ⟨j, flow, inside, is_, _⟩
    · rw [tokenless always unseeded unrun i] at was; cases was
    · obtain rfl : i = j := by rename_i same; exact (UnitKey.tokenUnit_inj.mp same).2
      exact is_ ▸ onward _ _ _ i flow inside
  · have := (K5bLanes.erased_back (on_.signals ▸ found)).2; rw [signalless always unseeded unrun i] at this; cases this
  · cases same; exact (bare inside).elim

/-- **An interrupting firing that waits**: `o` hosts it and owns `x`, `b` is the boundary's reservation. The last six are the model's. -/
structure FiringAt (ctx : Ctx) (s : State) (v : UnitKey) (item : OpenItem) (fired : Fired) (o : Occurrence) (x : ScopeOccurrenceId) (r : ScopeOccurrence) (b : Occurrence) (flows : List FlowId) (type_ : String) : Prop where
  walled : Walled ctx s x r o (.signal v (.fire item.id fired)) (· = item.id)
  held : Held_ s b (.signal v (.fire item.id fired)) (fun _ => False) (· = item.id) fun _ => False
  opened : s.openItems[item.id]? = some item
  named : b.id = item.id.occurrence
  firing : K5bFired.Firing ctx v item fired o.id
  addressed : Addressed UsedAt ctx.program item
  used : UsedAt ctx.program item o.id.element
  passer : Passer ctx b type_
  leads : ∃ owner boundary, ctx.program.boundary? item.element = some (owner, boundary) ∧ boundary.outgoing = flows

namespace FiringAt

variable {item : OpenItem} {fired : Fired} {flows : List FlowId} {type_ : String}

theorem rests (at_ : FiringAt ctx s v item fired o x r b flows type_) : Onto s (.signal v (.fire item.id fired)) o.id := .inr ⟨v, item.id, fired, item, rfl, at_.opened, at_.firing.hangs⟩

/-- Neither its host nor its boundary is another step's. -/
theorem guarded (at_ : FiringAt ctx s key item fired o x r b flows type_) (always : Always ctx s) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.signal key (.fire item.id fired))) :
    ¬ spent (.room x r) ∧ ¬ mine o.id ∧ ¬ mine b.id := by
  obtain ⟨safe, free⟩ := at_.walled.guarded at_.rests always moved unspent
  refine ⟨safe, free, at_.held.guarded (fun _ _ => Thing.noConfusion) moved unspent (by rw [(home_stands always at_.held).1]; exact (home_stands always at_.held).2) (.inl (congrArg some at_.named.symm)) fun k item' h found same hangs th there onto takes => ?_⟩
  subst same
  cases found.symm.trans at_.opened
  obtain rfl := Option.some.inj (hangs.symm.trans at_.firing.hangs)
  exact (at_.walled.host.sole th there onto).elim (fun is_ => unspent (is_ ▸ takes)) fun is_ => safe (is_ ▸ takes)

theorem keeps (at_ : FiringAt ctx s key item fired o x r b flows type_) (always : Always ctx s) (always' : Always ctx t) (moved : Stepped Loose Cls spent mine v σ s t) (unspent : ¬ spent (.signal key (.fire item.id fired))) :
    FiringAt ctx t key item fired o x r b flows type_ := by
  obtain ⟨safe, free, own⟩ := at_.guarded always moved unspent
  have freed : ∀ k, k = item.id → ¬ mine k.occurrence := fun k same => by rw [same, ← at_.named]; exact own
  refine { at_ with walled := at_.walled.keeps at_.rests always always' moved unspent freed, held := at_.held.keeps always moved unspent own fun _ no => no.elim, opened := moved.kept _ _ at_.opened (freed _ rfl) fun k item' h found hangs taken same => ?_ }
  obtain rfl := at_.held.waits k item' found (same.trans at_.named.symm)
  cases found.symm.trans at_.opened
  obtain rfl := Option.some.inj (hangs.symm.trans at_.firing.hangs)
  exact free taken

theorem level (at_ : FiringAt ctx s v item fired o x r b flows type_) (always : Always ctx s) : item.id.occurrence.scope = o.id.scope := by
  have formed := always.rest.formed
  rw [← at_.named, (home_stands always at_.held).1]
  exact hung_scope formed ⟨at_.opened, at_.firing.hangs⟩ (at_.named ▸ at_.held.record)

theorem known (at_ : FiringAt ctx s v item fired o x r b flows type_) (always : Always ctx s) (asked : K5bDue.Asked ctx.program) (unrun : s.transitions.contains v = false) : (Kind.fire item fired o.id).Known ctx v s := by
  have formed := always.rest.formed
  obtain ⟨home, stands⟩ := home_stands always at_.walled.host
  refine ⟨at_.firing, ⟨⟨always.rest, at_.held.there, unrun⟩, at_.opened, alike_self formed (always.runless asked), ?_⟩, ⟨⟨o, at_.walled.host.record⟩, home ▸ stands, fun other hung => ?_, fun other found at_' => (at_.walled.host.waits _ _ found at_').elim⟩, fun y inside e found => ?_, always.untokened at_.held.there⟩
  · unfold Unlooped; rw [← at_.named]; exact at_.held.unlooped
  · have same := at_.walled.host.hung _ _ hung.1 hung.2
    have found := hung.1
    rw [same] at found
    cases found.symm.trans at_.opened
    exact .inl ⟨⟨⟨b, at_.named ▸ at_.held.record⟩, at_.addressed, fun key other found' same' => at_.held.waits key other found' (same'.trans at_.named.symm), fun key other found' hangs => (at_.held.hung key other found' (hangs.trans (congrArg some at_.named.symm))).elim,
      fun y e found' owned => at_.held.unowning always y e found' (owned.trans (congrArg some at_.named.symm))⟩, at_.used⟩
  · obtain rfl := (at_.walled.region (fun _ _ => Thing.noConfusion) always).mp inside
    cases found.symm.trans at_.walled.fort.stands.1; exact at_.walled.interior

theorem heir (at_ : FiringAt ctx s v item fired o x r b flows type_) (always : Always ctx s) : K5bGeneral.Heir ctx item o.id (.cancel o.id x o) o b flows type_ s :=
  ⟨at_.walled.host.record, rfl, .inl ⟨x, rfl, at_.walled.owner (fun _ _ => Thing.noConfusion) always⟩, at_.walled.host.unheld, at_.held.record, at_.named, at_.passer, at_.leads⟩

end FiringAt

end K5bAlways

#print axioms K5bAlways.Walled.keeps
#print axioms K5bAlways.Walled.cancels
#print axioms K5bAlways.Ender.unit
#print axioms K5bAlways.Walled.cancel_acts
#print axioms K5bAlways.Passing_.acts
#print axioms K5bAlways.Passing_.keeps
#print axioms K5bAlways.FiringAt.keeps
#print axioms K5bAlways.FiringAt.known
#print axioms K5bAlways.FiringAt.heir
