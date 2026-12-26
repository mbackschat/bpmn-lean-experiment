module

public import Shifting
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

/-!
# Spike (K5b, fifteenth pilot): what a footprint says a unit leaves alone

A unit whose footprint is told (`Tells`) and which writes no variable writes, beside the cells of its own key, only cells of the occurrence it goes on with, of what
hangs there and of the scope occurrences that one owns. So every occurrence, item, queue entry, scope occurrence and mark elsewhere is as it was: no clause per kind.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers K5bCancels K5bUnit
open K5bAccuracy (Wired)

local instance waitsStilled : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {q : K5bGeneral.Own} {names : ElementId → String → Prop} {program : Program} {e : Effect} {F W : Foot} {c : Cell}

/-- `z` lies in what the unit may end. -/
def Within (q : K5bGeneral.Own) (s : State) (z : ScopeOccurrenceId) : Prop := ∃ x, q.region s x ∧ Above z x

/-- The unit may end the occurrence: its own, one in what it may end, or one that waits for what hangs on its own. -/
def Hit (q : K5bGeneral.Own) (s : State) (id : OccurrenceId) : Prop :=
  q.acts = some id ∨ Within q s id.scope ∨ ∃ (key : ItemKey) (item : OpenItem) (h : OccurrenceId), s.openItems[key]? = some item ∧ q.acts = some h ∧ item.attachedTo = some h ∧ key.occurrence = id

/-- What a calm effect writes, by what lets it. -/
inductive Spoils (names : ElementId → String → Prop) (program : Program) (w : UnitKey) (q : K5bGeneral.Own) (e : Effect) (s : State) (c : Cell) : Prop where
  | own (owns : Owns w c)
  | acted {id} (acts : q.acts = some id) (at_ : Acted id c)
  | attached {host} (at_ : c = .attached host)
  | taken {item occurrence} (takes : Takes names program s e item occurrence) (at_ : Held s item occurrence c)
  | gone {item : OpenItem} (ended : Ended names program s e item) (at_ : c = .item item.id)
  | removed {base} (within : Within q s base) (at_ : Clears base s c)
  | marked {base} (within : Within q s base) (at_ : c = .interrupted base)
  | closing {id x} (acts : q.acts = some id) (region : q.region s x) (at_ : Closed s id x c)

theorem rootless (formed : WellFormed program s) {x : ScopeOccurrenceId} (inside : q.region s x) : ¬ Above State.root x := fun above => by
  obtain ⟨_, id, entry, _, found, owns⟩ := region_stands formed inside
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp (owned_parent formed found owns)
  obtain ⟨front, same⟩ := above
  rw [segments] at same
  simp [State.root] at same

theorem _root_.K5bGeneral.Tells.spoils (told : Tells names program w q e F s) (formed : WellFormed program s) (written : F.writes c) (unscanned : ¬ c.Scan) : Extra q s c ∨ Spoils names program w q e s c := by
  have calm := told.calm
  refine (told.writes c written).imp id fun wrote => ?_
  cases wrote with
  | own owns => exact .own owns
  | binding _ _ _ writes => exact (calm.writes _ writes).elim
  | solely solely _ _ => exact (calm.sole _ solely.sole).elim
  | acted acting at_ => exact .acted (calm.acts _ acting.acts) at_
  | unhosted _ at_ => exact .attached at_
  | opened => exact (unscanned trivial).elim
  | stood => exact (unscanned trivial).elim
  | holding => exact (unscanned trivial).elim
  | taken takes _ at_ => exact .taken takes at_
  | gone ended at_ => exact .gone ended at_
  | closed => exact (unscanned trivial).elim
  | removed reaches _ _ _ at_ => obtain ⟨x, inside, above⟩ := calm.reaches reaches; exact .removed ⟨x, inside, above⟩ at_
  | recorded wakened _ =>
    rcases wakened.written with ⟨_, _, _, writes⟩ | first
    · exact (calm.writes _ writes).elim
    · exact (calm.sole _ first.sole).elim
  | rescanned => exact (unscanned trivial).elim
  | marked reaches _ _ at_ => obtain ⟨x, inside, above⟩ := calm.reaches reaches; exact .marked ⟨x, inside, above⟩ at_
  | closing closing at_ =>
    obtain ⟨entry, found, owns⟩ := closing.owned
    exact .closing (calm.acts _ closing.acts) (region_of formed (calm.acts _ closing.acts) found owns) at_
  | counting counting _ => exact (calm.sole _ counting.sole).elim
  | ended removes all _ _ _ =>
    obtain ⟨x, inside, lies⟩ := calm.removes _ removes
    have stands : State.root ∈ s.scopeMap := by
      obtain ⟨r, member, named⟩ := List.mem_map.mp formed.rooted.1
      obtain ⟨k, there⟩ := mem_scopeList.mp member
      rw [← formed.distinct.scopesKeyed _ _ there, named] at there
      exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl)
    exact (rootless formed inside (lies ⟨State.root, ⟨""⟩⟩ (all _ stands))).elim

/-- What a calm unit ends hangs on the occurrence it goes on with, or waits for it. -/
theorem Spends.hit (told : Tells names program w q e F s) {item : OpenItem} (stands : s.openItems[item.id]? = some item) (spends : Spends names program e item) : Hit q s item.id.occurrence := by
  have hung : e.acts (item.attachedTo.getD item.id.occurrence) → Hit q s item.id.occurrence := fun acts => by
    have acts := told.calm.acts _ acts
    cases at_ : item.attachedTo with
    | none => rw [at_] at acts; exact .inl acts
    | some h => rw [at_] at acts; exact .inr (.inr ⟨_, item, h, stands, acts, at_, rfl⟩)
  cases spends with
  | takes _ uses => exact (told.calm.uses _ uses).elim
  | ends _ ends _ _ => exact (told.calm.ends _ ends).elim
  | resumes _ _ acts => exact hung acts
  | hung attached _ _ _ acts => exact hung (by rw [attached]; exact acts)

section
variable (told : Tells names program w q e F s) (formed : WellFormed program s) (untabled : Untabled w s)
include told formed

theorem _root_.K5bGeneral.Tells.token {k : UnitKey} (written : F.writes (.token k)) (other : k ≠ w) (new : ∀ i, k ≠ w.tokenUnit i) : ∃ token, s.queuedTokens[k]? = some token ∧ Within q s token.busyScope := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns with
      | taken => exact (other rfl).elim
      | token i => exact (new i rfl).elim
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed within at_ => cases at_ with
      | token inside found => obtain ⟨x, region, above⟩ := within; exact ⟨_, found, x, region, List.IsSuffix.trans above (atOrBelow_suffix.mp inside)⟩
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

theorem _root_.K5bGeneral.Tells.signal {k : UnitKey} (written : F.writes (.signal k)) (other : k ≠ w) (new : ∀ i, k ≠ w.signalUnit i) : False := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns with
      | taking => exact (other rfl).elim
      | signal i => exact (new i rfl).elim
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed _ at_ => cases at_
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

theorem _root_.K5bGeneral.Tells.transition {k : UnitKey} (written : F.writes (.transition k)) : k = w := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns; rfl
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed _ at_ => cases at_
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

theorem _root_.K5bGeneral.Tells.status : ¬ F.writes .status := fun written => by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed _ at_ => cases at_
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

include untabled

theorem _root_.K5bGeneral.Tells.scope {z : ScopeOccurrenceId} (written : F.writes (.scope z)) (stands : z ∈ s.scopeMap) : Within q s z := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns with | scope own => exact (K5bPlain.unentered formed untabled stands ⟨_, _, _, rfl, own⟩).elim
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed within at_ => cases at_ with
      | scope inside found => obtain ⟨x, region, above⟩ := within; exact ⟨x, region, List.IsSuffix.trans above (above_of_below inside)⟩
    | marked _ at_ => cases at_
    | closing _ region at_ => cases at_; exact ⟨_, region, List.suffix_refl _⟩

theorem _root_.K5bGeneral.Tells.record {id : OccurrenceId} {o : Occurrence} (written : F.writes (.record id)) (stands : s.occurrenceMap[id]? = some o) : Hit q s id := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ acts _ gone => cases gone; exact .inl acts
    | departed _ acts _ _ departed => cases departed with | gone gone => cases gone; exact .inl acts
  · cases spoils with
    | own owns => cases owns with | record own => exact (record_untabled formed untabled stands own).elim
    | acted acts at_ => cases at_; exact .inl acts
    | attached at_ => cases at_
    | taken takes at_ => cases at_; exact Spends.hit told takes.stands takes.spends
    | gone _ at_ => cases at_
    | removed within at_ => cases at_ with
      | record inside found => obtain ⟨x, region, above⟩ := within; exact .inr (.inl ⟨x, region, List.IsSuffix.trans above (atOrBelow_suffix.mp inside)⟩)
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

theorem _root_.K5bGeneral.Tells.parked {id : OccurrenceId} (written : F.writes (.parked id)) (old : ¬ Of w id.ordinal) : Within q s id.scope := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns with | parked own => exact (old own).elim
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed within at_ => cases at_ with
      | parked inside found => obtain ⟨x, region, above⟩ := within; exact ⟨x, region, List.IsSuffix.trans above (atOrBelow_suffix.mp inside)⟩
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

theorem _root_.K5bGeneral.Tells.item {key : ItemKey} {item : OpenItem} (written : F.writes (.item key)) (stands : s.openItems[key]? = some item) : Hit q s key.occurrence := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns with | item own => exact (K5bCarried.item_old formed untabled stands own).elim
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken takes at_ => cases at_; exact Spends.hit told takes.stands takes.spends
    | gone ended at_ => cases at_; exact Spends.hit told ended.stands ended.spends
    | removed within at_ => cases at_ with
      | item inside found => obtain ⟨x, region, above⟩ := within; exact .inr (.inl ⟨x, region, List.IsSuffix.trans above (atOrBelow_suffix.mp inside)⟩)
    | marked _ at_ => cases at_
    | closing _ _ at_ => cases at_

theorem _root_.K5bGeneral.Tells.interrupted {z : ScopeOccurrenceId} (written : F.writes (.interrupted z)) (stands : z ∈ s.scopeMap) : Within q s z := by
  rcases told.spoils formed written (fun h => h) with extra | spoils
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
  · cases spoils with
    | own owns => cases owns with | interrupted own => exact (K5bPlain.unentered formed untabled stands ⟨_, _, _, rfl, own⟩).elim
    | acted _ at_ => cases at_
    | attached at_ => cases at_
    | taken _ at_ => cases at_
    | gone _ at_ => cases at_
    | removed within at_ => cases at_ with
      | interrupted inside found => obtain ⟨x, region, above⟩ := within; exact ⟨x, region, List.IsSuffix.trans above (above_of_below inside)⟩
    | marked within at_ => cases at_; exact within
    | closing _ region at_ => cases at_; exact ⟨_, region, List.suffix_refl _⟩
end

end K5bAlways

#print axioms K5bGeneral.Tells.record
#print axioms K5bGeneral.Tells.item
