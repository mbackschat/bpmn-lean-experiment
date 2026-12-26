module

public import Drained
public import Claiming
import all Accounts
import all Acting
import all Allots
import all Alone
import all Always
import all Arrived
import all Arriving
import all Bared
import all Batch
import all Begins
import all Begun
import all Besieging
import all Born
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
import all Claiming
import all Closers
import all Closes
import all Counts
import all Crosses
import all Crossing
import all Drained
import all Due
import all Enters
import all EqualBegin
import all EqualBound
import all EqualCompact
import all EqualEffect
import all EqualHook
import all EqualLeave
import all EqualNames
import all EqualScan
import all EqualSettled
import all EqualTask
import all EqualWrite
import all Exchange
import all Exits
import all Family
import all Fired
import all Fires
import all Forced
import all Fork
import all Framing
import all Freely
import all Growing
import all Guarded
import all Heirs
import all Homing
import all Hosted
import all Hosts
import all Inner
import all Interrupting
import all Jobs
import all Joining
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Work
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.ParkedOrder
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Leads
import all Leaves
import all Leaving
import all Lineage
import all Lines
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Neighbours
import all Opens
import all Own
import all Owned
import all Pair
import all Parking
import all Parks
import all Passages
import all Passers
import all Passes
import all Paths
import all Placing
import all Queued
import all Raised
import all Removes
import all Removing
import all Scoped
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Squares
import all Stages
import all Standing
import all Stilled
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Tallied
import all Tells
import all Tended
import all Throughs
import all Thrown
import all Ties
import all Twins
import all Tying
import all Unit
import all Withdrawing
import all Works
import all Writes
@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (conditionReads)
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways

local instance waitsTold : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {z x : ScopeOccurrenceId} {names : ElementId → String → Prop} {program : Program} {own : Own} {e : Effect} {F : Foot} {id : OccurrenceId}

/-! ## What a unit that tells its footprint holds -/

/-- The occurrence it goes on with, what hangs on that, and all in the scope occurrences that occurrence owns. -/
def Goes_ (own : Own) (s : State) (id : OccurrenceId) : Prop :=
  own.acts = some id ∨ (∃ (h : OccurrenceId) (key : ItemKey) (item : OpenItem), own.acts = some h ∧ s.openItems[key]? = some item ∧ item.attachedTo = some h ∧ key.occurrence = id) ∨ ∃ x, own.region s x ∧ Above id.scope x

def holding (own : Own) (s : State) (v : UnitKey) : Hold := ⟨Goes_ own s, fun _ => False, own.region s, (· = v)⟩

/-- What hangs on an occurrence waits on its level. -/
theorem item_level (formed : WellFormed program s) {key : ItemKey} {item : OpenItem} (found : s.openItems[key]? = some item) {h : OccurrenceId} (on_ : item.attachedTo = some h) : key.occurrence.scope = h.scope := by
  have named := formed.distinct.items _ _ found
  have member := mem_itemList.mpr ⟨_, found⟩
  obtain ⟨o, inside, is_, _, at_⟩ := formed.owned.attachments _ member _ on_
  obtain ⟨o', inside', is', _, at'⟩ := formed.owned.itemOccurrences _ member
  rw [← named, ← is', ← is_, formed.owned.occurrenceKeys _ inside', formed.owned.occurrenceKeys _ inside, at', at_]

theorem standing_in (formed : WellFormed program s) {y : ScopeOccurrenceId} (stands : y ∈ standingKeys s) : y ∈ s.scopeMap := by
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp stands
  rw [scopes_eq] at inside
  obtain ⟨k, found⟩ := mem_scopeList.mp inside
  rw [formed.distinct.scopesKeyed _ _ found]
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

section
variable (a : Tells names program v own e F s) (formed : WellFormed program s)
include a formed

theorem spent_goes {item : OpenItem} (stands : s.openItems[item.id]? = some item) (spends : Spends names program e item) : Goes_ own s item.id.occurrence ∧ ∀ h, item.attachedTo = some h → own.acts = some h := by
  have acts : e.acts (item.attachedTo.getD item.id.occurrence) := by
    cases spends with
    | takes _ uses => exact absurd uses (a.calm.uses _)
    | ends _ ends => exact absurd ends (a.calm.ends _)
    | resumes _ _ acts => exact acts
    | hung on_ _ _ _ acts => rw [on_]; exact acts
  have acts := a.calm.acts _ acts
  cases on_ : item.attachedTo with
  | none => rw [on_] at acts; exact ⟨.inl acts, fun _ no => nomatch no⟩
  | some h => rw [on_] at acts; exact ⟨.inr (.inl ⟨h, _, item, acts, stands, on_, rfl⟩), fun h' same => by cases same; exact acts⟩

omit formed in
theorem reached {base : ScopeOccurrenceId} (reaches : Reaches program s e base) {y : ScopeOccurrenceId} (inside : State.atOrBelow base y = true) : ∃ x, own.region s x ∧ Above y x := by
  obtain ⟨x, region, above⟩ := a.calm.reaches reaches
  exact ⟨x, region, List.IsSuffix.trans above (above_of inside)⟩

/-- An occurrence it owns a scope occurrence of. -/
theorem owner_goes {y : ScopeOccurrenceId} {entry : ScopeOccurrence} (found : s.scopeMap[y]? = some entry) (owns : entry.occurrence = some id) (region : own.region s x) (above : Above y x) : Goes_ own s id := by
  obtain ⟨_, owner, entry', acts, found', owns'⟩ := region_stands formed region
  rcases above_or_eq above (owned_parent formed found owns) with inside | same
  · exact .inr (.inr ⟨x, region, inside⟩)
  · subst same; rw [found] at found'; cases found'; rw [owns] at owns'; cases owns'; exact .inl acts

theorem record_goes (written : F.writes (.record id)) : Of v id.ordinal ∨ Goes_ own s id := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ acts _ gone => cases gone; exact .inr (.inl acts)
    | departed _ acts _ _ gone => cases gone with | gone gone => cases gone; exact .inr (.inl acts)
  · cases wrote with
    | own owns => cases owns; exact .inl ‹_›
    | acted acting acted => cases acted; exact .inr (.inl (a.calm.acts _ acting.acts))
    | taken takes _ held => cases held; exact .inr (spent_goes a formed takes.stands takes.spends).1
    | removed reaches _ _ _ clears => cases clears with | record inside _ => exact .inr (.inr (.inr (reached a reaches inside)))
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | solely sole => exact absurd sole.1 (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

theorem scope_goes (written : F.writes (.scope z)) : (∃ (parent : ScopeOccurrenceId) (element : ElementId) (issue : Issue), z = parent.child element issue ∧ Of v issue) ∨ ∃ x, own.region s x ∧ Above z x := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; exact .inl ⟨_, _, _, rfl, ‹_›⟩
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed reaches _ _ _ clears => cases clears with | scope inside _ => exact .inr (reached a reaches (atOrBelow_below inside))
    | closing closing closed =>
      cases closed
      obtain ⟨entry, found, owns⟩ := closing.owned
      exact .inr ⟨_, region_of formed (a.calm.acts _ closing.acts) found owns, List.suffix_rfl⟩
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

theorem parked_goes (written : F.writes (.parked id)) : Of v id.ordinal ∨ Goes_ own s id := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; exact .inl ‹_›
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed reaches _ _ _ clears => cases clears with | parked inside _ => exact .inr (.inr (.inr (reached a reaches inside)))
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

theorem held_goes (written : F.writes (.held id)) : Of v id.ordinal ∨ Goes_ own s id := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; exact .inl ‹_›
    | acted acting acted => cases acted; exact .inr (.inl (a.calm.acts _ acting.acts))
    | taken _ _ held => cases held
    | removed reaches _ _ _ clears => cases clears with | held inside _ => exact .inr (.inr (.inr (reached a reaches inside)))
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

theorem loop_goes (written : F.writes (.body id)) : Of v id.ordinal ∨ Goes_ own s id := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; exact .inl ‹_›
    | acted acting acted => cases acted; exact .inr (.inl (a.calm.acts _ acting.acts))
    | taken takes _ held => cases held; exact .inr (spent_goes a formed takes.stands takes.spends).1
    | removed reaches _ _ _ clears =>
      cases clears with
      | body inside found =>
        obtain ⟨x, region, above⟩ := reached a reaches inside
        obtain ⟨stands, all⟩ := formed.covered.bodies _ _ found
        obtain ⟨entry, there⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (standing_in formed stands))
        have owns := (all entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, there⟩) (formed.distinct.scopesKeyed _ _ there)).2
        exact .inr (owner_goes a formed there owns region above)
    | closing closing closed => cases closed; exact .inr (.inl (a.calm.acts _ closing.acts))
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

theorem mark_goes (written : F.writes (.interrupted z)) : (∃ (parent : ScopeOccurrenceId) (element : ElementId) (issue : Issue), z = parent.child element issue ∧ Of v issue) ∨ ∃ x, own.region s x ∧ Above z x := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; exact .inl ⟨_, _, _, rfl, ‹_›⟩
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed reaches _ _ _ clears => cases clears with | interrupted inside _ => exact .inr (reached a reaches (atOrBelow_below inside))
    | marked reaches _ _ same => cases same; exact .inr (reached a reaches self_within)
    | closing closing closed =>
      cases closed
      obtain ⟨entry, found, owns⟩ := closing.owned
      exact .inr ⟨_, region_of formed (a.calm.acts _ closing.acts) found owns, List.suffix_rfl⟩
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

theorem item_goes {key : ItemKey} (written : F.writes (.item key)) : Of v key.ordinal ∨ ∃ item, s.openItems[key]? = some item ∧ Goes_ own s key.occurrence ∧ ∀ h, item.attachedTo = some h → Goes_ own s h := by
  have named : ∀ {item : OpenItem}, s.openItems[item.id]? = some item → Spends names program e item → ∃ it, s.openItems[item.id]? = some it ∧ Goes_ own s item.id.occurrence ∧ ∀ h, it.attachedTo = some h → Goes_ own s h :=
    fun stands spends => ⟨_, stands, (spent_goes a formed stands spends).1, fun h on_ => .inl ((spent_goes a formed stands spends).2 h on_)⟩
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; exact .inl ‹_›
    | acted _ acted => cases acted
    | taken takes _ held => cases held; exact .inr (named takes.stands takes.spends)
    | gone ended same => cases same; exact .inr (named ended.stands ended.spends)
    | removed reaches _ _ _ clears =>
      cases clears with
      | item inside found =>
        obtain ⟨x, region, above⟩ := reached a reaches inside
        refine .inr ⟨_, found, .inr (.inr ⟨x, region, above⟩), fun h on_ => .inr (.inr ⟨x, region, ?_⟩)⟩
        rw [← item_level formed found on_]; exact above
    | recorded wakened =>
      rcases wakened.written with ⟨_, _, _, writes⟩ | first
      · exact absurd writes (a.calm.writes _)
      · exact absurd first.sole (a.calm.sole _)
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

omit formed in
theorem token_goes {k : UnitKey} (written : F.writes (.token k)) : (k = v ∨ ∃ i, k = v.tokenUnit i) ∨ ∃ token x, s.queuedTokens[k]? = some token ∧ own.region s x ∧ Above token.busyScope x := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns with
      | taken => exact .inl (.inl rfl)
      | token i => exact .inl (.inr ⟨i, rfl⟩)
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed reaches _ _ _ clears => cases clears with | token inside found => exact .inr (by obtain ⟨x, region, above⟩ := reached a reaches inside; exact ⟨_, x, found, region, above⟩)
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

omit formed in
theorem signal_goes {k : UnitKey} (written : F.writes (.signal k)) : k = v ∨ ∃ i, k = v.signalUnit i := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns with
      | taking => exact .inl rfl
      | signal i => exact .inr ⟨i, rfl⟩
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed _ _ _ _ clears => cases clears
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all

omit formed in
theorem ran_goes {k : UnitKey} (written : F.writes (.transition k)) : k = v := by
  rcases a.writes _ written with extra | wrote
  · cases extra with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ gone => cases gone with | gone gone => cases gone
  · cases wrote with
    | own owns => cases owns; rfl
    | acted _ acted => cases acted
    | taken _ _ held => cases held
    | removed _ _ _ _ clears => cases clears
    | closing _ closed => cases closed
    | counting counting => exact absurd counting.sole (a.calm.sole _)
    | ended _ _ _ _ final => cases final
    | _ => simp_all
end

/-! ## The one sentence, from the footprint -/

/-- **What a queued unit takes and leaves in the queue**: the one thing a footprint does not say. -/
structure Asks (own : Own) (v : UnitKey) (s t : State) : Prop where
  takes : ∀ signal, s.queuedSignals[v]? = some signal → (∀ id, K5bAlways.names signal = some id → Goes_ own s id) ∧ ∀ z, home signal = some z → (holding own s v).Reaches s own.home z
  leaves : ∀ (k : UnitKey) signal, t.queuedSignals[k]? = some signal → s.queuedSignals[k]? = some signal ∨
    (∀ id, K5bAlways.names signal = some id → Goes_ own s id ∨ s.occurrenceMap[id]? = none ∧ (holding own s v).Reaches s own.home id.scope) ∧ ∀ z, home signal = some z → (holding own s v).Reaches s own.home z

theorem reach_goes (goes : Goes_ own s id) : (holding own s v).Reaches s own.home id.scope := .inr (.inl ⟨id, goes, fun _ _ above => above⟩)

theorem reach_mine (lies : Lies own s z) : (holding own s v).Reaches s own.home z := .inl lies

/-- A unit that ran: what it told, what it added, and that it left alone what it did not tell. -/
structure Told_ (ctx : Ctx) (own : Own) (v : UnitKey) (e : Effect) (W : Foot) (s t : State) : Prop where
  whole : Whole ctx s
  rest : Rested ctx.program s
  whole' : Whole ctx t
  tells : Tells (conditionReads ctx) ctx.program v own e W s
  /-- The occurrence it goes on with lies where it works (`Known.seat`). -/
  seat : ∀ id, own.acts = some id → id.scope = own.home
  adds : Adds own s t
  asks : Asks own v s t
  still : ∀ c : Cell, ¬ W.writes c → c.Agree s t

namespace Told_
variable {W : Foot} (a : Told_ ctx own v e W s t)
include a

theorem formed : WellFormed ctx.program s := a.whole.mixed.placed.1
theorem formed' : WellFormed ctx.program t := a.whole'.mixed.placed.1
theorem untabled : Untabled v s := untabled_of a.formed (Kind.idle_of a.rest) a.tells.unrun a.tells.unseeded

theorem dead {k : UnitKey} (hung : K5bDue.Hung s k) (step) (same : k = v.push step) : False :=
  (hung v step same).elim (fun ran => by have := a.tells.unrun; rw [this] at ran; cases ran) a.tells.unseeded

theorem wrote {c : Cell} (no : ¬ c.Agree s t) : W.writes c := Classical.byContradiction fun un => no (a.still _ un)

/-- An occurrence the unit goes on with, or a new one near where it works. -/
theorem occ {f : Fact} (names_ : ∀ id', f.Names id' → id' = id) (self_ : f.self = none) (place_ : f.place = some id.scope) (key_ : f.key = none) (one : Of v id.ordinal ∨ Goes_ own s id) (two : Of v id.ordinal → Lies own s id.scope) : Says (holding own s v) v own.home s f := by
  have near : (holding own s v).Reaches s own.home id.scope := one.elim (fun of => reach_mine (two of)) reach_goes
  refine ⟨fun _ same => names_ _ same ▸ one.elim (fun of => .inr ⟨K5bCarried.of_new a.formed a.untabled of, near⟩) .inl, fun _ no => ?_, fun z at_ => ?_, fun _ no => ?_⟩
  · rw [self_] at no; cases no
  · rw [place_] at at_; cases at_; exact near
  · rw [key_] at no; cases no

theorem unissued {id : OccurrenceId} (issued : Kernel.Laws.State.OccurrenceIssued s id) : ¬ Of v id.ordinal := fun ⟨index, same⟩ => by
  have := issued.2.2.2 v index same
  rw [a.untabled index] at this; cases this

theorem token {k : UnitKey} {one : Token} (changed : ¬ ((Fact.token k one).In s ↔ (Fact.token k one).In t)) : Says (holding own s v) v own.home s (.token k one) := by
  have written := a.wrote (c := .token k) fun same => changed (by simp only [Fact.In]; rw [show t.queuedTokens[k]? = s.queuedTokens[k]? from same])
  by_cases here : s.queuedTokens[k]? = some one
  · rcases token_goes a.tells written with key | ⟨token, x, found, region, above⟩
    · refine ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun z at_ => ?_, fun k' same => by cases same; exact .inl (below_child (key.imp id fun ⟨i, same⟩ => ⟨i, .inl same⟩))⟩
      cases at_
      rcases key with rfl | ⟨i, rfl⟩
      · exact .inl fun _ _ above => a.tells.seat one here ▸ above
      · exact (a.dead (a.whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl))) _ rfl).elim
    · rw [here] at found; cases found
      exact ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun z at_ => by cases at_; exact .inr (.inr ⟨x, region, above⟩), fun k' same => by cases same; exact .inr (.inl ⟨.token k one, _, x, here, rfl, rfl, region, above⟩)⟩
  · have there : t.queuedTokens[k]? = some one := Classical.byContradiction fun no => changed ⟨fun yes => (here yes).elim, fun yes => (no yes).elim⟩
    refine ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun z at_ => by cases at_; exact reach_mine ((a.adds.tokens k one there).resolve_left here), fun k' same => ?_⟩
    cases same
    rcases token_goes a.tells written with key | ⟨token, x, found, region, above⟩
    · exact .inl (below_child (key.imp id fun ⟨i, same⟩ => ⟨i, .inl same⟩))
    · exact .inr (.inl ⟨.token k token, _, x, found, rfl, rfl, region, above⟩)

theorem signal {k : UnitKey} {one : Signal} (changed : ¬ ((Fact.signal k one).In s ↔ (Fact.signal k one).In t)) : Says (holding own s v) v own.home s (.signal k one) := by
  have written := a.wrote (c := .signal k) fun same => changed (by simp only [Fact.In]; rw [show t.queuedSignals[k]? = s.queuedSignals[k]? from same])
  have key := signal_goes a.tells written
  have keyed : ∀ k', (Fact.signal k one).key = some k' → (k' = v ∨ ∃ i, k' = v.tokenUnit i ∨ k' = v.signalUnit i) := fun k' same => by cases same; exact key.imp id fun ⟨i, same⟩ => ⟨i, .inr same⟩
  by_cases here : s.queuedSignals[k]? = some one
  · rcases key with rfl | ⟨i, rfl⟩
    · exact ⟨fun id named => .inl ((a.asks.takes one here).1 id named), fun _ no => (nomatch no), (a.asks.takes one here).2, fun k' same => .inl (below_child (keyed k' same))⟩
    · exact (a.dead (a.whole.mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl))) _ rfl).elim
  · have there : t.queuedSignals[k]? = some one := Classical.byContradiction fun no => changed ⟨fun yes => (here yes).elim, fun yes => (no yes).elim⟩
    exact ⟨((a.asks.leaves k one there).resolve_left here).1, fun _ no => (nomatch no), ((a.asks.leaves k one there).resolve_left here).2, fun k' same => .inl (below_child (keyed k' same))⟩

theorem ran {k : UnitKey} (changed : ¬ ((Fact.ran k).In s ↔ (Fact.ran k).In t)) : Says (holding own s v) v own.home s (.ran k) := by
  have written := a.wrote (c := .transition k) fun same => changed (by simp only [Fact.In]; rw [show t.transitions[k]? = s.transitions[k]? from same])
  exact ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun _ no => (nomatch no), fun k' same => by cases same; exact .inl (below_child (.inl (ran_goes a.tells written)))⟩

theorem record {id : OccurrenceId} {o : Occurrence} (changed : ¬ ((Fact.record id o).In s ↔ (Fact.record id o).In t)) : Says (holding own s v) v own.home s (.record id o) := by
  have written := a.wrote (c := .record id) fun same => changed (by simp only [Fact.In]; rw [show t.occurrenceMap[id]? = s.occurrenceMap[id]? from same])
  refine a.occ (fun _ same => same.symm) rfl rfl rfl (record_goes a.tells a.formed written) fun of => ?_
  have none_ := K5bCarried.of_new a.formed a.untabled of
  have there : t.occurrenceMap[id]? = some o := Classical.byContradiction fun no => changed ⟨fun yes => (nomatch none_.symm.trans yes), fun yes => (no yes).elim⟩
  exact (a.adds.records id o there).resolve_left fun ⟨_, was⟩ => nomatch none_.symm.trans was

theorem parked {id : OccurrenceId} {flow : FlowId} (changed : ¬ ((Fact.parked id flow).In s ↔ (Fact.parked id flow).In t)) : Says (holding own s v) v own.home s (.parked id flow) := by
  have written := a.wrote (c := .parked id) fun same => changed (by simp only [Fact.In]; rw [show t.slots.parkedMap[id]? = s.slots.parkedMap[id]? from same])
  refine a.occ (fun _ same => same.symm) rfl rfl rfl (parked_goes a.tells a.formed written) fun of => ?_
  have none_ : ∀ flow, s.slots.parkedMap[id]? ≠ some flow := fun flow found => a.unissued (a.formed.settled.parked ⟨id, flow⟩ (mem_parkedList.mpr found)).1 of
  have there : t.slots.parkedMap[id]? = some flow := Classical.byContradiction fun no => changed ⟨fun yes => (none_ _ yes).elim, fun yes => (no yes).elim⟩
  exact (a.adds.parked id flow there).resolve_left fun ⟨_, was⟩ => none_ _ was

theorem held {id : OccurrenceId} {r : HeldEntry} (changed : ¬ ((Fact.held id r).In s ↔ (Fact.held id r).In t)) : Says (holding own s v) v own.home s (.held id r) := by
  have written := a.wrote (c := .held id) fun same => changed (by simp only [Fact.In]; rw [show t.slots.heldMap[id]? = s.slots.heldMap[id]? from same])
  refine a.occ (fun _ same => same.symm) rfl rfl rfl (held_goes a.tells a.formed written) fun of => ?_
  have none_ : ∀ r, s.slots.heldMap[id]? ≠ some r := fun r found => a.unissued (a.formed.covered.held _ _ found).2.2 of
  have there : t.slots.heldMap[id]? = some r := Classical.byContradiction fun no => changed ⟨fun yes => (none_ _ yes).elim, fun yes => (no yes).elim⟩
  exact ((a.adds.held id r there).resolve_left fun ⟨_, was⟩ => none_ _ was).1

theorem loop {id : OccurrenceId} (changed : ¬ ((Fact.loop id).In s ↔ (Fact.loop id).In t)) : Says (holding own s v) v own.home s (.loop id) := by
  have written := a.wrote (c := .body id) fun same => changed (by simp only [Fact.In]; rw [show t.slots.multiInstanceMap[id]? = s.slots.multiInstanceMap[id]? from same])
  refine a.occ (fun _ same => same.symm) rfl rfl rfl (loop_goes a.tells a.formed written) fun of => ?_
  have none_ : ∀ r, s.slots.multiInstanceMap[id]? ≠ some r := fun r found => a.unissued (a.formed.settled.bodies (r.asRun id) (mem_multiInstanceList.mpr found)).1 of
  have there : t.slots.multiInstanceMap[id]? ≠ none := fun no => changed ⟨fun yes => (Option.ne_none_iff_exists'.mp yes).elim fun _ found => (none_ _ found).elim, fun yes => (yes no).elim⟩
  obtain ⟨r, found⟩ := Option.ne_none_iff_exists'.mp there
  have lies := ((a.adds.bodies id r found).resolve_left fun ⟨_, was, _⟩ => none_ _ was).1
  -- its scope occurrence stands in the loop's own
  obtain ⟨stands, all⟩ := a.formed'.covered.bodies _ _ found
  obtain ⟨entry, there'⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (standing_in a.formed' stands))
  have parent := owned_parent a.formed' there' (all entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, there'⟩) (a.formed'.distinct.scopesKeyed _ _ there')).2
  exact fun y in_ above => lies y in_ (List.IsSuffix.trans above (K5bCounts.above_of_parent parent))

theorem unplaced {z : ScopeOccurrenceId} (new : ∃ (parent : ScopeOccurrenceId) (element : ElementId) (issue : Issue), z = parent.child element issue ∧ Of v issue) : z ∉ s.scopeMap := fun stands => by
  obtain ⟨_, _, _, rfl, of⟩ := new
  exact above_untabled a.formed a.untabled stands List.suffix_rfl of

/-- A scope occurrence that is new was made by the unit: it does not work inside what it ends. -/
theorem made {z : ScopeOccurrenceId} (stands : z ∈ t.scopeMap) : z ∈ s.scopeMap ∨ Made v z := by
  by_cases stood : z ∈ s.scopeMap
  · exact .inl stood
  obtain ⟨r, there⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  have none_ : s.scopeMap[z]? ≠ some r := fun found => stood (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
  rcases scope_goes a.tells a.formed (a.wrote (c := .scope z) fun same => none_ ((show t.scopeMap[z]? = s.scopeMap[z]? from same).symm.trans there)) with ⟨parent, e, _, same, i, is⟩ | ⟨x, inside, above⟩
  · exact .inr ⟨parent, e, v, i, is ▸ same, .refl _⟩
  · obtain ⟨stands', id, e, acts, found, owns⟩ := region_stands a.formed inside
    have near := (((a.adds.scopes z r there).resolve_left none_).1 x stands' above).length_le
    obtain ⟨_, longer⟩ := ScopeOccurrenceId.parent?_eq_some.mp (a.seat id acts ▸ owned_parent a.formed found owns)
    rw [longer, List.length_cons] at near
    omega

theorem room {z : ScopeOccurrenceId} {r : ScopeOccurrence} (changed : ¬ ((Fact.room z r).In s ↔ (Fact.room z r).In t)) : Says (holding own s v) v own.home s (.room z r) := by
  have written := a.wrote (c := .scope z) fun same => changed (by simp only [Fact.In]; rw [show t.scopeMap[z]? = s.scopeMap[z]? from same])
  have which := scope_goes a.tells a.formed written
  have named : ∀ id, r.occurrence = some id → Goes_ own s id ∨ s.occurrenceMap[id]? = none ∧ (holding own s v).Reaches s own.home id.scope := fun id owns => by
    by_cases here : s.scopeMap[z]? = some r
    · obtain ⟨x, region, above⟩ := which.resolve_left fun new => a.unplaced new (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl))
      exact .inl (owner_goes a.tells a.formed here owns region above)
    · have there : t.scopeMap[z]? = some r := Classical.byContradiction fun no => changed ⟨fun yes => (here yes).elim, fun yes => (no yes).elim⟩
      obtain ⟨lies, mine⟩ := (a.adds.scopes z r there).resolve_left here
      exact (mine id owns).elim (fun new => .inr ⟨new, reach_mine fun y in_ above => lies y in_ (List.IsSuffix.trans above (K5bCounts.above_of_parent (owned_parent a.formed' there owns)))⟩) fun acts => .inl (.inl acts)
  have placed : (holding own s v).Reaches s own.home z := by
    by_cases here : s.scopeMap[z]? = some r
    · obtain ⟨x, region, above⟩ := which.resolve_left fun new => a.unplaced new (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl))
      exact .inr (.inr ⟨x, region, above⟩)
    · have there : t.scopeMap[z]? = some r := Classical.byContradiction fun no => changed ⟨fun yes => (here yes).elim, fun yes => (no yes).elim⟩
      exact reach_mine ((a.adds.scopes z r there).resolve_left here).1
  exact ⟨named, fun z' same => by cases same; exact which.imp a.unplaced id, fun z' same => by cases same; exact placed, fun _ no => (nomatch no)⟩

theorem mark {z : ScopeOccurrenceId} (changed : ¬ ((Fact.mark z).In s ↔ (Fact.mark z).In t)) : Says (holding own s v) v own.home s (.mark z) := by
  have written := a.wrote (c := .interrupted z) fun same => changed (by simp only [Fact.In]; rw [show t.interrupted[z]? = s.interrupted[z]? from same])
  have which := mark_goes a.tells a.formed written
  exact ⟨fun _ no => no.elim, fun z' same => by cases same; exact which.imp a.unplaced id, fun _ no => (nomatch no), fun _ no => (nomatch no)⟩

theorem item {key : ItemKey} {item : OpenItem} (changed : ¬ ((Fact.item key item).In s ↔ (Fact.item key item).In t)) : Says (holding own s v) v own.home s (.item key item) := by
  have written := a.wrote (c := .item key) fun same => changed (by simp only [Fact.In]; rw [show t.openItems[key]? = s.openItems[key]? from same])
  have which := item_goes a.tells a.formed written
  have old : ∀ {it : OpenItem}, s.openItems[key]? = some it → Goes_ own s key.occurrence ∧ ∀ h, it.attachedTo = some h → Goes_ own s h := fun {it} found => by
    obtain ⟨it', found', goes, on_⟩ := which.resolve_left (K5bCarried.item_old a.formed a.untabled found)
    rw [found] at found'; cases found'; exact ⟨goes, on_⟩
  have all : (∀ id, (Fact.item key item).Names id → Goes_ own s id ∨ s.occurrenceMap[id]? = none ∧ (holding own s v).Reaches s own.home id.scope) ∧ (holding own s v).Reaches s own.home key.occurrence.scope := by
    by_cases here : s.openItems[key]? = some item
    · exact ⟨fun id named => .inl (named.elim (fun same => same ▸ (old here).1) ((old here).2 id)), reach_goes (old here).1⟩
    · have there : t.openItems[key]? = some item := Classical.byContradiction fun no => changed ⟨fun yes => (here yes).elim, fun yes => (no yes).elim⟩
      rcases a.adds.items key item there with ⟨before, was, same⟩ | ⟨lies, mine, hangs⟩
      · exact ⟨fun id named => .inl (named.elim (fun same => same ▸ (old was).1) fun on_ => (old was).2 id (same.trans on_)), reach_goes (old was).1⟩
      · refine ⟨fun id named => ?_, reach_mine lies⟩
        rcases named with same | on_
        · subst same; exact mine.elim (fun new => .inr ⟨new, reach_mine lies⟩) fun acts => .inl (.inl acts)
        · exact (hangs id on_).elim (fun new => .inr ⟨new, item_level a.formed' there on_ ▸ reach_mine lies⟩) fun acts => .inl (.inl acts)
  exact ⟨all.1, fun _ no => (nomatch no), fun z at_ => by cases at_; exact all.2, fun _ no => (nomatch no)⟩

/-- **Every unit whose footprint is known says the one sentence**, whatever its kind. -/
theorem step : Step_ (holding own s v) v own.home s t := ⟨fun f changed => by
  cases f with
  | token => exact a.token changed
  | signal => exact a.signal changed
  | ran => exact a.ran changed
  | record => exact a.record changed
  | room => exact a.room changed
  | item => exact a.item changed
  | parked => exact a.parked changed
  | held => exact a.held changed
  | loop => exact a.loop changed
  | mark => exact a.mark changed, fun _ => a.made⟩

end Told_

end K5bFrame

#print axioms K5bFrame.Told_.step
