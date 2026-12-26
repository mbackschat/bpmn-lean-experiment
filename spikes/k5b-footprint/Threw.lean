module

public import Hears
public import Told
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
import all Completed
import all Counts
import all Crosses
import all Crossing
import all Disarms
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
import all Extra
import all Family
import all Fired
import all Fires
import all Forced
import all Fork
import all Framing
import all Freely
import all Grid
import all Growing
import all Guarded
import all Hears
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
import all Kernel.Feature.Starts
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
import all Needs
import all Neighbours
import all Offered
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
import all Told
import all Turns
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
open K5bAccuracy (Wired)
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways K5bCasting

local instance waitsThrew : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {scope : ScopeOccurrenceId}

/-- **What a Signal throw holds**: its own occurrence, and the occurrence of every item that hears it, wherever that waits. -/
def heard (v : UnitKey) (o : Occurrence) (receivers : List OpenItem) : Hold :=
  ⟨fun id => id = o.id ∨ ∃ item ∈ receivers, item.id.occurrence = id, fun _ => False, fun _ => False, (· = v)⟩

/-- **The throw says the one sentence**, though it leaves work in scope occurrences it does not work in. -/
theorem cast_says {o : Occurrence} {receivers : List OpenItem} {firing : SignalFiring} {leave : Signal} (cast : Cast_ v o receivers firing leave s t) (leaves : K5bAlways.names leave = some o.id ∧ home leave = some o.id.scope) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none)
    (token : ∀ one, s.queuedTokens[v]? = some one → one.busyScope = scope) (marks : t.interrupted = s.interrupted) (journal : ∀ k : UnitKey, k ≠ v → t.transitions[k]? = s.transitions[k]?) :
    Step_ (heard v o receivers) v scope s t := ⟨fun f changed => by
  have reach : ∀ {id}, (heard v o receivers).occ id → (heard v o receivers).Reaches s scope id.scope := fun {id} holds => .inr (.inl ⟨id, holds, fun _ _ above => above⟩)
  have alike : ∀ {p q : Prop}, p = q → ¬ (p ↔ q) → False := fun same no => no (same ▸ Iff.rfl)
  cases f with
  | token k one =>
    have here : k = v := Classical.byContradiction fun other => by
      refine changed ?_
      simp only [Fact.In, cast.tokens, Std.ExtTreeMap.getElem?_erase]
      rw [ite_eq_right (by simpa using fun same : v = k => other same.symm)]
    subst here
    have stood : s.queuedTokens[k]? = some one := Classical.byContradiction fun no => changed ⟨fun yes => (no yes).elim, fun yes => by simp [Fact.In, cast.tokens] at yes⟩
    exact ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun z at_ => by cases at_; exact .inl fun _ _ above => token one stood ▸ above, fun k' same => by cases same; exact .inl (below_child (.inl rfl))⟩
  | signal k one =>
    by_cases there : t.queuedSignals[k]? = some one
    · rcases cast.only k one there with old | ⟨i, rfl, shot⟩
      · exact (changed ⟨fun _ => there, fun _ => old⟩).elim
      · have which : ∃ id, (heard v o receivers).occ id ∧ K5bAlways.names one = some id ∧ home one = some id.scope := by
          rcases List.mem_append.mp (List.mem_of_getElem? shot) with inside | last
          · obtain ⟨item, hears, rfl⟩ := List.mem_map.mp inside
            exact ⟨_, .inr ⟨item, hears, rfl⟩, rfl, rfl⟩
          · rw [List.mem_singleton.mp last]; exact ⟨_, .inl rfl, leaves.1, leaves.2⟩
        obtain ⟨id, holds, named, lies⟩ := which
        exact ⟨fun id' same => .inl (Option.some.inj (named.symm.trans same) ▸ holds), fun _ no => (nomatch no), fun z same => Option.some.inj (lies.symm.trans same) ▸ reach holds, fun k' same => by cases same; exact .inl (below_signal v i)⟩
    · exact (changed ⟨fun old => (nomatch (silent k).symm.trans old), fun yes => (there yes).elim⟩).elim
  | ran k => exact ⟨fun _ no => no.elim, fun _ no => (nomatch no), fun _ no => (nomatch no), fun k' same => by
      cases same
      exact .inl (below_child (.inl (Classical.byContradiction fun other => changed (by simp only [Fact.In]; rw [journal k other]))))⟩
  | record id r =>
    have here : id = o.id := Classical.byContradiction fun other => by
      refine changed ?_
      simp only [Fact.In, cast.records, Std.ExtTreeMap.getElem?_insert]
      rw [ite_eq_right (by simpa using fun same : o.id = id => other same.symm)]
    subst here
    exact ⟨fun id' same => .inl (.inl same.symm), fun _ no => (nomatch no), fun z same => by cases same; exact reach (.inl rfl), fun _ no => (nomatch no)⟩
  | room z r => exact (changed (by simp only [Fact.In, cast.scopes])).elim
  | item key item => exact (changed (by simp only [Fact.In, cast.items])).elim
  | parked id flow => exact (changed (by simp only [Fact.In, cast.slots])).elim
  | held id r => exact (changed (by simp only [Fact.In, cast.slots])).elim
  | loop id => exact (changed (by simp only [Fact.In, cast.slots])).elim
  | mark z => exact (changed (by simp only [Fact.In, marks])).elim, fun _ stands => .inl (cast.scopes ▸ stands)⟩

end K5bFrame

#print axioms K5bFrame.cast_says
