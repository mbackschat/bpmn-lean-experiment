module

public import Spans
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
import all Spans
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
import all Threw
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
open K5bDue K5bGeneral K5bAlways

local instance waitsClusters : K5bAccuracy.Waits := .all

variable {program : Program} {s : State} {id h h' : OccurrenceId}

/-- **Who holds a piece of a state at rest**: a token; an occurrence with all that hangs on it and the scope occurrences it owns; or a scope occurrence no occurrence owns. -/
inductive Cluster where
  | token (key : UnitKey)
  | occurrence (id : OccurrenceId)
  | scope (z : ScopeOccurrenceId)

/-- `id` goes with `h`: something that waits as `id` hangs on it, or it is `h` and hangs on nothing. -/
def With (s : State) (id h : OccurrenceId) : Prop :=
  (∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ key.occurrence = id ∧ item.attachedTo = some h) ∨
    id = h ∧ ∀ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item → key.occurrence = id → item.attachedTo = none

def Cluster.hold (s : State) : Cluster → Hold
  | .token k => ⟨fun _ => False, fun _ => False, fun _ => False, (· = k)⟩
  | .occurrence h => ⟨fun id => With s id h, fun z => ∃ r, s.scopeMap[z]? = some r ∧ r.occurrence = some h, fun _ => False, fun _ => False⟩
  | .scope z => ⟨fun _ => False, fun y => y = z ∧ ∃ r, s.scopeMap[y]? = some r ∧ r.occurrence = none, fun _ => False, fun _ => False⟩

/-- What hangs waits for an occurrence that has not begun. -/
theorem hung_unbegun (formed : WellFormed program s) {key : ItemKey} {item : OpenItem} (found : s.openItems[key]? = some item) (hangs : item.attachedTo = some h) {o : Occurrence} (record : s.occurrenceMap[key.occurrence]? = some o) : o.begun = false := by
  have named := formed.distinct.items _ _ found
  exact formed.attachedReserved item (mem_itemList.mpr ⟨_, found⟩) (by rw [hangs]; rfl) o (mem_occurrenceList.mpr ⟨_, record⟩) (by rw [formed.distinct.occurrencesKeyed _ _ record, named])

/-- **Every occurrence goes with one.** -/
theorem With.one (formed : WellFormed program s) (a : With s id h) (b : With s id h') : h = h' := by
  rcases a with ⟨k, i, found, rfl, hangs⟩ | ⟨rfl, top⟩ <;> rcases b with ⟨k', i', found', same, hangs'⟩ | ⟨same, top'⟩
  · have named := formed.distinct.items _ _ found
    have named' := formed.distinct.items _ _ found'
    have member := mem_itemList.mpr ⟨_, found⟩
    obtain ⟨o, inside, is_, -⟩ := formed.owned.itemOccurrences _ member
    have unbegun := formed.attachedReserved i member (by rw [hangs]; rfl) o inside is_
    have equal := formed.claimed.attached i member (by rw [hangs]; rfl) ⟨o, inside, is_, unbegun⟩ i' (mem_itemList.mpr ⟨_, found'⟩) (by rw [named, named', same])
    subst equal; rw [hangs] at hangs'; cases hangs'; rfl
  · exact nomatch hangs.symm.trans (top' k i found rfl)
  · exact nomatch hangs'.symm.trans (top k' i' found' same)
  · exact same

/-- An occurrence that has begun goes with itself. -/
theorem With.begun (formed : WellFormed program s) (a : With s id h) {o : Occurrence} (inside : o ∈ s.occurrences) (is_ : o.id = id) (begun : o.begun = true) : id = h := by
  rcases a with ⟨k, i, found, rfl, hangs⟩ | ⟨same, -⟩
  · obtain ⟨_, record⟩ := mem_occurrenceList.mp inside
    have record : s.occurrenceMap[k.occurrence]? = some o := by rw [← is_, formed.distinct.occurrencesKeyed _ _ record]; exact record
    rw [hung_unbegun formed found hangs record] at begun; cases begun
  · exact same

/-- **Whose a fact is**: one function on facts, by matching. A new kind of fact asks one question here, once. -/
def Fact.Of (s : State) : Fact → Cluster → Prop
  | .token k _, c => c = .token k
  | .ran k, c => c = .token k
  | .signal _ _, _ => False
  | .record id _, c => ∃ h, With s id h ∧ c = .occurrence h
  | .parked id _, c => ∃ h, With s id h ∧ c = .occurrence h
  | .held id _, c => ∃ h, With s id h ∧ c = .occurrence h
  | .loop id, c => ∃ h, With s id h ∧ c = .occurrence h
  | .room z r, c => (∃ h, r.occurrence = some h ∧ c = .occurrence h) ∨ r.occurrence = none ∧ c = .scope z
  | .mark z, c => ∃ r, s.scopeMap[z]? = some r ∧ ((∃ h, r.occurrence = some h ∧ c = .occurrence h) ∨ r.occurrence = none ∧ c = .scope z)
  | .item k _, c => ∃ h, With s k.occurrence h ∧ c = .occurrence h

theorem Fact.Of.one (formed : WellFormed program s) {f : Fact} {c c' : Cluster} (a : f.Of s c) (b : f.Of s c') : c = c' := by
  have room : ∀ {r : ScopeOccurrence} {z : ScopeOccurrenceId}, ((∃ h, r.occurrence = some h ∧ c = .occurrence h) ∨ r.occurrence = none ∧ c = .scope z) → ((∃ h, r.occurrence = some h ∧ c' = .occurrence h) ∨ r.occurrence = none ∧ c' = .scope z) → c = c' := by
    rintro r z (⟨h, owns, rfl⟩ | ⟨none_, rfl⟩) (⟨h', owns', rfl⟩ | ⟨none', rfl⟩)
    · rw [owns] at owns'; cases owns'; rfl
    · exact nomatch owns.symm.trans none'
    · exact nomatch owns'.symm.trans none_
    · rfl
  have with_ : ∀ {id}, (∃ h, With s id h ∧ c = .occurrence h) → (∃ h, With s id h ∧ c' = .occurrence h) → c = c' := by
    rintro id ⟨h, one, rfl⟩ ⟨h', two, rfl⟩; rw [one.one formed two]
  cases f with
  | token | ran => exact Eq.trans a (Eq.symm b)
  | signal => exact a.elim
  | record | parked | held | loop | item => exact with_ a b
  | room => exact room a b
  | mark => obtain ⟨r, found, a⟩ := a; obtain ⟨r', found', b⟩ := b; rw [found] at found'; cases found'; exact room a b

theorem held_of (formed : WellFormed program s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) {f : Fact} (there : f.In s) {c : Cluster} (guards : (c.hold s).Guards f) : f.Of s c := by
  have top : ∀ {id}, (∃ o ∈ s.occurrences, o.id = id ∧ o.begun = true) → ∀ {h}, With s id h → id = h := fun ⟨_, inside, is_, begun⟩ _ goes => goes.begun formed inside is_ begun
  rcases guards with ⟨id, holds, named⟩ | ⟨z, holds, self_⟩ | ⟨_, x, no, _⟩ | ⟨k, holds, keyed⟩
  · cases c with
    | token | scope => exact holds.elim
    | occurrence h =>
      cases f with
      | token | ran | mark => exact named.elim
      | signal k one => exact nomatch (silent k).symm.trans there
      | record | parked | held | loop => cases named; exact ⟨h, holds, rfl⟩
      | room z r =>
        have member : r ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, there⟩
        have same := top (formed.owned.scopeOwners _ member _ named) holds
        exact .inl ⟨h, by rw [← same]; exact named, rfl⟩
      | item k one =>
        rcases named with rfl | hangs
        · exact ⟨h, holds, rfl⟩
        · obtain ⟨o, inside, is_, begun, -⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, there⟩) _ hangs
          have same := top ⟨o, inside, is_, begun⟩ holds
          exact ⟨h, .inl ⟨k, one, there, rfl, by rw [← same]; exact hangs⟩, rfl⟩
  · cases f with
    | token | signal | ran | record | item | parked | held | loop => cases self_
    | room z r =>
      cases self_
      cases c with
      | token => exact holds.elim
      | occurrence h => obtain ⟨r', found, owns⟩ := holds; rw [show s.scopeMap[z]? = some r from there] at found; cases found; exact .inl ⟨h, owns, rfl⟩
      | scope y => obtain ⟨rfl, r', found, none_⟩ := holds; rw [show s.scopeMap[z]? = some r from there] at found; cases found; exact .inr ⟨none_, rfl⟩
    | mark z =>
      cases self_
      cases c with
      | token => exact holds.elim
      | occurrence h => obtain ⟨r', found, owns⟩ := holds; exact ⟨r', found, .inl ⟨h, owns, rfl⟩⟩
      | scope y => obtain ⟨rfl, r', found, none_⟩ := holds; exact ⟨r', found, .inr ⟨none_, rfl⟩⟩
  · cases c <;> exact no.elim
  · cases c with
    | occurrence | scope => exact holds.elim
    | token k' =>
      cases holds
      cases f with
      | token | ran => cases keyed; rfl
      | signal k one => exact nomatch (silent k).symm.trans there
      | _ => cases keyed

/-- **At rest nothing is held twice**: no invariant to keep and nothing for a kind of step or claim to answer; it follows of every state at rest from whose each fact is. -/
theorem exclusive_at_rest (formed : WellFormed program s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) : Exclusive (fun _ : Cluster => True) (Cluster.hold s) s :=
  fun _ _ _ _ other _ there mine yours => other ((held_of formed silent there mine).one formed (held_of formed silent there yours))

end K5bFrame

#print axioms K5bFrame.exclusive_at_rest
