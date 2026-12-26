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
public import Interrupting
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

/-!
# Spike (K5b, fifteenth pilot): how much of `Moved` a unit's footprint gives

`Adds` says of every known unit that what is new lies where the unit works. Here it gives the clauses of `Moved` on where a step leaves work, for any footprint, and the
two moves a loop makes lie within it: its start opens two levels at once, its last instance's end works one level further out.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bClosers K5bGeneral

local instance waitsPlacing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {own : K5bGeneral.Own} {effect : Effect} {F W : Kernel.Proofs.Concurrency.Equal.Footprint} {run : State → Outcome} {Holds : State → Prop} {σ x y z : ScopeOccurrenceId}

/-- What `Adds` calls lying where the unit works is the first alternative of `Works`. -/
theorem Works.lies (lies : Lies own s z) : Works s own.home z := .inl lies

/-- **Further in, through what the step opened**: a loop's start opens its own scope occurrence and the instances in it. -/
theorem Works.under (works : Works s σ z) (parent : x.parent? = some z) (new : x ∉ s.scopeMap) (stood : ∀ u, Shut s u → u ∈ s.scopeMap) : Works s σ x := by
  have up : ∀ u ∈ s.scopeMap, Above x u → Above z u := fun u stands above => (above_or_eq above parent).elim id fun same => (new (same ▸ stands)).elim
  exact works.imp (fun near u stands above => near u stands (up u stands above)) fun free u shut above => free u shut (up u (stood u shut) above)

/-- **Further out**: the end of a loop's last instance queues the completion of the body, a level up. -/
theorem Works.out (parent : σ.parent? = some z) : Works s σ z := .inl fun _ _ above => above.trans (K5bCounts.above_of_parent parent)

/-- **What stands after a neighbour and is new stands where it works**, by its footprint alone: no kind answers it. -/
theorem neighbour_places (beside : Neighbour ctx v own effect F W run Holds s) (ran : run s = .ok t) :
    (∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → s.queuedTokens[key]? = some token ∨ Works s own.home token.busyScope) ∧
    (∀ (z : ScopeOccurrenceId) r, t.scopeMap[z]? = some r → s.scopeMap[z]? = some r ∨ Works s own.home z ∧ ∀ h, r.occurrence = some h → own.acts = some h ∨ s.occurrenceMap[h]? = none) ∧
    (∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → (∃ before, s.occurrenceMap[id]? = some before) ∨ Works s own.home id.scope) ∧
    (∀ (id : OccurrenceId) flow, t.slots.parkedMap[id]? = some flow → (∃ before, s.slots.parkedMap[id]? = some before) ∨ Works s own.home id.scope) ∧
    (∀ (id : OccurrenceId) r, t.slots.heldMap[id]? = some r → (∃ before, s.slots.heldMap[id]? = some before) ∨ Works s own.home id.scope ∧ (own.acts = some id ∨ s.occurrenceMap[id]? = none)) ∧
    ∀ (key : ItemKey) item, t.openItems[key]? = some item → (∃ before, s.openItems[key]? = some before ∧ before.attachedTo = item.attachedTo) ∨
      Works s own.home key.occurrence.scope ∧ (own.acts = some key.occurrence ∨ s.occurrenceMap[key.occurrence]? = none) ∧ ∀ h, item.attachedTo = some h → own.acts = some h ∨ s.occurrenceMap[h]? = none :=
  have adds := beside.adds t ran
  ⟨fun k token found => (adds.tokens k token found).imp (fun was => was) .lies, fun z r found => (adds.scopes z r found).imp (fun was => was) fun new => ⟨.lies new.1, fun h same => (new.2 h same).symm⟩,
    fun id o found => (adds.records id o found).imp (fun was => was) .lies, fun id flow found => (adds.parked id flow found).imp (fun was => was) .lies, fun id r found => (adds.held id r found).imp (fun was => was) fun new => ⟨.lies new.1, new.2.symm⟩,
    fun key item found => (adds.items key item found).imp (fun was => was) fun new => ⟨.lies new.1, new.2.1.symm, fun h same => (new.2.2 h same).symm⟩⟩

end K5bAlways

#print axioms K5bAlways.Works.under
#print axioms K5bAlways.Works.out
#print axioms K5bAlways.neighbour_places
