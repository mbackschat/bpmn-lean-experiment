module

public import Hears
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
import all Born
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Casting
import all Casts
import all Caught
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
import all Queued
import all Raised
import all Removes
import all Scoped
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Squares
import all Stages
import all Standing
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
import all Turns
import all Twins
import all Tying
import all Unit
import all Works
import all Writes

/-! # Spike (K5b, seventeenth pilot): a hypothesis no throw meets

Step 16 asked its `audience` of every list whose `broadcast` is what the throw picks. `broadcast` keeps the items' keys alone, so a list with one item changed under the same key is
picked too, and no state holds both. -/

@[expose] public section

namespace K5bUnmet

open Kernel K5bCasting K5bThrown

/-- The same key, another element. -/
def altered (item : OpenItem) : OpenItem := { item with element := ⟨item.element.value ++ "'"⟩ }

theorem altered_other (item : OpenItem) : altered item ≠ item := fun same => by
  have := congrArg (fun i : OpenItem => i.element.value.length) same
  simp [altered] at this

theorem broadcast_forgets (item : OpenItem) (rest : List OpenItem) (firing : SignalFiring) (intent : BroadcastIntent) (leave : Signal) :
    broadcast (altered item :: rest) firing intent leave = broadcast (item :: rest) firing intent leave := rfl

/-- **As step 16 stated it, `audience` holds of no throw that is heard.** -/
theorem audience_unmet {ctx : Ctx} {header : Header} {payload : EventPayload} {record : SignalThrow} {o : Occurrence} {u s : State} {scope scope' : ScopeOccurrenceId} {item : OpenItem} {rest : List OpenItem} {firing : SignalFiring} {intent : BroadcastIntent} {leave : Signal}
    (picked : picks ctx header payload record o u = .ok (broadcast (item :: rest) firing intent leave)) :
    ¬ ∀ item rest firing intent, picks ctx header payload record o u = .ok (broadcast (item :: rest) firing intent leave) → Audience ctx scope scope' (item :: rest) firing s := fun audience => by
  obtain ⟨_, _, _, _, _, _, one⟩ := (audience _ _ _ _ picked).hears item (.head _)
  obtain ⟨_, _, _, _, _, _, two⟩ := (audience (altered item) rest firing intent (picked.trans (congrArg _ (broadcast_forgets ..).symm))).hears _ (.head _)
  exact altered_other item (Option.some.inj (two.stands.symm.trans one.stands))

end K5bUnmet

#print axioms K5bUnmet.audience_unmet
