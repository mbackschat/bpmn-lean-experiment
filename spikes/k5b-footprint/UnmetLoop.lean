module

public import Looping
import all Accuracy
import all AccuracyLaws
import all Arrived
import all Bared
import all Batch
import all Batches
import all Begun
import all Blending
import all Bound
import all Bounded
import all Cancels
import all Closers
import all Counts
import all Crosses
import all Crossing
import all Ends
import all EqualBound
import all EqualIndex
import all EqualLeave
import all EqualNames
import all EqualWrite
import all Exchange
import all Exits
import all Finishing
import all Fired
import all Grid
import all Guarded
import all Hearing
import all Hosts
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.Propagation
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.State.Issue
import all Kernel.Laws.Step
import all Kernel.Laws.Step.Finish
import all Kernel.Proofs.Concurrency.Absence
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.MultiInstanceRun
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Finish
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Leaves
import all Lineage
import all Looping
import all Mixed
import all Mixing
import all Needs
import all Neighbours
import all Offer
import all Offered
import all Overheard
import all Pair
import all Passes
import all Queues
import all Raised
import all Removes
import all Scribes
import all Settles
import all Siblings
import all Signalled
import all Stages
import all Standing
import all Stands
import all Stays
import all Strangers
import all Stretch
import all Survive
import all Taken
import all Tallied
import all Tells
import all Unit
import all Waking
import all Works
import all Writes

/-!
# Spike (K5b, seventeenth pilot): what the sixth pilot asked of an ending loop instance and no state met

`Ends'` (Looping) asked that the loop's body own no scope occurrence. A loop's record names the scope occurrence its instances run in, and that one stands
with the body as its owner in every well-formed state. So `loop_neighbour_meet`, `last_neighbour_meet` and what is said with them spoke of no state until
the premise went. This is the reason for that repair and no result of its own.
-/

@[expose] public section

namespace K5bUnmet

open Kernel Kernel.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

theorem body_owns {ctx : Ctx} {s : State} {body : OccurrenceId} {record : MultiInstanceRecord} (formed : WellFormed ctx.program s) (stands : s.slots.multiInstanceMap[body]? = some record) : record.scope ∈ s.owners.getD body ∅ := by
  obtain ⟨there, owned⟩ := formed.covered.bodies _ _ stands
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct there))
  refine (formed.owners.members _ _).mpr ?_
  unfold ownerIn
  rw [found]
  exact (owned entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) (formed.distinct.scopesKeyed _ _ found)).2

/-- The premise that was asked, `∀ x, x ∉ s.owners.getD body ∅`, beside a standing record. -/
theorem unowned_unmet {ctx : Ctx} {s : State} {body : OccurrenceId} {record : MultiInstanceRecord} (formed : WellFormed ctx.program s) (stands : s.slots.multiInstanceMap[body]? = some record) : ¬ ∀ x, x ∉ s.owners.getD body ∅ :=
  fun unowned => unowned _ (body_owns formed stands)

end K5bUnmet

#print axioms K5bUnmet.unowned_unmet
