module

public import Spanned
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
import all Calls
import all Cancels
import all Casting
import all Casts
import all Caught
import all Claiming
import all Closers
import all Closes
import all Clusters
import all Completed
import all Counts
import all Crosses
import all Crossing
import all Dialed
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
import all Plain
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
import all Spanned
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
/-! # Spike (K5b, sixteenth pilot): what the arrivals leave in the queue

The queue's births are the one thing a footprint does not say. An arrival at a User Task leaves none; one at a Sub-Process or at a Call leaves the begin of
the level it entered, which is new and lies where the arrival works. -/

@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways

local instance waitsEntered : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}

/-- A unit that takes a token and leaves at most the begin of a new level below its own. -/
theorem inward_asks {q : Own} {sub start : ElementId} (home_ : q.home = scope) (none_ : s.queuedSignals[v]? = none) (formed : WellFormed ctx.program s) (untabled : Untabled v s)
    (left : ∀ (k : UnitKey) signal, t.queuedSignals[k]? = some signal → s.queuedSignals[k]? = some signal ∨ signal = .begin { element := start, scope := scope.child sub (.fresh v 2) }) : Asks q v s t := by
  refine ⟨fun signal found => (nomatch none_.symm.trans found), fun k signal found => (left k signal found).imp id fun same => ?_⟩
  subst same
  refine ⟨fun _ no => (nomatch no), fun z same => ?_⟩
  cases same
  have new : scope.child sub (.fresh v 2) ∉ s.scopeMap := fun stood => K5bPlain.unentered formed untabled stood ⟨_, _, _, rfl, ⟨2, rfl⟩⟩
  refine .inl fun y stands above => ?_
  rw [home_]
  unfold Above at above ⊢
  rw [ScopeOccurrenceId.child_segments, List.suffix_cons_iff] at above
  exact above.resolve_left fun same => new (by rw [show scope.child sub (.fresh v 2) = y from ScopeOccurrenceId.ext ((ScopeOccurrenceId.child_segments ..).trans same.symm)]; exact stands)

theorem inserted_left {k : UnitKey} {signal mine : Signal} (found : (s.queuedSignals.insert (v.signalUnit 0) mine)[k]? = some signal) : s.queuedSignals[k]? = some signal ∨ signal = mine := by
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inr (Option.some.inj found).symm
  · exact .inl found

/-- **The arrivals' births**, for the three kinds whose queue is known. -/
theorem enter_asks (wired : Wired ctx) {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (none_ : s.queuedSignals[v]? = none)
    (known : (Kind.enter flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.enter flow scope source task header payload work type_).next.run ctx v s = .ok t) :
    Asks (Kind.enter flow scope source task header payload work type_).own v s t :=
  ⟨fun _ found => (nomatch none_.symm.trans found), fun _ _ found => .inl (enter_signals wired known ran ▸ found)⟩

theorem nest_asks (wired : Wired ctx) {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (none_ : s.queuedSignals[v]? = none)
    (known : (Kind.nest flow scope source sub header payload start type_).Known ctx v s) (ran : (Kind.nest flow scope source sub header payload start type_).next.run ctx v s = .ok t) :
    Asks (Kind.nest flow scope source sub header payload start type_).own v s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
  obtain ⟨_, _, _, signals, _⟩ := K5bInner.nest_leaves wired plain typed target unmarked unseeded start_ ran
  exact inward_asks (sub := sub) (start := start) rfl none_ start_.site.rest.formed (start_.untabled unseeded) fun k signal found => inserted_left (signals ▸ found)

theorem dial_asks (wired : Wired ctx) {task : ElementId} {header : Header} {payload : ActivityPayload} {work : CallWork} {called : K5bCalls.Calling} {type_ : String} (none_ : s.queuedSignals[v]? = none)
    (known : (Kind.dial flow scope source task header payload work called type_).Known ctx v s) (ran : (Kind.dial flow scope source task header payload work called type_).next.run ctx v s = .ok t) :
    Asks (Kind.dial flow scope source task header payload work called type_).own v s t := by
  obtain ⟨unseeded, target, unmarked, plain, typed, start_⟩ := known
  obtain ⟨_, _, _, signals, _⟩ := K5bDialed.dial_leaves wired plain typed target unmarked unseeded start_ ran
  exact inward_asks (sub := task) (start := called.start) rfl none_ start_.site.rest.formed (start_.untabled unseeded) fun k signal found => inserted_left (signals ▸ found)

end K5bFrame

#print axioms K5bFrame.enter_asks
#print axioms K5bFrame.nest_asks
#print axioms K5bFrame.dial_asks
