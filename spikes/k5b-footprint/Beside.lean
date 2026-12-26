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
/-! # Spike (K5b, sixteenth pilot): a claim beside a throw, from the state the throw finds

`thrown_over` asked two things of the throw's own step, that it leaves the interruption marks and every other unit's journal entry. Both follow from what
the throw is known to do. What is left is asked of the state the throw finds, and of the class of program (`Goes`, `Audience`). -/

@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bStrands (Below)
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways K5bCasting K5bHosts K5bThrown
open K5bPasses (passes)

local instance waitsBeside : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow flow' : FlowId} {source source' : Option FlowSource} {e : ElementId} {scope scope' z : ScopeOccurrenceId} {header : Header} {payload : EventPayload} {record : SignalThrow} {type_ : String} {y : Job}

theorem fired_rest {t : State} : (firesEnded v flow scope e t).interrupted = t.interrupted ∧ ∀ k : UnitKey, k ≠ v → (firesEnded v flow scope e t).transitions[k]? = t.transitions[k]? := by
  refine ⟨by simp [firesEnded, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq], fun k other => ?_⟩
  simp only [firesEnded, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm)]

/-- **A claim beside a heard throw lasts to the end of all the throw sets off.** Everything asked is asked of the state the throw finds. -/
theorem claim_beside {P : State → Prop} {C : Hold} (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none)
    (known : CastKnown ctx v flow scope source e header payload record type_ s) (finish : payload.placement = .finish) (goes : Goes ctx (thrower v flow e scope) type_ [])
    (begins : Begins ctx w flow' scope' source' y) (knownY : y.2.Known ctx y.1 s) (beside : Beside_ ctx v flow e scope type_ header payload record w y.2.own (y.2.effect ctx s) s)
    (audience : ∀ item rest firing intent, picks ctx header payload record (thrower v flow e scope) (arrived v flow e scope type_ s) = .ok (broadcast (item :: rest) firing intent (leaving payload (thrower v flow e scope))) → Audience ctx scope scope' (item :: rest) firing s)
    (ran : castRun ctx v flow scope source s = .ok t) (stretch : Stretch ctx t u) (claim : Local_ (fun s => WellFormed ctx.program s) C P)
    (apart : ∀ receivers firing, Audience ctx scope scope' receivers firing s → Separate s C (all_of (struck v flow e scope receivers) v s) v scope) (here : P s) : P u := by
  have stays : y.2.Known ctx y.1 t := by
    have near := known_neighbour wired asked whole knownY
    have cells := cast_apart wired known near.tells beside.idle beside.rests ((begins_token begins).1 ▸ beside.unrelated) beside.apart
    obtain ⟨_, _, kept⟩ := (known.runs wired).located s known.start (fun c _ => .refl c _) t () (lift_ok.mpr ran)
    exact (kind_lasts (p := castOwn scope) wired whole.bound knownY (idle_sep rfl beside.idle) (fun _ _ no => nomatch no) (known.adds wired ran) (known.rested wired asked whole ran).formed fun {c} read own => ((kept c).2 fun written => (cells.1 c written own).1 read).1).1
  obtain ⟨item, rest, firing, intent, m, picked, threw, rfl⟩ := cast_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran
  have leave : leaving payload (thrower v flow e scope) = passes (thrower v flow e scope) [] := by unfold leaving Kernel.Feature.Propagation.throwLeave; rw [finish]
  have cast := cast_of (flow := flow) (scope := scope) (e := e) threw
  rw [leave] at cast
  have hears := audience item rest firing intent picked
  have over := thrown_over wired asked whole silent known cast (fired_rest.1.trans threw.marks) (fun k other => (fired_rest.2 k other).trans (threw.ran k)) ran goes hears begins stays beside.unrelated
  exact claim_over wired asked whole.mixed.placed.1 silent over (known.whole wired asked whole ran) stays stretch claim (apart _ _ hears) here

end K5bFrame

#print axioms K5bFrame.claim_beside
