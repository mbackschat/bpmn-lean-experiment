module

public import Entered
public import Beside
public import ThrownEntry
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
import all Beside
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
import all Entered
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
import all ThrownEntry
import all Ties
import all Told
import all Turns
import all Twins
import all Tying
import all Unit
import all Withdrawing
import all Works
import all Writes

/-!
# Spike (K5b, seventeenth pilot): the begin of a None Start as a unit that claims outlast

What the begin takes and leaves in the queue, as the kinds of a stretch state it, and the entry with its begin said as one step from where the token
waited. So a claim that holds neither the token's key nor anything below it lasts over both.
-/

@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways K5bCasting

local instance waitsEntryClaim : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e sub start : ElementId} {type_ : String} {leave : Leave} {flows : List FlowId} {y : Job}

/-- **The begin of an element that runs through**: it works where its request says and leaves no signal. -/
theorem begin_asks (wired : Wired ctx) (through : K5bThroughs.Through ctx e type_ leave flows) (sends : ∀ u, startsInstance u scope = false → K5bThroughs.Sends ctx leave (K5bBegun.made v e scope) u) (unseeded : v ≠ .ofRoot .seed)
    (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (at_ : BeginAt ctx v e scope s) (ran : act ctx v (.begin (K5bBegun.asks e scope)) s = .ok t) : Asks ⟨scope, none, false⟩ v s t := by
  have passed := signal_passes_ wired through unseeded unoffered at_.1 at_.2.1 (fun u alike => sends u ((begins_alike (by rw [alike])).trans at_.2.2)) ran
  refine ⟨fun signal found => ?_, fun k signal found => .inl ?_⟩
  · cases at_.1.site.queued.symm.trans found
    exact ⟨fun _ no => (nomatch (show (none : Option OccurrenceId) = some _ from no)), fun z same => by cases same; exact .inl fun _ _ above => above⟩
  · rw [passed.signals, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact found

/-- What a token has while nothing goes on with an occurrence: its key. -/
theorem idle_entire : (holding ⟨scope, none, false⟩ s w).Entire s := by
  have none_ : ∀ {id}, ¬ Goes_ ⟨scope, none, false⟩ s id := fun goes => by
    rcases goes with no | ⟨_, _, _, no, _⟩ | ⟨_, ⟨_, no, _⟩, _⟩ <;> cases no
  exact ⟨fun _ _ _ _ _ goes => (none_ goes).elim, fun _ _ _ _ _ goes => (none_ goes).elim, fun _ _ ⟨_, no, _⟩ _ => (nomatch no), fun _ ⟨_, no, _⟩ => (nomatch no)⟩

/-- **The entry and its begin are one step** from where the token waited. -/
theorem entry_step (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (entry : Entry ctx w flow scope source sub start y) (known : y.2.Known ctx y.1 s)
    (ran : y.2.next.run ctx y.1 s = .ok t) (ran' : act ctx (opening w) (starting w sub start scope) t = .ok u) : Step_ (holding ⟨scope, none, false⟩ s w) w scope s u ∧ Whole ctx u := by
  have formed := whole.mixed.placed.1
  have inside := entry.inside wired asked whole known ran
  obtain ⟨_, _, begins⟩ := entry.begin wired asked inside
  have near := known_neighbour wired asked whole known
  have first : Step_ (holding ⟨scope, none, false⟩ s w) w scope s t := by
    obtain ⟨_, _, _, rfl⟩ := entry.nests
    exact near_step near known.seat whole known.site.rest ran (nest_asks wired (silent _) known ran)
  obtain ⟨_, _, _, through, sends⟩ := entry.passes
  have second := near_step begins (fun _ no => nomatch no) inside.whole inside.at_.1.site.rest ran' (begin_asks wired through (fun u inner => sends _ u rfl rfl inner) (child_unseeded 0) K5bLanes.signalUnit_unoffered inside.at_ ran')
  refine ⟨Step_.then formed idle_entire first (of_known (own := ⟨level w sub scope, none, false⟩) formed inside.whole.mixed.placed.1 idle_entire first (fun _ no => (nomatch no)) (.inl fun x stands above => ?_) (below_signal w 0)) second (seated_rest formed silent), begins.whole u ran'⟩
  unfold Above at above ⊢
  rw [ScopeOccurrenceId.child_segments, List.suffix_cons_iff] at above
  exact above.resolve_left fun same => inside.new (by rw [show level w sub scope = x from ScopeOccurrenceId.ext ((ScopeOccurrenceId.child_segments ..).trans same.symm)]; exact stands)

/-- **A claim beside an entry lasts to the end of what the entry sets off.** -/
theorem claim_entry {P : State → Prop} {C : Hold} (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) (entry : Entry ctx w flow scope source sub start y) (known : y.2.Known ctx y.1 s)
    (ran : y.2.next.run ctx y.1 s = .ok t) (ran' : act ctx (opening w) (starting w sub start scope) t = .ok u) (claim : Local_ (fun s => WellFormed ctx.program s) C P) (apart : Separate s C (holding ⟨scope, none, false⟩ s w) w scope) (here : P s) : P u :=
  have ⟨one, whole'⟩ := entry_step wired asked whole silent entry known ran ran'
  lasts claim whole.mixed.placed.1 whole'.mixed.placed.1 one apart here

end K5bFrame

#print axioms K5bFrame.begin_asks
#print axioms K5bFrame.entry_step
#print axioms K5bFrame.claim_entry
