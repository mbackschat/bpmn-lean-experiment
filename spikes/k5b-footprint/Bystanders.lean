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
@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bStrands (Below)
open K5bDue K5bTwins K5bGeneral K5bOffered K5bUnit K5bSignalled K5bClosers K5bAlways K5bCasting

local instance waitsBystanders : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {s t u : State} {v w : UnitKey} {σ z : ScopeOccurrenceId} {T : OccurrenceId → Prop} {h : OccurrenceId} {y : Job} {rooms : ScopeOccurrenceId → Prop} {key : UnitKey → Prop}

/-- **An occurrence that is not struck and lies in nothing struck**, from the state's own tree and hosts alone. -/
structure Bystander (T : OccurrenceId → Prop) (s : State) (h : OccurrenceId) : Prop where
  begun : ∃ o, s.occurrenceMap[h]? = some o ∧ o.begun = true
  free : ¬ T h
  outside : ∀ (x : ScopeOccurrenceId) (r : ScopeOccurrence) h', T h' → s.scopeMap[x]? = some r → r.occurrence = some h' → ¬ Above h.scope x

/-- **Whatever a bystander's claim is, it is separate from the whole stretch**, by one lemma for all claims and all steps. -/
theorem Bystander.separate (formed : WellFormed program s) (by_ : Bystander T s h) (owned : ∀ z, rooms z → ∃ r, s.scopeMap[z]? = some r ∧ r.occurrence = some h)
    (aside : ∀ k, key k → (¬ Below v k ∧ ¬ Grouped s (all_of T v s) k) ∧ ∀ f : Fact, f.In s → f.key = some k → f.place = none) : Separate s (one h rooms key) (all_of T v s) v σ where
  occ id same := by
    cases same
    obtain ⟨o, record, begun⟩ := by_.begun
    refine ⟨fun has => ?_, by rw [record]; exact Option.some_ne_none _⟩
    rcases has with inT | ⟨h', k, item, _, found, hangs, rfl⟩ | ⟨x, r, h', inT, found, owns, above⟩
    · exact by_.free inT
    · rw [hung_unbegun formed found hangs record] at begun; cases begun
    · exact by_.outside x r h' inT found owns above
  rooms z has := by
    obtain ⟨r, found, owns⟩ := owned z has
    refine ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl), fun x under above => ?_⟩
    obtain ⟨y, r', _, h', _, inT, found', owns', deeper, _⟩ := under
    rcases above_or_eq (List.IsSuffix.trans deeper above) (owned_parent formed found owns) with outer | same
    · exact by_.outside y r' h' inT found' owns' outer
    · subst same; rw [found] at found'; cases found'; rw [owns] at owns'; cases owns'; exact by_.free inT
  under _ no := no.elim
  key k has := (aside k has).1
  seat k has f there keyed z x at_ _ := by rw [(aside k has).2 f there keyed] at at_; cases at_

/-- An idle scope occurrence's unit is under no key that waits, and nothing waits under it. -/
theorem idle_aside {H : Hold} {vy : UnitKey} (unit : UnitKey.idleUnit? z = some vy) (root : ∀ k : UnitKey, UnitKey.idleUnit? z = some k → ¬ Below v k) (untokened : s.queuedTokens[vy]? = none) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none) :
    ∀ k, k = vy → (¬ Below v k ∧ ¬ Grouped s H k) ∧ ∀ f : Fact, f.In s → f.key = some k → f.place = none := fun k same => by
  subst same
  refine ⟨⟨root k unit, idle_ungrouped unit⟩, fun f there keyed => ?_⟩
  cases f with
  | token => cases keyed; exact nomatch untokened.symm.trans there
  | signal => cases keyed; exact nomatch (silent k).symm.trans there
  | ran => rfl
  | _ => cases keyed

/-- **The claim on a Sub-Process beside a throw**, to the end of all the throw sets off: all but `tidy`, which reads what others do on that level. -/
theorem room_over {Loose : ElementId → Prop} {entry : ScopeOccurrence} {o : Occurrence} {vy : UnitKey} (wired : Wired ctx) (asked : Asked ctx.program) (whole₀ : Whole ctx s) (silent : ∀ k : UnitKey, s.queuedSignals[k]? = none)
    (over : Over ctx s (all_of T v s) v σ y t) (whole : Whole ctx t) (known : y.2.Known ctx y.1 t) (stretch : Stretch ctx t u) (room : Room ctx Loose z entry vy o s) (stands : s.scopeMap[z]? = some entry) (by_ : Bystander T s o.id)
    (root : ∀ k : UnitKey, UnitKey.idleUnit? z = some k → ¬ Below v k) (untokened : s.queuedTokens[vy]? = none) (tidy : Tidy u z) : Room ctx Loose z entry vy o u := by
  have formed := whole₀.mixed.placed.1
  obtain ⟨over, _, _⟩ := over.run wired asked formed (all_entire formed) (seated_rest formed silent) stretch whole known
  have apart : Separate s (one o.id (· = z) (· = vy)) (all_of T v s) v σ := by_.separate formed (fun x same => by cases same; exact ⟨entry, stands, room.owner⟩) (idle_aside room.unit root untokened silent)
  exact room_local s u (fun f guarded => untouched over.says apart guarded) room tidy

end K5bFrame

#print axioms K5bFrame.Bystander.separate
#print axioms K5bFrame.room_over
