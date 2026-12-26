module

public import Threw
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
open K5bDue K5bGeneral K5bAlways K5bStrands

local instance waitsSpans : K5bAccuracy.Waits := .all

variable {s t u : State} {v w : UnitKey} {σ σ' z x : ScopeOccurrenceId} {C H H' : Hold}

/-! ## A stretch of units keeps what is separate from its start -/

/-- **A unit of a stretch**, seen from where the stretch started: it holds what the stretch holds, or what was made since; it works where the stretch may; and its key is below the first. -/
structure Of_ (s : State) (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) (H' : Hold) (w : UnitKey) (σ' : ScopeOccurrenceId) : Prop where
  occ : ∀ id, H'.occ id → H.occ id ∨ s.occurrenceMap[id]? = none ∧ H.Reaches s σ id.scope
  under : ∀ x, H'.under x → ∃ y, H.under y ∧ Above x y
  works : H.Reaches s σ σ'
  key : Below v w

theorem below_token (v : UnitKey) (i : Nat) : Below v (v.tokenUnit i) := ⟨rfl, List.suffix_cons _ _⟩
theorem below_signal (v : UnitKey) (i : Nat) : Below v (v.signalUnit i) := ⟨rfl, List.suffix_cons _ _⟩

/-- What a claim holds is under no key of the stretch. -/
def Aside_ (C : Hold) (v : UnitKey) : Prop := ∀ k, C.key k → ¬ Below v k

/-- What the first one reaches lies in nothing the claim holds whole. -/
theorem Separate.out (apart : Separate s C H v σ) (has : C.under x) (reaches : H.Reaches s σ z) : ¬ Above z x := fun above => by
  obtain ⟨stands, out, beside, sub⟩ := apart.under x has
  rcases reaches with near | ⟨id, holds, near⟩ | ⟨y, holds, inside⟩
  · exact out (near x stands above)
  · exact beside id holds (near x stands above)
  · exact (above_linear above inside).elim (sub y holds).1 (sub y holds).2

/-- **Separate from the start of a stretch is separate from each of its units.** -/
theorem Separate.along (apart : Separate s C H v σ) (aside : Aside_ C v) (kept : ∀ f, C.Guards f → (f.In s ↔ f.In t)) (one : Of_ s H v σ H' w σ') : Separate t C H' w σ' where
  occ id has := by
    obtain ⟨free, stands⟩ := apart.occ id has
    refine ⟨fun holds => (one.occ id holds).elim free fun new => stands new.1, ?_⟩
    obtain ⟨o, found⟩ := Option.ne_none_iff_exists'.mp stands
    exact Option.ne_none_iff_exists'.mpr ⟨o, (kept (.record id o) (.inl ⟨id, has, rfl⟩)).mp found⟩
  rooms z has := by
    obtain ⟨stands, free⟩ := apart.rooms z has
    obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    refine ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r, (kept (.room z r) (.inr (.inl ⟨z, has, rfl⟩))).mp found⟩), fun x holds above => ?_⟩
    obtain ⟨y, holds, inside⟩ := one.under x holds
    exact free y holds (List.IsSuffix.trans inside above)
  under x has := by
    obtain ⟨stands, out, beside, sub⟩ := apart.under x has
    obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    refine ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r, (kept (.room x r) (.inr (.inr (.inl ⟨x, x, has, .inl rfl, List.suffix_rfl⟩)))).mp found⟩), apart.out has one.works, fun id holds => ?_, fun y holds => ?_⟩
    · exact (one.occ id holds).elim (beside id) fun new => apart.out has new.2
    · obtain ⟨y', holds, inside⟩ := one.under y holds
      exact ⟨fun above => (sub y' holds).1 (List.IsSuffix.trans inside above), fun above => (above_linear above inside).elim (sub y' holds).1 (sub y' holds).2⟩
  key k has := by
    have off : ∀ {k'}, Below w k' → k ≠ k' := fun below same => aside k has (same ▸ Below.trans one.key below)
    exact ⟨off (Below.refl _), fun i => ⟨off (below_token w i), off (below_signal w i)⟩⟩
  seat k has f there keyed z x at_ holds above := by
    obtain ⟨y, holds, inside⟩ := one.under x holds
    exact apart.seat k has f ((kept f (.inr (.inr (.inr ⟨k, has, keyed⟩)))).mpr there) keyed z y at_ holds (List.IsSuffix.trans inside above)

/-- **A stretch**, unit by unit, each saying its one sentence. -/
inductive Span (s : State) (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) : State → State → Prop where
  | done {t : State} : Span s H v σ t t
  | step {t t' u : State} {H' : Hold} {w : UnitKey} {σ' : ScopeOccurrenceId} : Of_ s H v σ H' w σ' → Step_ H' w σ' t t' → Span s H v σ t' u → Span s H v σ t u

theorem Span.keeps (apart : Separate s C H v σ) (aside : Aside_ C v) (span : Span s H v σ t u) : (∀ f, C.Guards f → (f.In s ↔ f.In t)) → ∀ f, C.Guards f → (f.In s ↔ f.In u) := by
  induction span with
  | done => exact id
  | step one step _ rest => exact fun kept => rest fun f guarded => (kept f guarded).trans (untouched step (apart.along aside kept one) guarded)

/-- **A claim lasts over a whole stretch beside what the stretch held at its start.** Nothing is asked of it in between. -/
theorem lasts_over {Base : State → Prop} {P : State → Prop} (claim : Local_ Base C P) (one : Base s) (two : Base t) (span : Span s H v σ s t) (apart : Separate s C H v σ) (aside : Aside_ C v) (here : P s) : P t :=
  claim s t one two (span.keeps apart aside fun _ _ => Iff.rfl) here

/-! ## One notion for all pairs: no fact is held twice -/

/-- **Nothing that stands is held by two.** Of holders of any sort: tokens, queued signals, idle scope occurrences, parked arrivals, open items. -/
def Exclusive {ι : Type} (stands : ι → Prop) (hold : ι → Hold) (s : State) : Prop := ∀ i j, stands i → stands j → i ≠ j → ∀ f : Fact, f.In s → (hold i).Guards f → ¬ (hold j).Guards f

/-- What a holding names stands. -/
structure Hold.Stood (H : Hold) (s : State) : Prop where
  occ : ∀ id, H.occ id → s.occurrenceMap[id]? ≠ none
  rooms : ∀ z, H.rooms z → z ∈ s.scopeMap
  under : ∀ x, H.under x → x ∈ s.scopeMap

/-- **Two that hold no fact in common are separate**: the premise of the frame lemma, for every pair at once. -/
theorem separate_of (none_ : ∀ f : Fact, f.In s → C.Guards f → ¬ H.Guards f) (stood : C.Stood s) (stood' : H.Stood s) (aside : Aside_ C v)
    (seat : ∃ (f : Fact) (z : ScopeOccurrenceId), f.In s ∧ H.Guards f ∧ f.place = some z ∧ Above z σ) : Separate s C H v σ := by
  have room : ∀ {z}, z ∈ s.scopeMap → ∃ r, (Fact.room z r).In s := fun stands => Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  refine ⟨fun id has => ⟨fun holds => ?_, stood.occ id has⟩, fun z has => ⟨stood.rooms z has, fun x holds above => ?_⟩, fun x has => ⟨stood.under x has, fun above => ?_, fun id holds above => ?_, fun y holds => ⟨fun above => ?_, fun above => ?_⟩⟩, fun k has => ?_, fun k has f there keyed z x at_ holds above => ?_⟩
  · obtain ⟨o, found⟩ := Option.ne_none_iff_exists'.mp (stood.occ id has)
    exact none_ (.record id o) found (.inl ⟨id, has, rfl⟩) (.inl ⟨id, holds, rfl⟩)
  · obtain ⟨r, found⟩ := room (stood.rooms z has)
    exact none_ (.room z r) found (.inr (.inl ⟨z, has, rfl⟩)) (.inr (.inr (.inl ⟨z, x, holds, .inl rfl, above⟩)))
  · obtain ⟨f, z, there, held, at_, near⟩ := seat
    exact none_ f there (.inr (.inr (.inl ⟨z, x, has, .inl at_, List.IsSuffix.trans above near⟩))) held
  · obtain ⟨o, found⟩ := Option.ne_none_iff_exists'.mp (stood'.occ id holds)
    exact none_ (.record id o) found (.inr (.inr (.inl ⟨_, x, has, .inl rfl, above⟩))) (.inl ⟨id, holds, rfl⟩)
  · obtain ⟨r, found⟩ := room (stood.under x has)
    exact none_ (.room x r) found (.inr (.inr (.inl ⟨x, x, has, .inl rfl, List.suffix_rfl⟩))) (.inr (.inr (.inl ⟨x, y, holds, .inl rfl, above⟩)))
  · obtain ⟨r, found⟩ := room (stood'.under y holds)
    exact none_ (.room y r) found (.inr (.inr (.inl ⟨y, x, has, .inl rfl, above⟩))) (.inr (.inr (.inl ⟨y, y, holds, .inl rfl, List.suffix_rfl⟩)))
  · have off : ∀ {k'}, Below v k' → k ≠ k' := fun below same => aside k has (same ▸ below)
    exact ⟨off (Below.refl _), fun i => ⟨off (below_token v i), off (below_signal v i)⟩⟩
  · exact none_ f there (.inr (.inr (.inr ⟨k, has, keyed⟩))) (.inr (.inr (.inl ⟨z, x, holds, .inl at_, above⟩)))

/-- **It is kept by any step or stretch that hands on only what it took**, and by no word on any other holder: what is new holds, of what stood, only what one of those taken held, and no
two of the new hold the same. -/
theorem Exclusive.next {ι : Type} {stands stands' : ι → Prop} {hold hold' : ι → Hold} {taken : ι → Prop} (alone : Exclusive stands hold s)
    (each : ∀ i, stands' i → (stands i ∧ ¬ taken i ∧ hold' i = hold i ∧ ∀ f, (hold i).Guards f → (f.In s ↔ f.In t)) ∨ ¬ stands i ∧ ∀ f : Fact, f.In s → (hold' i).Guards f → ∃ k, taken k ∧ stands k ∧ (hold k).Guards f)
    (births : ∀ i j, stands' i → stands' j → ¬ stands i → ¬ stands j → i ≠ j → ∀ f : Fact, f.In t → (hold' i).Guards f → ¬ (hold' j).Guards f) : Exclusive stands' hold' t := by
  have mixed : ∀ {i j}, (stands i ∧ ¬ taken i ∧ hold' i = hold i ∧ ∀ f, (hold i).Guards f → (f.In s ↔ f.In t)) → (∀ f : Fact, f.In s → (hold' j).Guards f → ∃ k, taken k ∧ stands k ∧ (hold k).Guards f) → ∀ f : Fact, f.In t → (hold' i).Guards f → ¬ (hold' j).Guards f :=
    fun {i j} ⟨old, free, same, kept⟩ new f there mine yours => by
      rw [same] at mine
      have before := (kept f mine).mpr there
      obtain ⟨k, took, stood, held⟩ := new f before yours
      exact alone i k old stood (fun is_ => free (is_ ▸ took)) f before mine held
  intro i j one two other f there mine yours
  rcases each i one with old | new <;> rcases each j two with old' | new'
  · have same := old.2.2.1; have same' := old'.2.2.1
    rw [same] at mine; rw [same'] at yours
    exact alone i j old.1 old'.1 other f ((old.2.2.2 f mine).mpr there) mine yours
  · exact mixed old new'.2 f there mine yours
  · exact mixed old' new.2 f there yours mine
  · exact births i j one two new.1 new'.1 other f there mine yours

end K5bFrame

#print axioms K5bFrame.lasts_over
#print axioms K5bFrame.separate_of
#print axioms K5bFrame.Exclusive.next
