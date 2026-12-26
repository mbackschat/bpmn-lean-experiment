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
public import Placing
public import Strands
import all Strands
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
import all Placing

/-!
# Spike (K5b, sixteenth pilot): claims that say what they read, steps that say what they change

A state is read as a set of facts, a cell with what it holds. Four functions on facts, total by matching, say where a fact is, which occurrences it names, under which
key it stands and which scope occurrence it is about. A thing that waits has a holding. A claim reads the facts its holding guards; a step says one sentence of every
fact it changes. `untouched` is the one lemma between them.
-/

@[expose] public section

namespace K5bFrame

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bClosers K5bGeneral K5bAlways
open K5bStrands (Below)

local instance waitsFraming : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {σ x y z : ScopeOccurrenceId}

/-- What a state holds, piece by piece. -/
inductive Fact where
  | token (key : UnitKey) (token : Token)
  | signal (key : UnitKey) (signal : Signal)
  | ran (key : UnitKey)
  | record (id : OccurrenceId) (o : Occurrence)
  | room (z : ScopeOccurrenceId) (r : ScopeOccurrence)
  | item (key : ItemKey) (item : OpenItem)
  | parked (id : OccurrenceId) (flow : FlowId)
  | held (id : OccurrenceId) (r : HeldEntry)
  | loop (id : OccurrenceId)
  | mark (z : ScopeOccurrenceId)

def Fact.In (s : State) : Fact → Prop
  | .token k one => s.queuedTokens[k]? = some one
  | .signal k one => s.queuedSignals[k]? = some one
  | .ran k => s.transitions[k]? ≠ none
  | .record id o => s.occurrenceMap[id]? = some o
  | .room z r => s.scopeMap[z]? = some r
  | .item k one => s.openItems[k]? = some one
  | .parked id flow => s.slots.parkedMap[id]? = some flow
  | .held id r => s.slots.heldMap[id]? = some r
  | .loop id => s.slots.multiInstanceMap[id]? ≠ none
  | .mark z => s.interrupted[z]? ≠ none

def Fact.place : Fact → Option ScopeOccurrenceId
  | .token _ one => some one.busyScope
  | .signal _ one => home one
  | .ran _ | .mark _ => none
  | .record id _ | .parked id _ | .held id _ | .loop id => some id.scope
  | .room z _ => some z
  | .item k _ => some k.occurrence.scope

def Fact.Names (id : OccurrenceId) : Fact → Prop
  | .token _ _ | .ran _ | .mark _ => False
  | .signal _ one => names one = some id
  | .record id' _ | .parked id' _ | .held id' _ | .loop id' => id' = id
  | .room _ r => r.occurrence = some id
  | .item k one => k.occurrence = id ∨ one.attachedTo = some id

def Fact.key : Fact → Option UnitKey
  | .token k _ | .signal k _ | .ran k => some k
  | _ => none

/-- The scope occurrence a fact is about. -/
def Fact.self : Fact → Option ScopeOccurrenceId
  | .room z _ | .mark z => some z
  | _ => none

/-- **What a thing that waits has**: for itself occurrences, all that lies in some scope occurrences, and its key; and the scope occurrences whose standing it relies on,
which others may rely on too. -/
structure Hold where
  occ : OccurrenceId → Prop
  rooms : ScopeOccurrenceId → Prop
  under : ScopeOccurrenceId → Prop
  key : UnitKey → Prop

def Hold.Guards (H : Hold) (f : Fact) : Prop :=
  (∃ id, H.occ id ∧ f.Names id) ∨ (∃ z, H.rooms z ∧ f.self = some z) ∨ (∃ z x, H.under x ∧ (f.place = some z ∨ ∃ id, f.Names id ∧ id.scope = z) ∧ Above z x) ∨ ∃ k, H.key k ∧ f.key = some k

/-- Where a step that works at `σ` and holds `H` may change something. -/
def Hold.Reaches (H : Hold) (s : State) (σ z : ScopeOccurrenceId) : Prop :=
  (∀ y ∈ s.scopeMap, Above z y → Above σ y) ∨ (∃ id, H.occ id ∧ ∀ y ∈ s.scopeMap, Above z y → Above id.scope y) ∨ ∃ x, H.under x ∧ Above z x

theorem below_token (v : UnitKey) (i : Nat) : Below v (v.tokenUnit i) := ⟨rfl, List.suffix_cons _ _⟩
theorem below_signal (v : UnitKey) (i : Nat) : Below v (v.signalUnit i) := ⟨rfl, List.suffix_cons _ _⟩
theorem below_child {v k : UnitKey} (one : k = v ∨ ∃ i, k = v.tokenUnit i ∨ k = v.signalUnit i) : Below v k := by
  rcases one with rfl | ⟨i, rfl | rfl⟩
  · exact .refl _
  · exact below_token v i
  · exact below_signal v i

/-- A scope occurrence that belongs to a step or a stretch: an occurrence it holds owns it, or it may end with one. -/
def Owned_ (s : State) (H : Hold) (z : ScopeOccurrenceId) : Prop :=
  ∃ r, s.scopeMap[z]? = some r ∧ ((∃ id, r.occurrence = some id ∧ H.occ id) ∨ ∃ x, H.under x ∧ Above z x)

/-- A scope occurrence that a step under `v`, or one it set off, has made. What waits under its finish root waits below `v`. -/
def Made (v : UnitKey) (z : ScopeOccurrenceId) : Prop := ∃ (parent : ScopeOccurrenceId) (e : ElementId) (u : UnitKey) (i : Nat), z = parent.child e (.fresh u i) ∧ Below v u

theorem Made.finish {z : ScopeOccurrenceId} {e : ElementId} {n : Nat} {k : UnitKey} (made : Made v z) (keyed : UnitKey.finishUnit? z e n = some k) : Below v k := by
  obtain ⟨_, _, u, i, rfl, below⟩ := made
  simp only [UnitKey.finishUnit?, ScopeOccurrenceId.child_segments, Option.some.injEq] at keyed
  exact keyed ▸ below.trans ⟨rfl, List.suffix_cons _ _⟩

/-- **A key by a group root**: what a loop queues to finish waits under a root that names the loop's own scope occurrence, not the unit that queued it. -/
def Grouped (s : State) (H : Hold) (k : UnitKey) : Prop := ∃ z e n, Owned_ s H z ∧ UnitKey.finishUnit? z e n = some k

/-- No finish root is a key of another sort. -/
theorem token_ungrouped {H : Hold} {p : UnitKey} {i : Nat} : ¬ Grouped s H (p.tokenUnit i) := fun ⟨_, _, _, _, keyed⟩ => by
  rcases Laws.State.finishUnit_shape keyed with ⟨_, _, same⟩ | ⟨_, same⟩
  · exact UnitStep.noConfusion (UnitKey.push_inj.mp same).2
  · exact absurd (congrArg (·.path) same) (by simp [UnitKey.tokenUnit, UnitKey.push, UnitKey.ofRoot])

theorem idle_ungrouped {H : Hold} {z : ScopeOccurrenceId} {k : UnitKey} (unit : UnitKey.idleUnit? z = some k) : ¬ Grouped s H k := fun ⟨_, _, _, _, keyed⟩ => by
  rcases Laws.State.finishUnit_shape keyed with ⟨_, _, same⟩ | ⟨_, same⟩ <;> rcases K5bLanes.idleUnit_shape unit with ⟨_, _, same'⟩ | ⟨_, same'⟩ <;> rw [← same] at same'
  · exact UnitStep.noConfusion (UnitKey.push_inj.mp same').2
  · exact absurd (congrArg (·.path) same') (by simp [UnitKey.push, UnitKey.ofRoot])
  · exact absurd (congrArg (·.path) same') (by simp [UnitKey.push, UnitKey.ofRoot])
  · exact absurd (congrArg (·.root) same') (by simp [UnitKey.ofRoot])

/-- What a step says of a fact it changes: it names only what the step holds or what is new, it lies where the step works, and its key is the step's own or below it, or a group root of a
scope occurrence that belongs to the step, unless it went with all that lies in a scope occurrence the step holds. -/
def Says (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) (s : State) (f : Fact) : Prop :=
  (∀ id, f.Names id → H.occ id ∨ s.occurrenceMap[id]? = none ∧ H.Reaches s σ id.scope) ∧ (∀ z, f.self = some z → z ∉ s.scopeMap ∨ ∃ x, H.under x ∧ Above z x) ∧
    (∀ z, f.place = some z → H.Reaches s σ z) ∧ ∀ k, f.key = some k → Below v k ∨ (∃ (g : Fact) (z x : ScopeOccurrenceId), g.In s ∧ g.key = some k ∧ g.place = some z ∧ H.under x ∧ Above z x) ∨ Grouped s H k

/-- **What a step says**: one sentence on every fact it changes, and that it made the scope occurrences that are new. -/
structure Step_ (H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) (s t : State) : Prop where
  changes : ∀ f : Fact, ¬ (f.In s ↔ f.In t) → Says H v σ s f
  made : ∀ z, z ∈ t.scopeMap → z ∈ s.scopeMap ∨ Made v z

/-- **Two holdings are separate**, the second one's step at `σ` under `v`. -/
structure Separate (s : State) (C H : Hold) (v : UnitKey) (σ : ScopeOccurrenceId) : Prop where
  occ : ∀ id, C.occ id → ¬ H.occ id ∧ s.occurrenceMap[id]? ≠ none
  rooms : ∀ z, C.rooms z → z ∈ s.scopeMap ∧ ∀ x, H.under x → ¬ Above z x
  under : ∀ x, C.under x → x ∈ s.scopeMap ∧ ¬ Above σ x ∧ (∀ id, H.occ id → ¬ Above id.scope x) ∧ ∀ y, H.under y → ¬ Above x y ∧ ¬ Above y x
  key : ∀ k, C.key k → ¬ Below v k ∧ ¬ Grouped s H k
  /-- What waits under the first one's key is not in what the second one may end. -/
  seat : ∀ k, C.key k → ∀ f : Fact, f.In s → f.key = some k → ∀ z x, f.place = some z → H.under x → ¬ Above z x

/-- **The frame lemma.** What a holding guards is as it was after any step separate from it. No clause per part of the state, per claim or per kind. -/
theorem untouched {C H : Hold} (step : Step_ H v σ s t) (apart : Separate s C H v σ) {f : Fact} (guarded : C.Guards f) : f.In s ↔ f.In t := by
  refine Classical.byContradiction fun changed => ?_
  obtain ⟨names_, self_, place_, key_⟩ := step.changes f changed
  have out : ∀ {z x}, C.under x → H.Reaches s σ z → ¬ Above z x := fun {z x} has reaches above => by
    obtain ⟨stands, out, beside, sub⟩ := apart.under x has
    rcases reaches with near | ⟨id, holds, near⟩ | ⟨y, holds, inside⟩
    · exact out (near x stands above)
    · exact beside id holds (near x stands above)
    · exact (above_linear above inside).elim (sub y holds).1 (sub y holds).2
  rcases guarded with ⟨id, has, named⟩ | ⟨z, has, about⟩ | ⟨z, x, has, at_ | ⟨id, named, rfl⟩, above⟩ | ⟨k, has, keyed⟩
  · exact (names_ id named).elim (apart.occ id has).1 fun new => (apart.occ id has).2 new.1
  · exact (self_ z about).elim (fun new => new (apart.rooms z has).1) fun ⟨x, holds, above⟩ => (apart.rooms z has).2 x holds above
  · exact out has (place_ z at_) above
  · exact (names_ id named).elim (fun holds => (apart.under x has).2.2.1 id holds above) fun new => out has new.2 above
  · rcases key_ k keyed with below | ⟨g, z, x, there, keyed, at_, holds, above⟩ | grouped
    · exact (apart.key k has).1 below
    · exact apart.seat k has g there keyed z x at_ holds above
    · exact (apart.key k has).2 grouped

/-- **What a claim owes, once**: it reads only what its holding guards. -/
def Local_ (Base : State → Prop) (H : Hold) (P : State → Prop) : Prop := ∀ s t, Base s → Base t → (∀ f, H.Guards f → (f.In s ↔ f.In t)) → P s → P t

/-- **What a kind of step owes, once**, is `Step_`; and then every claim lasts beside every step. -/
theorem lasts {Base : State → Prop} {C H : Hold} {P : State → Prop} (claim : Local_ Base C P) (one : Base s) (two : Base t) (step : Step_ H v σ s t) (apart : Separate s C H v σ) (here : P s) : P t :=
  claim s t one two (fun _ guarded => untouched step apart guarded) here

end K5bFrame

#print axioms K5bFrame.untouched
