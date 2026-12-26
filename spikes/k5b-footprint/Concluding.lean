module
public import Joiner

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
import all Walking
import all Scribes
import all Splitter
import all Accuracy
import all Kernel.Laws.Step.Opening
import all Kernel.Proofs.Concurrency.Agreement
import all Kernel.Proofs.Concurrency.Unframed
import all Init.Data.List.Sort.Basic
import all Init.WF
import all Init.Core
import all Init.Data.Array.Basic
import all Init.Data.BitVec.Basic
import all Init.Data.BitVec.BasicAux
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Lemmas
import all Init.Data.Char.Basic
import all Init.Data.Char.Lemmas
import all Init.Data.Char.Order
import all Init.Data.Char.Ordinal
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Bitwise
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Iterate
import all Init.Data.Fin.Lemmas
import all Init.Data.Fin.Log2
import all Init.Data.Fin.OverflowAware
import all Init.Data.Int.Basic
import all Init.Data.Int.Order
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Combinators
import all Init.Data.Iterators.Combinators.Append
import all Init.Data.Iterators.Combinators.Attach
import all Init.Data.Iterators.Combinators.FilterMap
import all Init.Data.Iterators.Combinators.FlatMap
import all Init.Data.Iterators.Combinators.Monadic
import all Init.Data.Iterators.Combinators.Monadic.Append
import all Init.Data.Iterators.Combinators.Monadic.Attach
import all Init.Data.Iterators.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Combinators.Monadic.FlatMap
import all Init.Data.Iterators.Combinators.Monadic.Take
import all Init.Data.Iterators.Combinators.Monadic.ULift
import all Init.Data.Iterators.Combinators.Take
import all Init.Data.Iterators.Combinators.ULift
import all Init.Data.Iterators.Consumers
import all Init.Data.Iterators.Consumers.Access
import all Init.Data.Iterators.Consumers.Collect
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Iterators.Consumers.Monadic
import all Init.Data.Iterators.Consumers.Monadic.Access
import all Init.Data.Iterators.Consumers.Monadic.Collect
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Iterators.Consumers.Monadic.Partial
import all Init.Data.Iterators.Consumers.Monadic.Total
import all Init.Data.Iterators.Consumers.Partial
import all Init.Data.Iterators.Consumers.Stream
import all Init.Data.Iterators.Consumers.Total
import all Init.Data.Iterators.Internal
import all Init.Data.Iterators.Internal.LawfulMonadLiftFunction
import all Init.Data.Iterators.Lemmas
import all Init.Data.Iterators.Lemmas.Basic
import all Init.Data.Iterators.Lemmas.Combinators
import all Init.Data.Iterators.Lemmas.Combinators.Append
import all Init.Data.Iterators.Lemmas.Combinators.Attach
import all Init.Data.Iterators.Lemmas.Combinators.FilterMap
import all Init.Data.Iterators.Lemmas.Combinators.FlatMap
import all Init.Data.Iterators.Lemmas.Combinators.Monadic
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.Append
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.Attach
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.Take
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.ULift
import all Init.Data.Iterators.Lemmas.Combinators.Take
import all Init.Data.Iterators.Lemmas.Combinators.ULift
import all Init.Data.Iterators.Lemmas.Consumers
import all Init.Data.Iterators.Lemmas.Consumers.Access
import all Init.Data.Iterators.Lemmas.Consumers.Collect
import all Init.Data.Iterators.Lemmas.Consumers.Loop
import all Init.Data.Iterators.Lemmas.Consumers.Monadic
import all Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import all Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop
import all Init.Data.Iterators.Lemmas.Monadic.Basic
import all Init.Data.Iterators.Lemmas.Producers
import all Init.Data.Iterators.Lemmas.Producers.List
import all Init.Data.Iterators.Lemmas.Producers.Monadic
import all Init.Data.Iterators.Lemmas.Producers.Monadic.List
import all Init.Data.Iterators.PostconditionMonad
import all Init.Data.Iterators.Producers
import all Init.Data.Iterators.Producers.List
import all Init.Data.Iterators.Producers.Monadic
import all Init.Data.Iterators.Producers.Monadic.List
import all Init.Data.Iterators.ToIterator
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.List.Impl
import all Init.Data.List.Lex
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Bitwise.Lemmas
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Div.Lemmas
import all Init.Data.Option.Basic
import all Init.Data.Ord
import all Init.Data.Ord.Array
import all Init.Data.Ord.Basic
import all Init.Data.Ord.BitVec
import all Init.Data.Ord.SInt
import all Init.Data.Ord.String
import all Init.Data.Ord.UInt
import all Init.Data.Ord.Vector
import all Init.Data.Order.Classes
import all Init.Data.Order.ClassesExtra
import all Init.Data.Order.Factories
import all Init.Data.Order.FactoriesExtra
import all Init.Data.Order.Lemmas
import all Init.Data.Order.LemmasExtra
import all Init.Data.Order.MinMaxOn
import all Init.Data.Order.Opposite
import all Init.Data.Order.Ord
import all Init.Data.Order.PackageFactories
import all Init.Data.Range.Basic
import all Init.Data.Range.Lemmas
import all Init.Data.Range.Polymorphic
import all Init.Data.Range.Polymorphic.Basic
import all Init.Data.Range.Polymorphic.BitVec
import all Init.Data.Range.Polymorphic.Char
import all Init.Data.Range.Polymorphic.Fin
import all Init.Data.Range.Polymorphic.GetElemTactic
import all Init.Data.Range.Polymorphic.Instances
import all Init.Data.Range.Polymorphic.Int
import all Init.Data.Range.Polymorphic.Internal.SignedBitVec
import all Init.Data.Range.Polymorphic.IntLemmas
import all Init.Data.Range.Polymorphic.Iterators
import all Init.Data.Range.Polymorphic.Lemmas
import all Init.Data.Range.Polymorphic.Map
import all Init.Data.Range.Polymorphic.Nat
import all Init.Data.Range.Polymorphic.NatLemmas
import all Init.Data.Range.Polymorphic.PRange
import all Init.Data.Range.Polymorphic.RangeIterator
import all Init.Data.Range.Polymorphic.SInt
import all Init.Data.Range.Polymorphic.Stream
import all Init.Data.Range.Polymorphic.UInt
import all Init.Data.Range.Polymorphic.UpwardEnumerable
import all Init.Data.Repr
import all Init.Data.Slice.Array
import all Init.Data.Slice.Array.Basic
import all Init.Data.Slice.Array.Iterator
import all Init.Data.Slice.Array.Lemmas
import all Init.Data.Slice.Basic
import all Init.Data.Slice.InternalLemmas
import all Init.Data.Slice.Lemmas
import all Init.Data.Slice.List
import all Init.Data.Slice.List.Basic
import all Init.Data.Slice.List.Iterator
import all Init.Data.Slice.List.Lemmas
import all Init.Data.Slice.Notation
import all Init.Data.Slice.Operations
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Lemmas.Basic
import all Init.Data.String.Lemmas.FindPos
import all Init.Data.String.Lemmas.Hashable
import all Init.Data.String.Lemmas.Intercalate
import all Init.Data.String.Lemmas.IsEmpty
import all Init.Data.String.Lemmas.Iter
import all Init.Data.String.Lemmas.Iterate
import all Init.Data.String.Lemmas.Length
import all Init.Data.String.Lemmas.Modify
import all Init.Data.String.Lemmas.Order
import all Init.Data.String.Lemmas.Pattern
import all Init.Data.String.Lemmas.Pattern.Basic
import all Init.Data.String.Lemmas.Pattern.Char
import all Init.Data.String.Lemmas.Pattern.Find
import all Init.Data.String.Lemmas.Pattern.Find.Basic
import all Init.Data.String.Lemmas.Pattern.Find.Char
import all Init.Data.String.Lemmas.Pattern.Find.Pred
import all Init.Data.String.Lemmas.Pattern.Find.String
import all Init.Data.String.Lemmas.Pattern.Memcmp
import all Init.Data.String.Lemmas.Pattern.Pred
import all Init.Data.String.Lemmas.Pattern.Split
import all Init.Data.String.Lemmas.Pattern.Split.Basic
import all Init.Data.String.Lemmas.Pattern.Split.Char
import all Init.Data.String.Lemmas.Pattern.Split.Pred
import all Init.Data.String.Lemmas.Pattern.String
import all Init.Data.String.Lemmas.Pattern.String.Basic
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
import all Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import all Init.Data.String.Lemmas.Pattern.TakeDrop
import all Init.Data.String.Lemmas.Pattern.TakeDrop.Basic
import all Init.Data.String.Lemmas.Pattern.TakeDrop.Char
import all Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import all Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Init.Data.String.Lemmas.Search
import all Init.Data.String.Lemmas.Slice
import all Init.Data.String.Lemmas.Splits
import all Init.Data.String.Lemmas.StringOrder
import all Init.Data.String.Lemmas.TakeDrop
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Macro
import all Init.Data.ToString.Name
import all Init.Data.UInt.Basic
import all Init.Data.UInt.BasicAux
import all Init.Data.UInt.Bitwise
import all Init.Data.UInt.IntToBitVec
import all Init.Data.UInt.Lemmas
import all Init.Data.UInt.Log2
import all Init.Data.Vector.Basic
import all Init.Prelude
import all Init.Util
import all Std.Data.DTreeMap.Basic
import all Std.Data.DTreeMap.Internal.Balanced
import all Std.Data.DTreeMap.Internal.Balancing
import all Std.Data.DTreeMap.Internal.Cell
import all Std.Data.DTreeMap.Internal.Def
import all Std.Data.DTreeMap.Internal.Lemmas
import all Std.Data.DTreeMap.Internal.Model
import all Std.Data.DTreeMap.Internal.Operations
import all Std.Data.DTreeMap.Internal.Ordered
import all Std.Data.DTreeMap.Internal.Queries
import all Std.Data.DTreeMap.Internal.WF.Defs
import all Std.Data.DTreeMap.Internal.WF.Lemmas
import all Std.Data.DTreeMap.Internal.Zipper
import all Std.Data.ExtDTreeMap.Basic
import all Std.Data.ExtTreeMap.Basic
import all Std.Data.ExtTreeSet.Basic
import all Std.Data.TreeMap.Basic
import all Kernel.Admission.Data
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Check
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Concurrency
import all Kernel.Admission.Flow.Level
import all Kernel.Admission.Flow.Order
import all Kernel.Admission.Listeners
import all Kernel.Admission.MultiInstance
import all Kernel.Admission.Profile
import all Kernel.Admission.Propagation
import all Kernel.Admission.Scopes
import all Kernel.Admission.Subscriptions
import all Kernel.Admission.Subscriptions.Starts
import all Kernel.Admission.Work
import all Kernel.Admission.Work.Decision
import all Kernel.AdmissionRegistry
import all Kernel.Feature.Compensation.Kept
import all Kernel.Feature.Correlation
import all Kernel.Feature.Data.Juel
import all Kernel.Feature.Data.Juel.Coercion
import all Kernel.Feature.Decision
import all Kernel.Feature.Flow.Reach
import all Kernel.Feature.Listeners
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Work.UserTask
import all Kernel.IL.Footprint
import all Kernel.IL.Paths
import all Kernel.IL.Reads
import all Kernel.IL.Timer
import all Kernel.IL.Types.Decision
import all Kernel.IL.Types.Expression
import all Kernel.IL.Types.Jobs
import all Kernel.IL.Types.Juel
import all Kernel.IL.Types.Lexical
import all Kernel.IL.Types.Message
import all Kernel.IL.Types.MultiInstance
import all Kernel.IL.Types.Options
import all Kernel.IL.Types.Recurrence
import all Kernel.IL.Types.Reference
import all Kernel.IL.Types.Work
import all Kernel.IL.Values
import all Kernel.State.CallDepth
import all Kernel.State.Called
import all Kernel.State.Criteria
import all Kernel.State.Crossing
import all Kernel.State.Failure
import all Kernel.State.Fired
import all Kernel.State.Input
import all Kernel.State.Issue
import all Kernel.State.Journal
import all Kernel.State.Key
import all Kernel.State.KeyOrder
import all Kernel.State.Map
import all Kernel.State.MultiInstanceRun
import all Kernel.State.Occurrence
import all Kernel.State.Raise
import all Kernel.State.Range
import all Kernel.State.Reach
import all Kernel.State.Rename
import all Kernel.State.Request
import all Kernel.State.Root
import all Kernel.State.Signal
import all Kernel.State.Slots
import all Kernel.State.Summarized
import all Kernel.State.Touched
import all Kernel.State.Values
import all Kernel.State.Variables
import all Kernel.Step.Budget
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Step.Deferred
import all Kernel.Step.Idle
import all Kernel.Step.Inputs
import all Kernel.Step.Jobs
import all Kernel.Step.OfferQueue
import all Kernel.Step.Root
import all Squares
import all Going
import all Running
import all Stepping
import all Splitting
import all Resting
import all Opening
import all Serving
import all Stands
import all Bound
import all Persisting
import all Completed
import all Kernel.Laws.Step.Inputs
import all Onward
import all Committing
import all Deciding
import all Arriving
import all Kernel.Proofs.State
import all Kernel.Laws.Step.Compacted
import all Enduring
import all Always
import all Shifting
import all Acting
import all Freely
import all Family
import all Parking
import all Leaving
import all Joining
import all Joiner

/-!
# Spike (K5b, twelfth pilot): the class of `Joiner`'s program, and that two orders agree

Each flow leads to one kind. The one path to each Sub-Process is told by the key its token waits under, so two that complete write apart.
-/

@[expose] public section

namespace K5bJoiner

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bThroughs K5bClosers K5bAlways
open Kernel.Feature.Flow (queued)


local instance waitsConcluding : Waits := .all

def Loose (_ : ElementId) : Prop := False
def opens (e : ElementId) : Prop := e = ⟨"SY"⟩ ∨ e = ⟨"SZ"⟩
def goes (e : ElementId) (flows : List FlowId) : Prop := e = ⟨"J"⟩ ∧ (flows = [] ∨ flows = [⟨"f5"⟩])

def late : List FlowId := [⟨"f3"⟩, ⟨"f4"⟩, ⟨"f5"⟩, ⟨"g1"⟩, ⟨"g2"⟩]

/-- Which flow waits under which key. -/
def Track (key : UnitKey) (flow : FlowId) : Prop := flow = ⟨"f0"⟩ ∧ key = key0 ∨ flow = ⟨"f1"⟩ ∧ key = key0.tokenUnit 0 ∨ flow = ⟨"f2"⟩ ∧ key = key0.tokenUnit 1 ∨ flow ∈ late

/-- Which Sub-Process completes under which key. -/
def Site (w : UnitKey) (o : Occurrence) : Prop := o.element = ⟨"Y"⟩ ∧ w = (key0.tokenUnit 0).push (.idle 2) ∨ o.element = ⟨"Z"⟩ ∧ w = (key0.tokenUnit 1).push (.idle 2)

def Cls (s : State) : K5bAlways.Thing → Prop
  | .token key token => ∃ flow σ source, token = .flow flow σ source ∧ Track key flow
  | .signal key signal => (∃ (p : UnitKey) (i : Nat), key = p.signalUnit i) ∧ Beginning opens s (.signal key signal) ∨ Departing at_ goes s (.signal key signal)
  | .room y entry => ∃ w o, Room at_ Loose y entry w o s ∧ Site w o
  | .arrival id flow => Arrived_ (Meets at_ goes) s (.arrival id flow)

theorem keeps : Keeps at_ Loose Cls := fun {s t _ _ _ _ _ th} always always' moved there other claim => by
  cases th with
  | token key token => exact claim
  | signal key signal => exact claim.imp (And.imp_right (beginning_keeps always always' moved there other)) (departing_keeps always always' moved there other)
  | room y entry =>
    obtain ⟨w, o, room, inside⟩ := claim
    obtain ⟨keyless, ends⟩ := moved.others _ there other
    exact ⟨w, o, room.moved there.1 moved (fun same => keyless (by subst same; exact room.unit)) (ends _ room.owner), inside⟩
  | arrival id flow => exact arrived_keeps always always' moved there other claim

theorem names_issued : Named Cls := fun s key signal claim id names_ => by
  rcases claim with ⟨_, e, scope, rfl, _⟩ | ⟨_, o, flows, rfl, _, issued, _⟩
  · cases names_
  · exact Option.some.inj names_ ▸ issued

theorem lands_late {v : UnitKey} {flows : List FlowId} (all : ∀ flow ∈ flows, flow ∈ late) : Lands Cls v flows := fun _ σ source _ flow found => ⟨flow, σ, source, rfl, .inr (.inr (.inr (all flow (List.mem_of_getElem? found))))⟩

theorem lands_split : Lands Cls key0 [⟨"f1"⟩, ⟨"f2"⟩] := fun _ σ source i flow found => by
  refine ⟨flow, σ, source, rfl, ?_⟩
  match i, found with
  | 0, found => cases found; exact .inr (.inl ⟨rfl, rfl⟩)
  | 1, found => cases found; exact .inr (.inr (.inl ⟨rfl, rfl⟩))

/-! ## The program's elements -/

theorem joins_J : Joins at_ ⟨"J"⟩ (header "J" "parallelGateway") joint "parallelGateway" where
  declared := by rw [named]; rfl
  kind := rfl
  several := by decide
  typed := typed_ _ _ (by decide +kernel)
  unmarked := by rw [named]; rfl
  quiet := no_terminate _
  ends := fun flow inside => by
    rw [named]
    have : flow ∈ ([⟨"f3"⟩, ⟨"f4"⟩] : List FlowId) := inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> rfl
  once := by decide

theorem meets_J : Meets at_ goes ⟨"J"⟩ := ⟨_, _, _, joins_J, ⟨rfl, .inl rfl⟩, ⟨rfl, .inr rfl⟩⟩

theorem leaves_J (flows : List FlowId) : Through at_ ⟨"J"⟩ "parallelGateway" (.flows flows) flows where
  typed := typed_ _ _ (by decide +kernel)
  declared := ⟨join, by rw [named]; rfl, rfl, rfl, .inl rfl⟩
  jobless := no_after _
  ordered := ordered_
  deaf := deaf
  unreleased := unreleased

theorem split_through : Passable at_ ⟨"P"⟩ "parallelGateway" (.flows [⟨"f1"⟩, ⟨"f2"⟩]) [⟨"f1"⟩, ⟨"f2"⟩] := ⟨through_of (e := split) rfl (by decide +kernel) rfl (.inl rfl), no_terminate _⟩

theorem ends_through {id flow : String} {parent : Option ElementId} (declared : program.element? ⟨id⟩ = some (ends id flow parent)) (typed : (program.sourceType? ⟨id⟩ == some "endEvent") = true) : Passable at_ ⟨id⟩ "endEvent" (.flows []) [] :=
  ⟨through_of (e := ends id flow parent) declared typed rfl (.inl rfl), no_terminate _⟩

theorem last_send (id flow : String) (parent : Option ElementId) (v : UnitKey) (scope : ScopeOccurrenceId) (incoming : FlowId) (declared : program.element? ⟨id⟩ = some (ends id flow parent)) (u : State) (unframed : program.framesElement (ends id flow parent) = false) :
    Sends at_ (.flows []) (begunTask v incoming ⟨id⟩ scope) u := end_sends (by rw [named]; exact declared) rfl rfl rfl (by rw [named]; exact unframed)

theorem starts_through {id flow : String} {parent : Option ElementId} (declared : program.element? ⟨id⟩ = some (begins id flow parent)) (typed : (program.sourceType? ⟨id⟩ == some "startEvent") = true)
    (free : (([⟨flow⟩] : List FlowId).all (fun flow => (program.flow? flow).any (·.condition.isNone))) = true) : Passable at_ ⟨id⟩ "startEvent" .outgoing [⟨flow⟩] :=
  ⟨through_of (e := begins id flow parent) declared typed rfl (.inr ⟨rfl, free⟩), no_terminate _⟩

theorem nest_Y : Nesting at_ rooms ⟨"Y"⟩ (header_ "Y") (payload_ "SY" "a" true "f1" "f3") ⟨"SY"⟩ "subProcess" :=
  nesting_of (child := begins "SY" "g1" (some ⟨"Y"⟩)) (.inl rfl) rfl (by decide +kernel) rfl rfl rfl (by decide +kernel)
theorem nest_Z : Nesting at_ rooms ⟨"Z"⟩ (header_ "Z") (payload_ "SZ" "b" false "f2" "f4") ⟨"SZ"⟩ "subProcess" :=
  nesting_of (child := begins "SZ" "g2" (some ⟨"Z"⟩)) (.inr rfl) rfl (by decide +kernel) rfl rfl rfl (by decide +kernel)

theorem enterable {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nest : Nesting at_ rooms sub header payload start type_) : Enterable at_ Loose sub header payload start type_ := ⟨nest.plain, nest.typed, nest.unmarked, fun no => no, nest.child⟩

/-! ## Each kind -/

variable {s : State} {v : UnitKey} {σ : ScopeOccurrenceId} {source : Option FlowSource}

theorem ended_acts (good : Good at_ Cls s) {id flow : String} {parent : Option ElementId} (waits : s.queuedTokens[v]? = some (.flow ⟨flow⟩ σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (declared : program.element? ⟨id⟩ = some (ends id flow parent))
    (typed : (program.sourceType? ⟨id⟩ == some "endEvent") = true) (target : program.target? ⟨flow⟩ = some ⟨id⟩) (unframed : program.framesElement (ends id flow parent) = false) : Acts at_ Loose Cls v (.token v (.flow ⟨flow⟩ σ source)) s :=
  through_acts wired asked good waits unrun unseeded (by rw [named]; exact target) (ends_through declared typed) (by rw [named, declared]; rfl) (fun u => last_send id flow parent v σ _ declared u unframed) (lands_late fun _ no => nomatch no)

theorem to_ {flow id : String} (target : program.target? ⟨flow⟩ = some ⟨id⟩) : at_.program.target? ⟨flow⟩ = some ⟨id⟩ := by rw [named]; exact target

theorem split_sends_ (o : Occurrence) (is_ : o.element = ⟨"P"⟩) (came : o.incoming.isSome = true) (u : State) : Sends at_ (.flows [⟨"f1"⟩, ⟨"f2"⟩]) o u :=
  split_sends (header := header "P" "parallelGateway") (payload := { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩] }) (by rw [named, is_]; rfl) rfl (by decide) came

theorem acts_f0 (good : Good at_ Cls s) (waits : s.queuedTokens[key0]? = some (.flow ⟨"f0"⟩ σ source)) (unrun : s.transitions.contains (key0) = false) (unseeded : key0 ≠ .ofRoot .seed) : Acts at_ Loose Cls (key0) (.token (key0) (.flow ⟨"f0"⟩ σ source)) s :=
  through_acts wired asked good waits unrun unseeded (to_ rfl) split_through (by rw [named]; rfl) (fun u => split_sends_ _ rfl rfl u) lands_split

theorem begun_SY (t : State) (scope : ScopeOccurrenceId) (r : ScopeOccurrence) (rootless : scope ≠ State.root) (stands : t.scopeMap[scope]? = some r) (uncalled : r.calledInstance = none) : Cls t (.signal (v.signalUnit 0) (.begin (K5bBegun.asks ⟨"SY"⟩ scope))) :=
  .inl ⟨⟨v, 0, rfl⟩, _, scope, rfl, .inl rfl, rootless, r, stands, uncalled⟩

theorem room_SY (t : State) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (room : Room at_ Loose y entry ((key0.tokenUnit 0).push (.idle 2)) o t) (is_ : o.element = ⟨"Y"⟩) : Cls t (.room y entry) := ⟨_, o, room, .inl ⟨is_, rfl⟩⟩

theorem acts_f1 (good : Good at_ Cls s) (waits : s.queuedTokens[key0.tokenUnit 0]? = some (.flow ⟨"f1"⟩ σ source)) (unrun : s.transitions.contains (key0.tokenUnit 0) = false) (unseeded : key0.tokenUnit 0 ≠ .ofRoot .seed) : Acts at_ Loose Cls (key0.tokenUnit 0) (.token (key0.tokenUnit 0) (.flow ⟨"f1"⟩ σ source)) s :=
  nests_acts wired asked good names_issued waits unrun unseeded (to_ rfl) (enterable nest_Y) begun_SY room_SY

theorem begun_SZ (t : State) (scope : ScopeOccurrenceId) (r : ScopeOccurrence) (rootless : scope ≠ State.root) (stands : t.scopeMap[scope]? = some r) (uncalled : r.calledInstance = none) : Cls t (.signal (v.signalUnit 0) (.begin (K5bBegun.asks ⟨"SZ"⟩ scope))) :=
  .inl ⟨⟨v, 0, rfl⟩, _, scope, rfl, .inr rfl, rootless, r, stands, uncalled⟩

theorem room_SZ (t : State) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (room : Room at_ Loose y entry ((key0.tokenUnit 1).push (.idle 2)) o t) (is_ : o.element = ⟨"Z"⟩) : Cls t (.room y entry) := ⟨_, o, room, .inr ⟨is_, rfl⟩⟩

theorem acts_f2 (good : Good at_ Cls s) (waits : s.queuedTokens[key0.tokenUnit 1]? = some (.flow ⟨"f2"⟩ σ source)) (unrun : s.transitions.contains (key0.tokenUnit 1) = false) (unseeded : key0.tokenUnit 1 ≠ .ofRoot .seed) : Acts at_ Loose Cls (key0.tokenUnit 1) (.token (key0.tokenUnit 1) (.flow ⟨"f2"⟩ σ source)) s :=
  nests_acts wired asked good names_issued waits unrun unseeded (to_ rfl) (enterable nest_Z) begun_SZ room_SZ

theorem acts_f3 (good : Good at_ Cls s) (waits : s.queuedTokens[v]? = some (.flow ⟨"f3"⟩ σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : Acts at_ Loose Cls (v) (.token (v) (.flow ⟨"f3"⟩ σ source)) s :=
  parks_acts wired asked good names_issued waits unrun unseeded (to_ rfl) joins_J meets_J fun _ _ _ arrived => arrived

theorem acts_f4 (good : Good at_ Cls s) (waits : s.queuedTokens[v]? = some (.flow ⟨"f4"⟩ σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : Acts at_ Loose Cls (v) (.token (v) (.flow ⟨"f4"⟩ σ source)) s :=
  parks_acts wired asked good names_issued waits unrun unseeded (to_ rfl) joins_J meets_J fun _ _ _ arrived => arrived

theorem acts_f5 (good : Good at_ Cls s) (waits : s.queuedTokens[v]? = some (.flow ⟨"f5"⟩ σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : Acts at_ Loose Cls (v) (.token (v) (.flow ⟨"f5"⟩ σ source)) s :=
  ended_acts good (id := "E") (parent := none) waits unrun unseeded rfl (by decide +kernel) rfl (by decide +kernel)

theorem acts_g1 (good : Good at_ Cls s) (waits : s.queuedTokens[v]? = some (.flow ⟨"g1"⟩ σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : Acts at_ Loose Cls (v) (.token (v) (.flow ⟨"g1"⟩ σ source)) s :=
  ended_acts good (id := "SYE") (parent := some ⟨"Y"⟩) waits unrun unseeded rfl (by decide +kernel) rfl (by decide +kernel)

theorem acts_g2 (good : Good at_ Cls s) (waits : s.queuedTokens[v]? = some (.flow ⟨"g2"⟩ σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : Acts at_ Loose Cls (v) (.token (v) (.flow ⟨"g2"⟩ σ source)) s :=
  ended_acts good (id := "SZE") (parent := some ⟨"Z"⟩) waits unrun unseeded rfl (by decide +kernel) rfl (by decide +kernel)

theorem token_acts (good : Good at_ Cls s) {flow : FlowId} (waits : s.queuedTokens[v]? = some (.flow flow σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (track : Track v flow) : Acts at_ Loose Cls v (.token v (.flow flow σ source)) s := by
  rcases track with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | inside
  · exact acts_f0 good waits unrun unseeded
  · exact acts_f1 good waits unrun unseeded
  · exact acts_f2 good waits unrun unseeded
  · simp only [late, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl
    · exact acts_f3 good waits unrun unseeded
    · exact acts_f4 good waits unrun unseeded
    · exact acts_f5 good waits unrun unseeded
    · exact acts_g1 good waits unrun unseeded
    · exact acts_g2 good waits unrun unseeded

theorem acts_SY (good : Good at_ Cls s) (waits : s.queuedSignals[v]? = some (.begin (K5bBegun.asks ⟨"SY"⟩ σ))) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring at_ s' = false) (rootless : σ ≠ State.root) {r : ScopeOccurrence} (stands : s.scopeMap[σ]? = some r) (uncalled : r.calledInstance = none) :
    Acts at_ Loose Cls v (.signal v (.begin (K5bBegun.asks ⟨"SY"⟩ σ)) (batchOf v)) s :=
  begins_acts wired asked good waits unrun unseeded unoffered stands uncalled rootless (starts_through (id := "SY") (flow := "g1") (parent := some ⟨"Y"⟩) rfl (by decide +kernel) (by decide +kernel)) (fun u inner => start_sends (by rw [named]; rfl) rfl inner) (lands_late (flows := [⟨"g1"⟩]) (by simp [late]))

theorem acts_SZ (good : Good at_ Cls s) (waits : s.queuedSignals[v]? = some (.begin (K5bBegun.asks ⟨"SZ"⟩ σ))) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring at_ s' = false) (rootless : σ ≠ State.root) {r : ScopeOccurrence} (stands : s.scopeMap[σ]? = some r) (uncalled : r.calledInstance = none) :
    Acts at_ Loose Cls v (.signal v (.begin (K5bBegun.asks ⟨"SZ"⟩ σ)) (batchOf v)) s :=
  begins_acts wired asked good waits unrun unseeded unoffered stands uncalled rootless (starts_through (id := "SZ") (flow := "g2") (parent := some ⟨"Z"⟩) rfl (by decide +kernel) (by decide +kernel)) (fun u inner => start_sends (by rw [named]; rfl) rfl inner) (lands_late (flows := [⟨"g2"⟩]) (by simp [late]))

theorem leaves_lands (e : ElementId) (flows : List FlowId) (goes_ : goes e flows) : (∃ type_, Through at_ e type_ (.flows flows) flows) ∧ Lands Cls v (queued at_ false flows) := by
  obtain ⟨rfl, which⟩ := goes_
  refine ⟨⟨_, leaves_J flows⟩, ?_⟩
  rcases which with rfl | rfl
  · exact lands_late (flows := []) fun _ no => nomatch no
  · exact lands_late (flows := [⟨"f5"⟩]) (by simp [late])

theorem signal_acts (good : Good at_ Cls s) {signal : Signal} (waits : s.queuedSignals[v]? = some signal) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) : Acts at_ Loose Cls v (.signal v signal (batchOf v)) s := by
  rcases good.claims (.signal v signal) waits with ⟨⟨p, i, shape⟩, e, scope, rfl, inside, rootless, r, stands, uncalled⟩ | departs
  · have unoffered : ∀ s' : State, s'.issuing = v → offerFiring at_ s' = false := by rw [shape]; exact signalUnit_unoffered
    rcases inside with rfl | rfl
    · exact acts_SY good waits unrun unseeded unoffered rootless stands uncalled
    · exact acts_SZ good waits unrun unseeded unoffered rootless stands uncalled
  · exact departs_acts wired asked good waits unrun unseeded leaves_lands departs

theorem idle_acts (good : Good at_ Cls s) {entry : ScopeOccurrence} (idle : Idling s entry) (keyed : UnitKey.idleUnit? entry.id = some v) : Acts at_ Loose Cls v (.idle entry) s := by
  obtain ⟨w, o, room, site⟩ := good.claims (.room entry.id entry) ((show K5bAlways.Waits s (.idle entry) from idle).there good.always)
  obtain rfl : w = v := Option.some.inj (room.unit.symm.trans keyed)
  rcases site with ⟨is_, _⟩ | ⟨is_, _⟩
  · exact closes_acts wired asked good idle room (model_of (id := "Y") (start := "SY") (target := "a") (value := true) (incoming := "f1") (outgoing := "f3") rfl (by decide +kernel) (by decide +kernel) is_ room.begun room.role room.continues) (lands_late (flows := [⟨"f3"⟩]) (by simp [late]))
  · exact closes_acts wired asked good idle room (model_of (id := "Z") (start := "SZ") (target := "b") (value := false) (incoming := "f2") (outgoing := "f4") rfl (by decide +kernel) (by decide +kernel) is_ room.begun room.role room.continues) (lands_late (flows := [⟨"f4"⟩]) (by simp [late]))

/-! ## The class -/

open Kernel.Proofs.Concurrency.Bridge (Apart')

theorem apart_names {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String} {writes writes' : List (String × Value)} {flows flows' : List FlowId} (one : Model at_ o header payload type_ writes flows) (two : Model at_ o' header' payload' type' writes' flows')
    (differ : ∀ m ∈ payload.envelope.outputs, ∀ m' ∈ payload'.envelope.outputs, m.target ≠ m'.target) : Apart' (closerEffect o writes) (closerEffect o' writes') where
  footprint := fun cell => ⟨fun ⟨own, other⟩ => by
    rcases other with no | other
    · exact no
    · obtain ⟨a, among, named_⟩ := List.mem_map.mp own.2
      obtain ⟨b, among', named'⟩ := List.mem_map.mp other.2
      obtain ⟨m, inside, target⟩ := one.targets a among
      obtain ⟨m', inside', target'⟩ := two.targets b among'
      exact differ m inside m' inside' (target.trans (named_.trans (named'.symm.trans target'.symm))), fun no => no.2⟩
  handling := ⟨fun _ no => no.elim, fun _ no => no.elim⟩
  withdraws := fun _ _ => ⟨fun no => no.1.elim, fun no => no.1.elim⟩

theorem outputs_of {id start target incoming outgoing : String} {value : Bool} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId} (model : Model at_ o header payload type_ writes flows)
    (declared : program.element? ⟨id⟩ = some (writer id start target value incoming outgoing)) (is_ : o.element = ⟨id⟩) : ∀ m ∈ payload.envelope.outputs, m.target = target := fun m inside => by
  have found := model.declared
  rw [named, is_, declared, writer_eq] at found
  cases found
  rw [List.mem_singleton.mp inside]

theorem outputs_Y {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId} (model : Model at_ o header payload type_ writes flows) (is_ : o.element = ⟨"Y"⟩) : ∀ m ∈ payload.envelope.outputs, m.target = "a" :=
  outputs_of (id := "Y") (start := "SY") (value := true) (incoming := "f1") (outgoing := "f3") model rfl is_
theorem outputs_Z {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId} (model : Model at_ o header payload type_ writes flows) (is_ : o.element = ⟨"Z"⟩) : ∀ m ∈ payload.envelope.outputs, m.target = "b" :=
  outputs_of (id := "Z") (start := "SZ") (value := false) (incoming := "f2") (outgoing := "f4") model rfl is_

/-- The key a Sub-Process completes under says which it is. -/
theorem sited (good : Good at_ Cls s) {entry : ScopeOccurrence} (idle : Idling s entry) {o : Occurrence} (room : Room at_ Loose entry.id entry v o s) : Site v o := by
  obtain ⟨w, o', room', site⟩ := good.claims (.room entry.id entry) ((show K5bAlways.Waits s (.idle entry) from idle).there good.always)
  obtain rfl : w = v := Option.some.inj (room'.unit.symm.trans room.unit)
  have same : o'.id = o.id := Option.some.inj (room'.owner.symm.trans room.owner)
  have record := room'.record
  rw [same, room.record] at record
  cases record; exact site

theorem fair {entry entry' : ScopeOccurrence} {w : UnitKey} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String} {writes writes' : List (String × Value)} {flows flows' : List FlowId} (good : Good at_ Cls s) (idle : Idling s entry) (idle' : Idling s entry')
    (other : entry ≠ entry') (room : Room at_ Loose entry.id entry v o s) (room' : Room at_ Loose entry'.id entry' w o' s) (model : Model at_ o header payload type_ writes flows) (model' : Model at_ o' header' payload' type' writes' flows') : Apart' (closerEffect o writes) (closerEffect o' writes') := by
  have alone : v ≠ w := fun same => by
    subst same
    have := good.always.alone (a := .room entry.id entry) (b := .room entry'.id entry') ((show K5bAlways.Waits s (.idle entry) from idle).there good.always) ((show K5bAlways.Waits s (.idle entry') from idle').there good.always) room.unit room'.unit
    exact other (K5bAlways.Thing.room.inj this).2
  rcases sited good idle room with ⟨is_, key⟩ | ⟨is_, key⟩ <;> rcases sited good idle' room' with ⟨is', key'⟩ | ⟨is', key'⟩
  · exact (alone (key.trans key'.symm)).elim
  · exact apart_names model model' fun m inside m' inside' same => by rw [outputs_Y model is_ m inside, outputs_Z model' is' m' inside'] at same; revert same; decide
  · exact apart_names model model' fun m inside m' inside' same => by rw [outputs_Z model is_ m inside, outputs_Y model' is' m' inside'] at same; revert same; decide
  · exact (alone (key.trans key'.symm)).elim

theorem unoffered (s : State) (key : UnitKey) (signal : Signal) (claim : Cls s (.signal key signal)) : ∀ s' : State, s'.issuing = key → offerFiring at_ s' = false := by
  rcases claim with ⟨⟨p, i, rfl⟩, _⟩ | departs
  · exact signalUnit_unoffered
  · exact departs.1

theorem class_ : Whole_ at_ Loose Cls where
  keeps := keeps
  acts := fun {s e v} good waits keyed unrun unseeded => by
    cases e with
    | token key token =>
      obtain rfl : key = v := keyed
      obtain ⟨flow, σ, source, rfl, track⟩ := good.claims (.token key token) waits
      exact token_acts good waits unrun unseeded track
    | signal key signal batch =>
      obtain rfl : key = v := keyed
      obtain ⟨waits, rfl⟩ := waits
      exact signal_acts good waits unrun unseeded
    | idle entry => exact idle_acts good waits keyed
  fair := fair
  rooms := fun {s entry} good idle => by
    obtain ⟨w, o, room, _⟩ := good.claims (.room entry.id entry) ((show K5bAlways.Waits s (.idle entry) from idle).there good.always)
    exact ⟨w, o, room⟩
  fires := fun good ran => fires_good wired asked keeps good (fun _ _ _ arrived => arrived) unoffered (fun _ _ _ departs => .inr departs) ran

/-! ## Where the closure starts -/

theorem starts : Good at_ Cls first where
  always := {
    whole := whole
    rest := by rw [named]; exact rested
    tokenKeys := fun key token found => ⟨.ofRoot .input, 0, (token_only key token found).1⟩
    signalKeys := fun key signal found => (no_signals key signal found).elim
    marks := fun z => .inl (by rw [empty_of (m := first.interrupted) (by decide +kernel)]; simp) }
  claims := fun th there => by
    cases th with
    | token key token => obtain ⟨rfl, source, rfl⟩ := token_only key token there; exact ⟨_, _, source, rfl, .inl ⟨rfl, rfl⟩⟩
    | signal key signal => exact (no_signals key signal there).elim
    | room y entry => exact (there.2 (root_only y entry there.1).1).elim
    | arrival id flow =>
      have found : first.slots.parkedMap[id]? = some flow := there
      rw [empty_of (m := first.slots.parkedMap) (by decide +kernel)] at found; simp at found

open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Agreement Kernel.Proofs.Concurrency.Schedules in
/-- **Two orders agree** on the program's start, whose closure splits, enters and completes a writing Sub-Process on each side, and joins. -/
theorem joiner_agrees : ∀ (schedule schedule' : Sched), Claimed at_ schedule → Claimed at_ schedule' → ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
    MRuns Registry.hooks schedule (Metered.initial at_ begun) trace (.ok settled) → Laws.Step.closing program (pick opened).1 (.ok settled) = .ok left → Agrees Registry.hooks program at_ (pick opened).1 begun left schedule' :=
  K5bDue.agree_here asked_ (fun _ no => by cases no) opened_ok fun _ _ _ run closed => agrees_class wired asked class_ rfl starts run closed

end K5bJoiner

#print axioms K5bJoiner.class_
#print axioms K5bJoiner.joiner_agrees
#print axioms K5bJoiner.keeps
#print axioms K5bJoiner.token_acts
#print axioms K5bJoiner.signal_acts
#print axioms K5bJoiner.idle_acts
