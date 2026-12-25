module
public import Going
public import Squares
public import Queued
public import Scribes
public import Closers
public import Exits
public import Crossing
public import Walking
public import Swaps
public import Tying
public import Moves

public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing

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
import all Exchange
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

/-!
# Spike (K5b, eleventh pilot): every pair of claimed schedules agrees over one admitted program

The program of `Splitter`: a parallel split into two Sub-Processes that each write a variable. `splitter_agrees` is the conclusion of `ClosuresAgree` for
it and its start, for every two claimed schedules. What is decided here speaks of the program and of the one state its closure begins in (`Laid`,
`Along`); no state after that is run, and nothing is asked of the schedules.
-/

@[expose] public section

namespace K5bDue

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered
open Kernel.Proofs.Concurrency.Schedules Kernel.Proofs.Concurrency.Agreement K5bStrands

/-- **`closuresAgree_of_due` at one opening.** -/
theorem agree_here {program : Program} {before : Option State} {input : Input} {clocked start : State} (asks : Asked program) (ready : ∀ state, before = some state → Ready program state) (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    (general : ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State), MRuns Registry.hooks (due (Agreement.closureCtx Registry.hooks program input)) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) trace (.ok settled) →
      closing program clocked (.ok settled) = .ok left → Agreement.Agrees Registry.hooks program (Agreement.closureCtx Registry.hooks program input) clocked start left (due (Agreement.closureCtx Registry.hooks program input))) :
    ∀ (schedule schedule' : Sched), Claimed (closureCtx Registry.hooks program input) schedule → Claimed (closureCtx Registry.hooks program input) schedule' → ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns Registry.hooks schedule (Metered.initial (closureCtx Registry.hooks program input) start) trace (.ok settled) → closing program clocked (.ok settled) = .ok left →
      Agreement.Agrees Registry.hooks program (closureCtx Registry.hooks program input) clocked start left schedule' := by
  intro schedule schedule' claimed claimed' trace settled left run closed
  have named : (Agreement.closureCtx Registry.hooks program input).program = program := inputCtx_program
  have asks' : Asked (Agreement.closureCtx Registry.hooks program input).program := by rw [named]; exact asks
  have along := opening_along asks (fun _ given => ready _ given) opened
  have kernel := kernel_carries (hooks := Registry.hooks) (ctx := Agreement.closureCtx Registry.hooks program input) asks'.ordered
    (fun _ _ => settleCtx_orderInvariant asks.ordered)
  have free := any_carries (any_nesting asks')
  have start_ : SameBut (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) := rfl
  have contained : MRuns Registry.hooks (due (Agreement.closureCtx Registry.hooks program input))
      (Metered.initial (Agreement.closureCtx Registry.hooks program input) start) trace (.ok settled) := by
    rcases claimed with rfl | rfl
    · exact free.runs ⟨start_, along⟩ run
    · exact kernel.runs start_ run
  have general_ := general trace settled left contained closed
  rcases claimed' with rfl | rfl
  · exact general_.of_carries free ⟨start_, along⟩
  · exact general_.of_carries kernel start_

end K5bDue

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Agreement
open Kernel.Laws.State hiding ordered HangsOn Fired

local instance waitsDeciding : K5bAccuracy.Waits := .all

/-- **Every two claimed schedules agree** over an opening that leaves a state of a laid program's class. -/
theorem laid_agrees {program : Program} {before : Option State} {input : Input} {clocked start : State} {R opens : ElementId → Prop} {good : FlowId → Prop} (stage : Laws.AdmissionRegistry.StageOne program) (asks : K5bDue.Asked program)
    (ready : ∀ state, before = some state → K5bDue.Ready program state) (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    (laid : Laid (closureCtx Registry.hooks program input) R opens good) (along : Along (closureCtx Registry.hooks program input) R opens good { start with reporting := [] }) (sole : Sole { start with reporting := [] }) :
    ∀ (schedule schedule' : Sched), Claimed (closureCtx Registry.hooks program input) schedule → Claimed (closureCtx Registry.hooks program input) schedule' → ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns Registry.hooks schedule (Metered.initial (closureCtx Registry.hooks program input) start) trace (.ok settled) → closing program clocked (.ok settled) = .ok left →
      Agrees Registry.hooks program (closureCtx Registry.hooks program input) clocked start left schedule' :=
  K5bDue.agree_here asks ready opened fun _ _ _ run closed => agrees_laid (K5bAccuracy.wired_input stage) (by rw [inputCtx_program]; exact asks) laid inputCtx_program along sole run closed

end K5bLanes

namespace K5bSplitter

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bThroughs K5bClosers
open Kernel.Feature.Flow (queued)

local instance waitsDecided : Waits := .all

/-! ## The program is laid -/

def flowsOf (flow : FlowId) : Prop := flow ∈ program.flows.map (·.id)
def startsOf (e : ElementId) : Prop := e = ⟨"SY"⟩ ∨ e = ⟨"SZ"⟩

theorem last_Y : Through at_ ⟨"EY"⟩ "endEvent" (.flows []) [] ∧ Passing at_ rooms ⟨"EY"⟩ (ends "EY" "f3" none) [] :=
  ⟨through_of (e := ends "EY" "f3" none) rfl (by decide +kernel) rfl (.inl rfl), passing_one (e := ends "EY" "f3" none) rfl (by decide +kernel) (by decide)⟩
theorem last_Z : Through at_ ⟨"EZ"⟩ "endEvent" (.flows []) [] ∧ Passing at_ rooms ⟨"EZ"⟩ (ends "EZ" "f4" none) [] :=
  ⟨through_of (e := ends "EZ" "f4" none) rfl (by decide +kernel) rfl (.inl rfl), passing_one (e := ends "EZ" "f4" none) rfl (by decide +kernel) (by decide)⟩

theorem last_send (id flow : String) (parent : Option ElementId) (v : UnitKey) (scope : ScopeOccurrenceId) (incoming : FlowId) (declared : program.element? ⟨id⟩ = some (ends id flow parent)) (u : State) (unframed : program.framesElement (ends id flow parent) = false) :
    Sends at_ (.flows []) (begunTask v incoming ⟨id⟩ scope) u := end_sends (by rw [named]; exact declared) rfl rfl rfl (by rw [named]; exact unframed)

theorem room_Y : Passing at_ rooms ⟨"Y"⟩ (.scope (header_ "Y") (payload_ "SY" "a" true "f1" "f3")) [⟨"f3"⟩] := passing_one (e := writer "Y" "SY" "a" true "f1" "f3") rfl (by decide +kernel) (by decide)
theorem room_Z : Passing at_ rooms ⟨"Z"⟩ (.scope (header_ "Z") (payload_ "SZ" "b" false "f2" "f4")) [⟨"f4"⟩] := passing_one (e := writer "Z" "SZ" "b" false "f2" "f4") rfl (by decide +kernel) (by decide)

theorem homeward : Homeward at_ rooms := fun o inside begun role continues => by
  rcases inside with is_ | is_
  · exact ⟨_, _, _, _, _, model_of (id := "Y") (start := "SY") (target := "a") (value := true) (incoming := "f1") (outgoing := "f3") rfl (by decide +kernel) (by decide +kernel) is_ begun role continues, by rw [is_]; exact room_Y⟩
  · exact ⟨_, _, _, _, _, model_of (id := "Z") (start := "SZ") (target := "b") (value := false) (incoming := "f2") (outgoing := "f4") rfl (by decide +kernel) (by decide +kernel) is_ begun role continues, by rw [is_]; exact room_Z⟩

theorem every_flow {flow : FlowId} (inside : flow ∈ ([⟨"f1"⟩, ⟨"f2"⟩, ⟨"f3"⟩, ⟨"f4"⟩, ⟨"g1"⟩, ⟨"g2"⟩, ⟨"f0"⟩] : List FlowId)) : flowsOf flow := by
  unfold flowsOf program; simp only [List.map_cons, List.map_nil]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside ⊢
  rcases inside with h | h | h | h | h | h | h <;> simp [h]

/-- Where a flow of the program leads. -/
def Leads (flow : FlowId) : Prop := ∃ e, at_.program.target? flow = some e ∧
  ((∃ element type_ leave flows, Passes at_ rooms flowsOf e element type_ leave flows ∧ element.jobBefore = false ∧ ∀ v scope u, Sends at_ leave (begunTask v flow e scope) u) ∨ (∃ header payload start type_, Enters at_ rooms startsOf e header payload start type_) ∨ Halting at_ e)

theorem split_passes : Passes at_ rooms flowsOf ⟨"P"⟩ split "parallelGateway" (.flows [⟨"f1"⟩, ⟨"f2"⟩]) [⟨"f1"⟩, ⟨"f2"⟩] := ⟨split_through, split_passing, fun flow at_ => every_flow (by
  have : flow ∈ ([⟨"f1"⟩, ⟨"f2"⟩] : List FlowId) := at_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with h | h <;> simp [h])⟩

theorem on_f0 : Leads ⟨"f0"⟩ := ⟨⟨"P"⟩, by rw [named]; rfl, .inl ⟨split, _, _, _, split_passes, rfl,
  fun v scope u => split_sends (header := header "P" "parallelGateway") (payload := { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩] }) (by rw [named]; rfl) rfl (by decide) rfl⟩⟩
theorem on_f1 : Leads ⟨"f1"⟩ := ⟨⟨"Y"⟩, by rw [named]; rfl, .inr (.inl ⟨_, _, _, _, nest_Y, .inl rfl⟩)⟩
theorem on_f2 : Leads ⟨"f2"⟩ := ⟨⟨"Z"⟩, by rw [named]; rfl, .inr (.inl ⟨_, _, _, _, nest_Z, .inr rfl⟩)⟩

theorem ends_passes {id type_ : String} {element : Element} (last : Through at_ ⟨id⟩ type_ (.flows []) [] ∧ Passing at_ rooms ⟨id⟩ element []) : Passes at_ rooms flowsOf ⟨id⟩ element type_ (.flows []) [] := ⟨last.1, last.2, fun _ no => (nomatch no)⟩
theorem on_f3 : Leads ⟨"f3"⟩ := ⟨⟨"EY"⟩, by rw [named]; rfl, .inl ⟨_, _, _, _, ends_passes last_Y, rfl, fun v scope u => last_send "EY" "f3" none v scope _ rfl u (by decide +kernel)⟩⟩
theorem on_f4 : Leads ⟨"f4"⟩ := ⟨⟨"EZ"⟩, by rw [named]; rfl, .inl ⟨_, _, _, _, ends_passes last_Z, rfl, fun v scope u => last_send "EZ" "f4" none v scope _ rfl u (by decide +kernel)⟩⟩
theorem on_g1 : Leads ⟨"g1"⟩ := ⟨⟨"SYE"⟩, by rw [named]; rfl, .inl ⟨_, _, _, _, ends_passes end_Y, rfl, fun v scope u => last_send "SYE" "g1" _ v scope _ rfl u (by decide +kernel)⟩⟩
theorem on_g2 : Leads ⟨"g2"⟩ := ⟨⟨"SZE"⟩, by rw [named]; rfl, .inl ⟨_, _, _, _, ends_passes end_Z, rfl, fun v scope u => last_send "SZE" "g2" _ v scope _ rfl u (by decide +kernel)⟩⟩

theorem leads (flow : FlowId) (inside : flowsOf flow) : Leads flow := by
  unfold flowsOf program at inside
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact on_f0
  · exact on_f1
  · exact on_f2
  · exact on_f3
  · exact on_f4
  · exact on_g1
  · exact on_g2

theorem one_flow {id : String} (inside : flowsOf ⟨id⟩) : ∀ flow ∈ queued at_ false [⟨id⟩], flowsOf flow := fun flow at_ => by
  have : flow ∈ ([⟨id⟩] : List FlowId) := at_
  rw [List.mem_singleton.mp this]; exact inside

theorem sets_out (e : ElementId) (inside : startsOf e) : ∃ element type_ leave flows, Passes at_ rooms flowsOf e element type_ leave flows ∧ ∀ v scope u, startsInstance u scope = false → Sends at_ leave (K5bBegun.made v e scope) u := by
  rcases inside with rfl | rfl
  · exact ⟨_, _, _, _, ⟨start_Y.1, start_Y.2, one_flow (every_flow (by simp))⟩, fun v scope u inner => start_sends (by rw [named]; rfl) rfl inner⟩
  · exact ⟨_, _, _, _, ⟨start_Z.1, start_Z.2, one_flow (every_flow (by simp))⟩, fun v scope u inner => start_sends (by rw [named]; rfl) rfl inner⟩

theorem laid : Laid at_ rooms startsOf flowsOf where
  onto := leads
  starts := sets_out
  homes := homeward
  leaves o header payload type_ writes flows inside model := by
    have declared := model.declared
    have selects := model.selects
    have only : ∀ {id start target incoming outgoing : String} {value : Bool}, o.element = ⟨id⟩ → program.element? ⟨id⟩ = some (writer id start target value incoming outgoing) → ([⟨outgoing⟩] : List FlowId).all (fun flow => (program.flow? flow).any (·.condition.isNone)) = true → flows = [⟨outgoing⟩] := fun {id start target incoming outgoing value} is_ found free => by
      rw [named, is_, found, writer_eq] at declared
      cases declared
      have own := flows_of (e := writer id start target value incoming outgoing) (by simp only [writer_eq, Element.outgoing, Element.envelope?, payload_]; simpa using free)
      have two := (selects (first.evalContext program State.root)).symm.trans (own _)
      cases two; rfl
    rcases inside with is_ | is_
    · obtain rfl := only (start := "SY") (target := "a") (value := true) (incoming := "f1") (outgoing := "f3") is_ rfl (by decide +kernel)
      exact one_flow (every_flow (by simp))
    · obtain rfl := only (start := "SZ") (target := "b") (value := false) (incoming := "f2") (outgoing := "f4") is_ rfl (by decide +kernel)
      exact one_flow (every_flow (by simp))

/-! ## The state its closure begins in -/

theorem begins_along : K5bLanes.Along at_ rooms startsOf flowsOf first where
  flat := flat
  lined := ⟨_, lined⟩
  seated := fun x entry o _ _ found owns _ _ _ _ => by rw [(root_only x entry found).2.2] at owns; cases owns
  tokens := fun key token found => by obtain ⟨_, source, same⟩ := token_only key token found; exact ⟨_, _, source, same, every_flow (by simp)⟩
  signals := fun key signal found => (no_signals key signal found).elim
  stays := ⟨fun id o found => (no_records id o found).elim, fun key item found => (no_items key item found).elim, fun x entry found => (root_only x entry found).2.1, fun id o found => (no_records id o found).elim⟩

theorem begins_silent : Silent first := fun key => by
  cases found : first.queuedSignals[key]? with
  | none => rfl
  | some signal => exact (no_signals key signal found).elim

open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Agreement Kernel.Proofs.Concurrency.Schedules in
/-- **The conclusion of `ClosuresAgree`** for the program and its start, for every pair of claimed schedules. -/
theorem splitter_agrees : ∀ (schedule schedule' : Sched), Claimed at_ schedule → Claimed at_ schedule' → ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
    MRuns Registry.hooks schedule (Metered.initial at_ begun) trace (.ok settled) → Laws.Step.closing program (pick opened).1 (.ok settled) = .ok left → Agrees Registry.hooks program at_ (pick opened).1 begun left schedule' :=
  laid_agrees stage asked_ (fun _ none_ => by cases none_) opened_ok laid begins_along begins_silent.sole

end K5bSplitter

#print axioms K5bLanes.laid_agrees
#print axioms K5bSplitter.laid
#print axioms K5bSplitter.splitter_agrees
