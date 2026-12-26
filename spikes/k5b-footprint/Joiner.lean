module
public import Enduring
public import Joining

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


/-!
# Spike (K5b, twelfth pilot): two orders agree on a program whose join closes its split

A split, a Sub-Process on each side that writes, and the join that takes both. The state's side is `Tasker`'s, over this program.
-/

@[expose] public section

namespace K5bJoiner

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bThroughs K5bClosers K5bAlways
open Kernel.Feature.Flow (queued)

local instance waitsJoined : Waits := .all

def header (id sourceType : String) (parent : Option ElementId := none) : Header := { id := ⟨id⟩, origin := { sourceId := id }, sourceType, parent }

/-- What stands in a Sub-Process: its start and its end. -/
def within (start : String) : List ElementId := [⟨start⟩, ⟨start ++ "E"⟩]

def writer (id start target : String) (value : Bool) (incoming outgoing : String) : Element :=
  .scope (header id "subProcess") { kind := .embedded, children := within start, envelope := { incoming := [⟨incoming⟩], outgoing := [⟨outgoing⟩], outputs := [{ target, source := .expression (.literal (.bool value)) }] } }

def begins (id leave : String) (parent : Option ElementId) : Element := .start (header id "startEvent" parent) { subscription := none, outgoing := [⟨leave⟩] }

def ends (id reach : String) (parent : Option ElementId) : Element := .event (header id "endEvent" parent) { role := .throw .none, placement := .finish, incoming := [⟨reach⟩] }

def split : Element := .gateway (header "P" "parallelGateway") { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩] }

def joint : GatewayPayload := { kind := .parallel, incoming := [⟨"f3"⟩, ⟨"f4"⟩], outgoing := [⟨"f5"⟩] }

def join : Element := .gateway (header "J" "parallelGateway") joint

def program : Program where
  identity := { processId := "joiner", sourceSha256 := "", profile := "" }
  variables := ["a", "b"]
  elements := [begins "S" "f0" none, split, writer "Y" "SY" "a" true "f1" "f3", begins "SY" "g1" (some ⟨"Y"⟩), ends "SYE" "g1" (some ⟨"Y"⟩),
    writer "Z" "SZ" "b" false "f2" "f4", begins "SZ" "g2" (some ⟨"Z"⟩), ends "SZE" "g2" (some ⟨"Z"⟩), join, ends "E" "f5" none]
  flows := [{ id := ⟨"f0"⟩, source := ⟨"S"⟩, target := ⟨"P"⟩ }, { id := ⟨"f1"⟩, source := ⟨"P"⟩, target := ⟨"Y"⟩ }, { id := ⟨"f2"⟩, source := ⟨"P"⟩, target := ⟨"Z"⟩ },
    { id := ⟨"f3"⟩, source := ⟨"Y"⟩, target := ⟨"J"⟩ }, { id := ⟨"f4"⟩, source := ⟨"Z"⟩, target := ⟨"J"⟩ }, { id := ⟨"f5"⟩, source := ⟨"J"⟩, target := ⟨"E"⟩ },
    { id := ⟨"g1"⟩, source := ⟨"SY"⟩, target := ⟨"SYE"⟩ }, { id := ⟨"g2"⟩, source := ⟨"SZ"⟩, target := ⟨"SZE"⟩ }]

theorem admitted : AdmissionRegistry.admit program = none := by decide +kernel

def input : Input := .start { instanceId := "I" }

abbrev at_ : Ctx := Agreement.closureCtx Registry.hooks program input

def opened : Except Failure (State × State) := inputOpening Registry.hooks program none input

def pick (o : Except Failure (State × State)) : State × State := match o with | .ok made => made | .error _ => (State.initial "I" [] none, State.initial "I" [] none)

/-- What the start input leaves, and what the closure starts from. -/
def begun : State := (pick opened).2
def first : State := { begun with reporting := [] }

theorem opened_ok : inputOpening Registry.hooks program none input = .ok ((pick opened).1, begun) := by
  have ok : opened.isOk = true := by decide +kernel
  show opened = _
  unfold begun
  cases made : opened with
  | error e => rw [made] at ok; cases ok
  | ok made_ => rfl

theorem of_list {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {m : Std.ExtTreeMap α β} (P : α → β → Bool) (all : m.toList.all (fun e => P e.1 e.2) = true) :
    ∀ (k : α) v, m[k]? = some v → P k v = true := fun k v found =>
  List.all_eq_true.mp all (k, v) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

/-! ## The program's side -/

theorem named : at_.program = program := inputCtx_program

theorem uncompensated : ∀ element ∈ program.elements, ¬ Laws.Flow.Compensates program element := fun element member compensates => by
  have read := (Laws.AdmissionRegistry.faithful program).compensates _ compensates
  have none_ : program.elements.all (fun e => !(AdmissionRegistry.reading program).compensates e) = true := by decide +kernel
  have := List.all_eq_true.mp none_ element member
  rw [read] at this; cases this

theorem stage : Laws.AdmissionRegistry.StageOne program := ⟨admitted, rfl, uncompensated⟩

theorem asked_ : K5bDue.Asked program where
  plain := Absence.plain_of uncompensated (by decide)
  references := Laws.AdmissionRegistry.referencesPlaced_of_admit admitted
  ordered := rfl
  ends := Laws.AdmissionRegistry.incomingEnds_of_admit admitted

theorem asked : K5bDue.Asked at_.program := by rw [named]; exact asked_

theorem wired : Wired at_ := wired_input stage

/-! ## The state's side -/

theorem along : K5bDue.Along at_ (Metered.initial at_ begun) := K5bDue.opening_along asked_ (fun _ none_ => by cases none_) opened_ok

theorem itemless : first.openItems.toList.length = 0 := by decide +kernel
theorem unsignalled : first.queuedSignals.isEmpty = true := by decide +kernel
theorem recordless : first.occurrenceMap.isEmpty = true := by decide +kernel
theorem rooted : first.scopeMap.toList.all (fun e => e.1 == State.root && e.2.calledInstance.isNone && e.2.occurrence.isNone) = true := by decide +kernel

theorem empty_of {α β : Type} [Ord α] [Std.TransOrd α] {m : Std.ExtTreeMap α β} (none_ : m.isEmpty = true) : m = ∅ := Std.ExtTreeMap.isEmpty_iff.mp none_

theorem root_only (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (found : first.scopeMap[x]? = some entry) : x = State.root ∧ entry.calledInstance = none ∧ entry.occurrence = none := by
  have := of_list (fun x entry => x == State.root && entry.calledInstance.isNone && entry.occurrence.isNone) rooted x entry found
  simpa [and_assoc] using this

theorem no_items (key : ItemKey) (item : OpenItem) : first.openItems[key]? ≠ some item := by
  have none_ : first.openItems.isEmpty = true := by decide +kernel
  rw [empty_of none_]; simp

theorem no_item (item : OpenItem) : item ∉ itemList first.openItems := fun inside => by
  obtain ⟨key, found⟩ := mem_itemList.mp inside
  exact no_items _ _ found

theorem no_signals (key : UnitKey) (signal : Signal) : first.queuedSignals[key]? ≠ some signal := by rw [empty_of unsignalled]; simp

theorem no_records (id : OccurrenceId) (o : Occurrence) : first.occurrenceMap[id]? ≠ some o := by rw [empty_of recordless]; simp

theorem beside_ : K5bAccuracy.Beside program first := by
  obtain ⟨cause, element, body, began⟩ := Agreement.inputOpening_began (hookWrites := Proofs.Step.registeredWrites) Proofs.Step.phases.toClosurePhases
    Proofs.State.stateFacts Proofs.Step.registered_framing (fun _ none_ => by cases none_)
    (fun _ _ _ => ⟨Proofs.Step.initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩) opened_ok
  have clocked : K5bAccuracy.Beside program (pick opened).1 := by
    cases inputOpening_ok opened_ok with
    | start admitted chosen advanced stepped => exact (K5bAccuracy.Beside.fresh _ _ _).clocked advanced
  have made := K5bAccuracy.Beside.opens (ctx := inputCtx Registry.hooks program none input) (by rw [named]; exact asked_.plain) (by rw [named]; exact clocked) began.between began.byBody began.stepped
  rw [named] at made
  exact (beside_extras (ctx := at_) (by rw [named]; exact asked_.plain) (by rw [named]; exact Laws.AdmissionRegistry.ilNested_of_admit admitted (by intro e; cases e <;> simp [Element.activity?, Element.scope?]))).cleared _
    (by rw [named]; exact made) |> fun kept => by rw [named] at kept; exact kept

/-- The one key at which work waits. -/
def key0 : UnitKey := (UnitKey.ofRoot .input).tokenUnit 0

def isTaskToken : Token → Bool
  | .flow flow scope _ => flow == ⟨"f0"⟩ && scope == State.root
  | _ => false

theorem one_token : first.queuedTokens.toList.all (fun e => e.1.path == key0.path && (match e.1.root with | .input => true | _ => false) && isTaskToken e.2) = true := by decide +kernel

theorem token_only (key : UnitKey) (token : Token) (found : first.queuedTokens[key]? = some token) : key = key0 ∧ ∃ source, token = .flow ⟨"f0"⟩ State.root source := by
  have := of_list (fun (key : UnitKey) token => key.path == key0.path && (match key.root with | .input => true | _ => false) && isTaskToken token) one_token key token found
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨path, root⟩, shaped⟩ := this
  constructor
  · refine UnitKey.ext ?_ path
    cases kind : key.root <;> rw [kind] at root <;> first | rfl | cases root
  · cases token with
    | flow flow scope source => simp only [isTaskToken, Bool.and_eq_true, beq_iff_eq] at shaped; obtain ⟨rfl, rfl⟩ := shaped; exact ⟨_, rfl⟩
    | _ => cases shaped

theorem no_signal_all : allSignals first = [] := by
  have : (allSignals first).isEmpty = true := by decide +kernel
  exact List.isEmpty_iff.mp this

theorem flows_all : ∀ token ∈ allQueuedTokens first, isTaskToken token = true := List.all_eq_true.mp (by decide +kernel)

theorem rests : Rests at_ first where
  settled item inside := (no_item item inside).elim
  drained := by decide +kernel
  sorts := {
    signals := fun _ inside => by rw [no_signal_all] at inside; cases inside
    stood := fun item inside => (no_item item inside).elim
    undeferred := fun token inside request same => by have := flows_all token inside; rw [same] at this; cases this
    starts := fun item inside => (no_item item inside).elim
    single := fun item inside => (no_item item inside).elim
    unhung := fun item inside => (no_item item inside).elim
    heard := fun item inside => (no_item item inside).elim
    lasting := List.isEmpty_iff.mp (by decide +kernel)
    silent := fun id entry found => by rw [empty_of (m := first.slots.heldMap) (by decide +kernel)] at found; simp at found }
  batches := ⟨List.isEmpty_iff.mp (by decide +kernel), List.isEmpty_iff.mp (by decide +kernel), List.isEmpty_iff.mp (by decide +kernel)⟩

theorem root_scopes (entry : ScopeOccurrence) (inside : entry ∈ first.scopes) : entry.calledInstance = none := by
  have : first.scopes.all (·.calledInstance.isNone) = true := by decide +kernel
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp this entry inside)

theorem uncalled (entry : ScopeOccurrence) (inside : entry ∈ first.scopes) : ¬ entry.calledInstance.isSome = true := by rw [root_scopes _ inside]; simp

theorem whole : Whole at_ first where
  mixed := K5bMixed.Kept.mixed along.kept rests (by rw [named]; exact beside_)
  calls := ⟨fun _ inside called => (uncalled _ inside called).elim, fun _ inside called => (uncalled _ inside called).elim,
    fun _ inside called => (uncalled _ inside called).elim, fun _ inside _ _ called => (uncalled _ inside called).elim⟩
  references := by rw [named]; exact asked_.references
  apart := by rw [named]; exact Laws.AdmissionRegistry.publicIdsApart_of_admit admitted
  bound := fun scope inside => by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
    rw [(root_only scope entry found).1]
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by decide +kernel)

/-! ## Where the path starts -/

theorem root_ordinal : first.issuing = .ofRoot .seed ∧ first.issueNext = 0 := by constructor <;> decide +kernel

theorem fresh_draft : first.draft = {} := by
  have bare : (first.draft.started.isEmpty && first.draft.ended.isEmpty && first.draft.cancelled.isEmpty && first.draft.ready.isEmpty && first.draft.activated.isEmpty && first.draft.instances.isEmpty &&
    first.draft.writes.isEmpty && first.draft.dropped.isEmpty && first.draft.opened.isEmpty && first.draft.decisions.isEmpty && first.draft.frames.isEmpty && first.draft.offered == 0) = true := by decide +kernel
  revert bare
  cases first.draft
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq]
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

theorem counts {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {m : Std.ExtTreeMap α Nat} (all : m.toList.all (fun e => e.2 != 0) = true) (k : α) : m[k]? ≠ some 0 := fun found => by
  have := of_list (fun _ n => n != 0) all k 0 found
  simp at this

theorem gathers {α β γ : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [Ord β] [Std.TransOrd β] {m : Std.ExtTreeMap α (Std.ExtTreeMap β γ)} (all : m.toList.all (fun e => !e.2.isEmpty) = true) (k : α) (inner : Std.ExtTreeMap β γ) (found : m[k]? = some inner) :
    inner ≠ ∅ := fun none_ => by
  have := of_list (fun _ (inner : Std.ExtTreeMap β γ) => !inner.isEmpty) all k inner found
  rw [none_] at this; simp at this

theorem compact : Compact first where
  busyCount := counts (by decide +kernel)
  calledIn := counts (by decide +kernel)
  offerRounds := counts (by decide +kernel)
  tokensIn := gathers (by decide +kernel)
  reachIn := gathers (by decide +kernel)
  registry := {
    holders := gathers (by decide +kernel)
    resumes := gathers (by decide +kernel)
    triggers := counts (by decide +kernel)
    retainedIn := gathers (by decide +kernel) }

theorem rested : Equal.Rested program first := ⟨by have := whole.mixed.placed.1; rw [named] at this; exact this, compact, rfl, by
  unfold runningOf
  rw [root_ordinal.1, root_ordinal.2, fresh_draft, rests.batches.1, rests.batches.2.1, rests.batches.2.2, show first.writes = [] from along.drained.writes]⟩

theorem every (P : Element → Bool) (all : program.elements.all P = true) {id : ElementId} {e : Element} (found : program.element? id = some e) : P e = true :=
  List.all_eq_true.mp all e (Laws.IL.element?_mem found)

theorem no_terminate (id : ElementId) : ¬ K5bAccuracy.Terminates at_ id := by
  rintro ⟨header, payload, found, role⟩
  rw [named] at found
  obtain ⟨e, declared, event⟩ := Option.bind_eq_some_iff.mp found
  have := every (fun e => match e.event? with | some (_, p) => (match p.role with | .throw .terminate => false | _ => true) | none => true) (by decide +kernel) declared
  simp [event, role] at this

theorem no_boundary (id : ElementId) : program.boundary? id = none := by
  cases found : program.boundary? id with
  | none => rfl
  | some one =>
    obtain ⟨host, boundary⟩ := one
    obtain ⟨inside, envelope, has, held, _⟩ := Laws.IL.boundary?_declared found
    have none_ : program.elements.all (fun e => (e.envelope?.all fun envelope => envelope.boundaries.isEmpty)) = true := by decide +kernel
    have := List.all_eq_true.mp none_ host inside
    rw [has] at this
    simp only [Option.all_some, List.isEmpty_iff] at this
    rw [this] at held; cases held

theorem no_eventStart {id : ElementId} {e : Element} {header : Header} {payload : ScopePayload} (found : program.element? id = some e) (scope : e.scope? = some (header, payload)) : at_.eventStart payload = none := by
  have := every (fun e => e.scope?.all fun s => (Feature.Scopes.eventStart s.2).isNone) (by decide +kernel) found
  rw [scope] at this
  rw [wired.eventStart]
  simpa using this

theorem deaf : Unoffered Registry.hooks at_ := unoffered_of fun id => by
  unfold Feature.Subscriptions.conditionOf? subscription?
  rw [named, no_boundary]
  dsimp only
  cases found : program.element? id with
  | none => rfl
  | some e =>
    have caught := every (fun e => (e.event?.all fun p => p.2.catch?.isNone)) (by decide +kernel) found
    have first_ : ((some e).bind (·.event?) |>.bind fun (_, event) => event.catch?) = none := by
      cases event : e.event? with
      | none => simp [event]
      | some p => rw [event] at caught; simpa [event] using caught
    have second : ∀ parent : Option ElementId, (((parent.bind program.element?).bind (·.scope?)).bind fun x => Option.map (fun x => x.fst) (at_.eventStart x.snd)) = none := fun parent => by
      cases h : (parent.bind program.element?).bind (·.scope?) with
      | none => rfl
      | some x =>
        obtain ⟨s, inner, scope⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨id', _, found'⟩ := Option.bind_eq_some_iff.mp inner
        simp [no_eventStart found' scope]
    rw [first_, second]
    rfl

theorem untriggered (element : ElementId) (name : String) : triggers program element name = false := by
  unfold triggers
  cases found : program.element? element with
  | none => rfl
  | some e =>
    have := every (fun e => (releaseReads program e).names.isEmpty && !(releaseReads program e).all) (by decide +kernel) found
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at this
    simp [NameSet.meets, this.1, this.2]

theorem unreleased : ∀ events u, releases at_ events u = [] := fun events u => by
  unfold releases
  have none_ : ∀ write : WriteEvent, ((u.heldWithin write.scope).filter fun held => u.inSubtree write.scope held.scope && triggers at_.program held.occurrence.element write.name) = [] := fun write =>
    List.filter_eq_nil_iff.mpr fun held _ => by rw [named, untriggered]; simp
  simp only [none_, List.map_nil]
  have : (events.flatMap fun _ => ([] : List OccurrenceId)) = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  rw [this]; simp

theorem ordered_ : ∀ s id, at_.takeOrder s id = .declared := fun _ _ => rfl

theorem holding_all {flows : List FlowId} (plain : flows.all (fun flow => (program.flow? flow).any (·.condition.isNone)) = true) (context : EvalContext) : Feature.Flow.holding at_ context flows = .ok flows := by
  induction flows with
  | nil => rfl
  | cons flow rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at plain
    obtain ⟨one, found, free⟩ : ∃ one, program.flow? flow = some one ∧ one.condition.isNone = true := by
      have := plain.1
      cases found : program.flow? flow with
      | none => rw [found] at this; cases this
      | some one => rw [found] at this; exact ⟨_, rfl, this⟩
    unfold Feature.Flow.holding Feature.Flow.condition
    rw [named, found]
    simp [Option.isNone_iff_eq_none.mp free, ih plain.2, bind, Except.bind]

theorem flows_of {e : Element} (plain : (e.outgoing.all (fun flow => (program.flow? flow).any (·.condition.isNone)) && (e.envelope?.bind (·.defaultFlow)).isNone) = true) (context : EvalContext) :
    Feature.Flow.ownFlows at_ e context = .ok e.outgoing := by
  rw [Bool.and_eq_true] at plain
  unfold Feature.Flow.ownFlows Feature.Flow.inclusiveChoice
  rw [Option.isNone_iff_eq_none.mp plain.2]
  have : e.outgoing.filter (fun x => some x != none) = e.outgoing := List.filter_eq_self.mpr fun _ _ => rfl
  simp only [this, holding_all plain.1, bind, Except.bind]
  cases e.outgoing <;> simp [pure, Except.pure]

/-! ## The two Sub-Processes, by their completions -/

theorem typed_ (id type_ : String) (found : (program.sourceType? ⟨id⟩ == some type_) = true) : at_.program.sourceType? ⟨id⟩ = some type_ := by rw [named]; exact beq_iff_eq.mp found

def header_ (id : String) : Header := header id "subProcess"
def payload_ (start target : String) (value : Bool) (incoming outgoing : String) : ScopePayload :=
  { kind := .embedded, children := within start, envelope := { incoming := [⟨incoming⟩], outgoing := [⟨outgoing⟩], outputs := [{ target, source := .expression (.literal (.bool value)) }] } }

theorem writer_eq (id start target : String) (value : Bool) (incoming outgoing : String) : writer id start target value incoming outgoing = .scope (header_ id) (payload_ start target value incoming outgoing) := rfl

theorem no_after (id : ElementId) : ∀ o : Occurrence, o.element = id → Feature.Flow.leavesByJobs at_ o = false := fun o _ => by
  unfold Feature.Flow.leavesByJobs
  rw [named, no_boundary]
  cases found : program.element? o.element with
  | none => rfl
  | some e => have := every (fun e => !e.jobAfter) (by decide +kernel) found; simp only [Bool.not_eq_true'] at this; simp [this]

theorem model_of {id start target incoming outgoing : String} {value : Bool} {o : Occurrence} (declared : program.element? ⟨id⟩ = some (writer id start target value incoming outgoing)) (typed : (program.sourceType? ⟨id⟩ == some "subProcess") = true)
    (free : ([⟨outgoing⟩] : List FlowId).all (fun flow => (program.flow? flow).any (·.condition.isNone)) = true) (is_ : o.element = ⟨id⟩) (begun : o.begun = true) (role : o.role = .element) (continues : o.continuation = .flow) :
    Model at_ o (header_ id) (payload_ start target value incoming outgoing) "subProcess" [(target, .bool value)] [⟨outgoing⟩] where
  declared := by rw [named, is_, declared, writer_eq]
  unstarted := no_eventStart declared rfl
  unhandled := rfl
  typed := by rw [is_]; exact typed_ _ _ typed
  role := role
  begun := begun
  continues := continues
  jobless := no_after _ o is_
  resolves u y open_ := by
    have value_ : ∀ context, at_.evaluate context (.literal (.bool value)) = .value (.bool value) := fun context => wired.literal context _
    unfold resolveOutputs
    simp only [open_, named, is_, declared, writer_eq, payload_, Option.bind_some, Element.envelope?, Option.map_some, Option.getD_some]
    unfold Ctx.requireMappingsWith Ctx.evaluateMappingsWith
    simp [value_, Ctx.evaluateSource, bind, Except.bind, pure, Except.pure]
    simp [lastWrites, Kernel.keyed]
  selects := flows_of (e := writer id start target value incoming outgoing) (by simp only [writer_eq, Element.outgoing, Element.envelope?, payload_]; simpa using free)
  ordered := ordered_
  deaf := deaf
  unreleased := unreleased

def rooms (e : ElementId) : Prop := e = ⟨"Y"⟩ ∨ e = ⟨"Z"⟩

theorem through_of {id : ElementId} {e : Element} {type_ : String} {leave : Leave} (found : program.element? id = some e) (typed : (program.sourceType? id == some type_) = true)
    (bare : (e.envelope?).isNone = true) (leaves : leave = .flows e.outgoing ∨ leave = .outgoing ∧ (e.outgoing.all (fun flow => (program.flow? flow).any (·.condition.isNone))) = true) :
    Through at_ id type_ leave e.outgoing where
  typed := by rw [named]; exact beq_iff_eq.mp typed
  declared := by
    rw [Option.isNone_iff_eq_none] at bare
    refine ⟨e, by rw [named]; exact found, by rw [bare]; rfl, by rw [bare]; rfl, leaves.imp_right fun ⟨out, plain⟩ => ⟨out, flows_of (by rw [plain, bare]; rfl)⟩⟩
  jobless := no_after id
  ordered := ordered_
  deaf := deaf
  unreleased := unreleased

theorem child_of {child : Element} {id : ElementId} {start : String} (enters : (program.children (some id)).find? (fun e => e.start?.isSome) = some child) (is_ : child.header.id = ⟨start⟩) :
    ∃ element, at_.program.element? ⟨start⟩ = some element ∧ Laws.Flow.EnteredChildren at_.program id element := by
  have inside := List.mem_of_find?_eq_some enters
  have starts := List.find?_some enters
  have found : program.element? child.header.id = some child := (Laws.AdmissionRegistry.canonical_of_admit admitted).element child (Laws.IL.mem_children inside)
  rw [named]
  exact ⟨child, by rw [← is_]; exact found, inside, .inl starts⟩

theorem nesting_of {child : Element} {id start target incoming outgoing : String} {value : Bool} (inside : rooms ⟨id⟩) (declared : program.element? ⟨id⟩ = some (writer id start target value incoming outgoing)) (typed : (program.sourceType? ⟨id⟩ == some "subProcess") = true)
    (enters : (program.children (some ⟨id⟩)).find? (fun e => e.start?.isSome) = some child) (is_ : child.header.id = ⟨start⟩) (sole_ : (((program.children (some ⟨id⟩)).filterMap Element.start?).find? (fun s => s.2.subscription.isNone)).map (·.1.id) = some ⟨start⟩)
    (unstood : (program.standingScopeStart? ⟨id⟩).isNone = true) : Nesting at_ rooms ⟨id⟩ (header_ id) (payload_ start target value incoming outgoing) ⟨start⟩ "subProcess" where
  plain := {
    declared := by rw [named, declared, writer_eq]
    embedded := rfl
    unmapped := rfl
    unbound := rfl
    single := rfl
    level := fun child inside => by
      rw [named] at inside
      unfold K5bHosted.startOf
      cases scope : child.scope? with
      | none => rfl
      | some s =>
        have := List.all_eq_true.mp (show program.elements.all (fun e => e.scope?.all fun s => (Feature.Scopes.eventStart s.2).isNone) = true by decide +kernel) child (Laws.IL.mem_children inside)
        rw [scope] at this
        rw [wired.eventStart]
        simpa using this
    unstood := by rw [named]; exact Option.isNone_iff_eq_none.mp unstood
    starts := by unfold Feature.Scopes.innerStart?; rw [named]; exact sole_ }
  typed := typed_ _ _ typed
  unmarked := by rw [named, declared]; rfl
  room := inside
  child := child_of enters is_

end K5bJoiner

#print axioms K5bJoiner.admitted
#print axioms K5bJoiner.rested
#print axioms K5bJoiner.whole
