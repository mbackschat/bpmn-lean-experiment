module

public import Kernel.Step
public import Kernel.Registry
public import Kernel.AdmissionRegistry
public import Kernel.Laws.Step.Opening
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
import all Kernel.Feature.Compensation
import all Kernel.Feature.Compensation.Kept
import all Kernel.Feature.Correlation
import all Kernel.Feature.Data
import all Kernel.Feature.Data.Juel
import all Kernel.Feature.Data.Juel.Coercion
import all Kernel.Feature.Decision
import all Kernel.Feature.Flow
import all Kernel.Feature.Flow.Reach
import all Kernel.Feature.Listeners
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Work.UserTask
import all Kernel.Hooks
import all Kernel.IL.Codec
import all Kernel.IL.Codec.Decision
import all Kernel.IL.Codec.Stimulus
import all Kernel.IL.Codec.Value
import all Kernel.IL.Footprint
import all Kernel.IL.Paths
import all Kernel.IL.Reads
import all Kernel.IL.Timer
import all Kernel.IL.Types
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
import all Kernel.Population.Conditions
import all Kernel.Population.Contract
import all Kernel.Population.Deploy
import all Kernel.Population.Messages
import all Kernel.Population.Signals
import all Kernel.Population.Timers
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.CallDepth
import all Kernel.State.Called
import all Kernel.State.Criteria
import all Kernel.State.Crossing
import all Kernel.State.Draft
import all Kernel.State.Failure
import all Kernel.State.Fired
import all Kernel.State.Input
import all Kernel.State.Issue
import all Kernel.State.Items
import all Kernel.State.Journal
import all Kernel.State.Key
import all Kernel.State.KeyOrder
import all Kernel.State.Map
import all Kernel.State.MultiInstanceRun
import all Kernel.State.Occurrence
import all Kernel.State.ParkedOrder
import all Kernel.State.Raise
import all Kernel.State.Range
import all Kernel.State.Reach
import all Kernel.State.Removal
import all Kernel.State.Rename
import all Kernel.State.Request
import all Kernel.State.Root
import all Kernel.State.Signal
import all Kernel.State.Slots
import all Kernel.State.Summarized
import all Kernel.State.Token
import all Kernel.State.Touched
import all Kernel.State.Tree
import all Kernel.State.Values
import all Kernel.State.Variables
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Budget
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Step.Deferred
import all Kernel.Step.Finish
import all Kernel.Step.Idle
import all Kernel.Step.Inputs
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.OfferQueue
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Root
import all Kernel.Step.Stale
import all Kernel.Laws.Step.Opening
import all Init.Core
import all Init.Data.Array.Basic
import all Init.Data.BitVec.Basic
import all Init.Data.BitVec.BasicAux
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Extra
import all Init.Data.Char.Basic
import all Init.Data.Char.Order
import all Init.Data.Char.Ordinal
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Bitwise
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Iterate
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
import all Init.Data.List.Sort.Basic
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Div.Basic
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
import all Init.Data.Order.MinMaxOn
import all Init.Data.Order.Opposite
import all Init.Data.Order.Ord
import all Init.Data.Order.PackageFactories
import all Init.Data.Range.Basic
import all Init.Data.Range.Polymorphic
import all Init.Data.Range.Polymorphic.Basic
import all Init.Data.Range.Polymorphic.BitVec
import all Init.Data.Range.Polymorphic.Char
import all Init.Data.Range.Polymorphic.Fin
import all Init.Data.Range.Polymorphic.GetElemTactic
import all Init.Data.Range.Polymorphic.Instances
import all Init.Data.Range.Polymorphic.Int
import all Init.Data.Range.Polymorphic.Internal.SignedBitVec
import all Init.Data.Range.Polymorphic.Iterators
import all Init.Data.Range.Polymorphic.Map
import all Init.Data.Range.Polymorphic.Nat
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
import all Init.Data.Slice.Basic
import all Init.Data.Slice.List
import all Init.Data.Slice.List.Basic
import all Init.Data.Slice.List.Iterator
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
import all Init.Data.UInt.Log2
import all Init.Data.Vector.Basic
import all Init.Prelude
import all Init.Util
import all Init.WF
import all Std.Data.DTreeMap.Basic
import all Std.Data.DTreeMap.Internal.Balanced
import all Std.Data.DTreeMap.Internal.Balancing
import all Std.Data.DTreeMap.Internal.Cell
import all Std.Data.DTreeMap.Internal.Def
import all Std.Data.DTreeMap.Internal.Model
import all Std.Data.DTreeMap.Internal.Operations
import all Std.Data.DTreeMap.Internal.Ordered
import all Std.Data.DTreeMap.Internal.Queries
import all Std.Data.DTreeMap.Internal.WF.Defs
import all Std.Data.DTreeMap.Internal.Zipper
import all Std.Data.ExtDTreeMap.Basic
import all Std.Data.ExtTreeMap.Basic
import all Std.Data.ExtTreeSet.Basic
import all Std.Data.TreeMap.Basic

@[expose] public section

namespace K5bRally

open Kernel Kernel.Step

def header (id sourceType : String) (parent : Option ElementId := none) : Header := { id := ⟨id⟩, origin := { sourceId := id }, sourceType, parent }
def begins (id leave : String) (parent : Option ElementId) : Element := .start (header id "startEvent" parent) { subscription := none, outgoing := [⟨leave⟩] }
def ends (id reach : String) (parent : Option ElementId) : Element := .event (header id "endEvent" parent) { role := .throw .none, placement := .finish, incoming := [⟨reach⟩] }
def told : QName := { «namespace» := none, localName := "Sig" }
def task (id reach leave : String) (parent : Option ElementId) : Element := .activity (header id "userTask" parent) { work := .user {}, envelope := { incoming := [⟨reach⟩], outgoing := [⟨leave⟩] } }

def hears (id leave : String) : Boundary := { id := ⟨id⟩, sourceId := id, subscription := { trigger := .signal { signalRef := some told } }, interrupting := true, outgoing := [⟨leave⟩] }

def hosting (id reach leave : String) (boundary : Boundary) : Element := .activity (header id "userTask") { work := .user {}, envelope := { incoming := [⟨reach⟩], outgoing := [⟨leave⟩], boundaries := [boundary] } }

/-- What the third branch enters: a Sub-Process with a None Start and a User Task. -/
def room : Element := .scope (header "Z" "subProcess") { kind := .embedded, children := [⟨"SZ"⟩, ⟨"UZ"⟩, ⟨"EZ"⟩], envelope := { incoming := [⟨"q3"⟩], outgoing := [⟨"z3"⟩] } }

def throws : Element := .event (header "X" "endEvent") { role := .throw (.signal { signalRef := some told }), placement := .finish, incoming := [⟨"q1"⟩] }

def edge (id source target : String) : Flow := { id := ⟨id⟩, source := ⟨source⟩, target := ⟨target⟩ }

def program : Program where
  identity := { processId := "rally", sourceSha256 := "", profile := "" }
  variables := []
  elements := [begins "S" "f0" none, .gateway (header "F" "parallelGateway") { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩, ⟨"f3"⟩] },
    hosting "H" "f1" "h1" (hears "BH" "h2"), hosting "K" "f2" "k1" (hears "BK" "k2"),
    task "DH" "h2" "h3" none, task "DK" "k2" "k3" none, ends "OH" "h1" none, ends "OK" "k1" none, ends "ODH" "h3" none, ends "ODK" "k3" none,
    .activity (header "U" "userTask") { work := .user {}, envelope := { incoming := [⟨"f3"⟩], outgoing := [⟨"q1"⟩, ⟨"q2"⟩, ⟨"q3"⟩, ⟨"q4"⟩] } }, throws,
    task "Y" "q2" "y1" none, ends "OY" "y1" none, room, begins "SZ" "z1" (some ⟨"Z"⟩), task "UZ" "z1" "z2" (some ⟨"Z"⟩), ends "EZ" "z2" (some ⟨"Z"⟩), ends "OZ" "z3" none, ends "N" "q4" none]
  flows := [edge "f0" "S" "F", edge "f1" "F" "H", edge "f2" "F" "K", edge "f3" "F" "U", edge "h1" "H" "OH", edge "h2" "BH" "DH", edge "h3" "DH" "ODH",
    edge "k1" "K" "OK", edge "k2" "BK" "DK", edge "k3" "DK" "ODK", edge "q1" "U" "X", edge "q2" "U" "Y", edge "q3" "U" "Z", edge "q4" "U" "N", edge "y1" "Y" "OY",
    edge "z1" "SZ" "UZ", edge "z2" "UZ" "EZ", edge "z3" "Z" "OZ"]

theorem admitted : AdmissionRegistry.admit program = none := by decide +kernel

def completes (task : String) : Input := .command { subject := .occurrence { processInstanceId := "I", element := ⟨task⟩, activation := 1, role := .element }, action := .completeUserTask [] }

end K5bRally

#print axioms K5bRally.admitted
