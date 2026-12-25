module
public import Reaching
public import Tasker
public import Batch
public import Kinds
public import Onward
public import Committing
public import Deciding
public import Arrived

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
import all Tasker
import all Kernel.Proofs.State
import all Reaching

/-!
# Spike (K5b, eleventh pilot): two orders agree from a reachable resting state

`Tasker`'s start is committed while its User Task waits; the task's completion runs the split. The committed state is not computed: it is read off the one
unit the start's closure ran and the commit's laws.
-/

@[expose] public section

namespace K5bTasker

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bResting K5bOpening K5bCommitting

local instance waitsResuming : Waits := .all

/-! ## The closure's loop -/

/-- The loop stops where nothing is queued and the root holds a wait. -/
theorem settle_stops {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {log : RunLog} {x y : State} {settled : State × RunLog} (is_ : { x with reporting := [] } = y) (signals : firstBreadth y.queuedSignals = none) (tokens : nextToken ctx log y = none)
    (free : idleScope? (settleCtx ctx log y) y = none) (idle : readyJoins hooks (settleCtx ctx log y) y = .ok []) (busy : y.idle State.root = false)
    (ran : settle hooks ctx fuel work log [] x = .ok settled) : settled.1 = y := by
  rw [settle_eq] at ran
  rw [is_] at ran
  cases running : y.status.isRunning with
  | false =>
    simp only [running, Bool.not_false, ite_true, Except.ok.injEq] at ran
    rw [← ran]
  | true =>
    simp only [running, signals, tokens, free, Bool.not_true, Bool.false_eq_true, ite_false] at ran
    rw [idle] at ran
    simp only [bind, Except.bind, busy, Bool.false_and, Bool.false_eq_true, ite_false, Except.ok.injEq] at ran
    rw [← ran]

theorem spend_ok {α β : Type} {more : Option α} {work : Nat} {state : State} {run : α → Nat → Except Failure β} {b : β} (ran : spend more work state run = .ok b) : ∃ m work', more = some m ∧ run m work' = .ok b := by
  unfold spend at ran
  cases more with
  | none => cases ran
  | some m =>
    dsimp only at ran
    split at ran
    · cases ran
    · exact ⟨m, _, rfl, ran⟩

theorem bind_ok {α β : Type} {a : Except Failure α} {f : α → Except Failure β} {b : β} (ran : a.bind f = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => cases ran
  | ok x => exact ⟨x, rfl, ran⟩

/-- Its first turn moves the next token. -/
theorem settle_moves {hooks : Hooks} {ctx : Ctx} {fuel work : Nat} {log : RunLog} {x y : State} {settled : State × RunLog} {v : UnitKey} {token : Token} (is_ : { x with reporting := [] } = y) (running : y.status.isRunning = true)
    (signals : firstBreadth y.queuedSignals = none) (tokens : nextToken ctx log y = some (v, token)) (ran : settle hooks ctx fuel work log [] x = .ok settled) :
    ∃ t fuel work log', moveToken hooks (settleCtx ctx log y) v token (y.takeToken v) = .ok t ∧ settle hooks ctx fuel work log' [] t = .ok settled := by
  rw [settle_eq] at ran
  rw [is_] at ran
  simp only [running, signals, tokens, Bool.not_true, Bool.false_eq_true, ite_false] at ran
  obtain ⟨more, work', deeper, ran⟩ := spend_ok ran
  obtain ⟨t, moved, ran⟩ := bind_ok ran
  cases fuel with
  | zero => cases deeper
  | succ fuel => cases deeper; exact ⟨t, _, _, _, moved, ran⟩

/-! ## The start's one unit -/

theorem plain_A : K5bBegun.PlainTask at_ ⟨"A"⟩ (header "A" "userTask") activity {} where
  declared := by rw [named]; rfl
  user := rfl
  unmapped := rfl
  unframed := by rw [named]; decide +kernel
  unbound := rfl
  single := rfl
  untimed := rfl

theorem typed_A : at_.program.sourceType? ⟨"A"⟩ = some "userTask" := typed_ "A" "userTask" (by decide +kernel)
theorem target_e0 : at_.program.target? ⟨"e0"⟩ = some ⟨"A"⟩ := by rw [named]; rfl
theorem unmarked_A : (at_.program.element? ⟨"A"⟩).any (·.jobBefore) = false := by rw [named]; rfl
theorem key0_unseeded : key0 ≠ .ofRoot .seed := UnitKey.push_ne_ofRoot _ _ _

theorem arrives {source : Option FlowSource} (queued : first.queuedTokens[key0]? = some (.flow ⟨"e0"⟩ State.root source)) : K5bArrived.ArriveStart at_ key0 ⟨"e0"⟩ State.root source first where
  site := ⟨by rw [named]; exact rested, queued, by
    cases held : first.transitions.contains key0 with
    | false => rfl
    | true =>
      have : first.transitions.toList.all (fun e => e.1.path.isEmpty) = true := by decide +kernel
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at held
      obtain ⟨found, there⟩ := Option.isSome_iff_exists.mp held
      have := of_list (fun (key : UnitKey) _ => key.path.isEmpty) this key0 found there
      simp [key0] at this⟩
  bound := whole.bound
  runless := flat.runless

theorem enters_A {source : Option FlowSource} (queued : first.queuedTokens[key0]? = some (.flow ⟨"e0"⟩ State.root source)) : Kind.Known at_ key0 first (.enter ⟨"e0"⟩ State.root source ⟨"A"⟩ (header "A" "userTask") activity {} "userTask") :=
  ⟨key0_unseeded, target_e0, unmarked_A, plain_A, typed_A, arrives queued⟩

/-- **What the start's closure leaves.** -/
structure Stood (t : State) : Prop where
  whole : Whole at_ t
  compact : Compact t
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  quiet : t.reporting = []
  scopes : t.scopeMap = first.scopeMap
  slots : t.slots = first.slots
  tokens : t.queuedTokens = ∅
  signals : t.queuedSignals = ∅
  marks : t.interrupted = ∅
  records : ∀ o ∈ t.occurrences, o = begunTask key0 ⟨"e0"⟩ ⟨"A"⟩ State.root
  record : begunTask key0 ⟨"e0"⟩ ⟨"A"⟩ State.root ∈ t.occurrences
  items : ∀ item ∈ itemList t.openItems, item.site = .wait

theorem stood_of {source : Option FlowSource} {t : State} (queued : first.queuedTokens[key0]? = some (.flow ⟨"e0"⟩ State.root source)) (ran : tokenUnit Registry.hooks at_ key0 (.flow ⟨"e0"⟩ State.root source) first = .ok t) : Stood t := by
  obtain ⟨scopes, slots, -, tokens, -, records, compact, quiet, running⟩ := K5bArrived.arrive_leaves wired plain_A typed_A target_e0 unmarked_A key0_unseeded (arrives queued) ran
  obtain ⟨signals, marks, item, wait, -, items⟩ := K5bArrived.arrive_rest wired plain_A typed_A target_e0 unmarked_A key0_unseeded (arrives queued) ran
  exact {
    whole := whole.next wired asked (enters_A queued) ran
    compact, running, quiet, scopes, slots
    tokens := by
      rw [tokens]
      refine Std.ExtTreeMap.ext_getElem? fun key => ?_
      rw [Std.ExtTreeMap.getElem?_erase]
      by_cases same : key0 = key
      · simp [same]
      · cases found : first.queuedTokens[key]? with
        | none => simp
        | some token => exact (same (token_only key token found).1.symm).elim
    signals := signals.trans (empty_of unsignalled)
    marks := marks.trans flat.unmarked
    records := fun o inside => by
      obtain ⟨id, found⟩ := mem_occurrenceList.mp inside
      rw [records, empty_of recordless, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; rfl
      · simp at found
    record := mem_occurrenceList.mpr ⟨_, by rw [records]; exact Std.ExtTreeMap.getElem?_insert_self⟩
    items := fun one inside => by
      obtain ⟨key, found⟩ := mem_itemList.mp inside
      rw [items, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact wait
      · exact (no_items _ _ found).elim }

variable {t : State}

theorem unit_of {hooks : Hooks} {ctx : Ctx} {v : UnitKey} {token : Token} {s u : State} (moved : moveToken hooks ctx v token (s.takeToken v) = .ok u) : tokenUnit hooks ctx v token s = .ok { u with reporting := [] } := by
  unfold tokenUnit; rw [moved]; rfl

theorem Stood.root (stood : Stood t) (entry : ScopeOccurrence) (inside : entry ∈ t.scopes) : entry.id = State.root ∧ entry.calledInstance = none ∧ entry.occurrence = none := by
  obtain ⟨x, found⟩ := mem_scopeList.mp inside
  rw [stood.scopes] at found
  obtain ⟨rfl, more⟩ := root_only x entry found
  exact ⟨(rested.formed.distinct.scopesKeyed State.root entry found), more⟩

theorem Stood.unowned (stood : Stood t) {entry : ScopeOccurrence} (inside : entry ∈ t.scopes) {h : OccurrenceId} (owns : entry.occurrence = some h) : False := by
  exact Option.some_ne_none h (owns.symm.trans (stood.root entry inside).2.2)

theorem Stood.idleless (stood : Stood t) : idleChecks t = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun entry waits => ?_
  rw [Laws.Step.idleChecks_eq] at waits
  obtain ⟨inside, holds⟩ := List.mem_filter.mp waits
  have at_root : (entry.id != State.root) = false := by rw [(stood.root entry inside).1]; exact bne_self_eq_false _
  rw [at_root, Bool.false_and, Bool.false_and] at holds
  exact Bool.false_ne_true holds

theorem Stood.at_root (stood : Stood t) {o : Occurrence} (inside : o ∈ t.occurrences) : o.scope = State.root := by rw [stood.records o inside]

theorem Stood.resting (stood : Stood t) : Resting program rooms t where
  unlooped := by rw [stood.slots]; exact flat.unlooped
  runless := by rw [stood.slots]; exact flat.runless
  unretained := by rw [stood.slots]; exact flat.unretained
  unheld := by rw [stood.slots]; exact flat.unheld
  unparked := by rw [stood.slots]; exact flat.unparked
  unmarked := stood.marks
  itemless := fun item inside => by rw [openItem_passive_def, stood.items item inside]; rfl
  begun := fun o inside => by rw [stood.records o inside]
  rooms := fun entry inside other => (other (stood.root entry inside).1).elim
  unhosted := fun entry inside h owns => (stood.unowned inside owns).elim
  sole := fun entry inside entry' inside' _ _ _ => (stood.root entry inside).1.trans (stood.root entry' inside').1.symm
  seated := fun entry inside o _ _ _ _ owns => (stood.unowned inside owns).elim

theorem Stood.still (stood : Stood t) : t.issueNext = 0 ∧ t.batchIntents = [] := by
  have run := stood.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact ⟨run.2.1, run.2.2.2.2.1⟩

theorem Stood.unattached (stood : Stood t) (item : OpenItem) (inside : item ∈ itemList t.openItems) : item.attachedTo = none := by rw [openItem_attachedTo_def, stood.items item inside]; rfl

theorem Stood.standing (stood : Stood t) : K5bOpening.Standing program rooms t :=
  ⟨stood.resting, stood.whole.bound, stood.compact, fun entry inside => (stood.root entry inside).2.1, stood.idleless, stood.still, stood.unattached, fun _ inside _ _ _ _ rootless => absurd (stood.at_root inside) rootless⟩

/-- The root holds the task. -/
theorem Stood.busy (stood : Stood t) : t.idle State.root = false := by
  have formed := stood.whole.mixed.placed.1
  rw [Laws.State.idle_busyScopes formed.busy, Bool.not_eq_false', List.contains_iff_mem, busyScopes_eq]
  simp only [List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨stood.record, rfl⟩, rfl⟩)))

theorem Stood.unready (stood : Stood t) (hooks : Hooks) : readyJoins hooks at_ t = .ok [] := by
  have none_ : joinSlots t = [] := by
    have bare : first.slots.parkedIndex = ∅ := empty_of (by decide +kernel)
    unfold joinSlots
    rw [stood.slots, bare]
    unfold ParkedIndex.buckets
    rw [Std.ExtTreeMap.minKey?_empty]; rfl
  rw [readyJoins_def]
  unfold offerKeys
  rw [none_, show at_.program.options.branchSchedule = .orderInvariant from by rw [named]; rfl]; rfl

theorem Stood.unidle (stood : Stood t) (ctx : Ctx) : idleScope? ctx t = none := by
  have : t.scopes.any (·.id != State.root) = false := List.any_eq_false.mpr fun entry inside => by
    rw [(stood.root entry inside).1, bne_self_eq_false]; exact Bool.false_ne_true
  unfold idleScope?
  rw [this]; rfl

theorem ordered_at : at_.program.options.branchSchedule = .orderInvariant := by rw [named]; rfl

theorem token_next {log : RunLog} : ∃ source, nextToken at_ log first = some (key0, .flow ⟨"e0"⟩ State.root source) ∧ first.queuedTokens[key0]? = some (.flow ⟨"e0"⟩ State.root source) := by
  rw [nextToken_orderInvariant ordered_at]
  cases next : earliest log first.queuedTokens with
  | none =>
    have one : first.queuedTokens.toList.length = 1 := by decide +kernel
    rw [earliest_eq_none.mp next] at one; cases one
  | some one =>
    obtain ⟨v, token⟩ := one
    have queued := earliest_mem next
    obtain ⟨rfl, source, rfl⟩ := token_only v token queued
    exact ⟨source, rfl, queued⟩

theorem first_running : first.status.isRunning = true := by decide +kernel
theorem first_quiet : firstBreadth first.queuedSignals = none := firstBreadth_eq_none.mpr (by rw [empty_of unsignalled]; rfl)

/-- **The start's closure runs one unit.** -/
theorem starts_once {fuel work : Nat} {log : RunLog} {settled : State × RunLog} (ran : settle Registry.hooks at_ fuel work log [] begun = .ok settled) : Stood settled.1 := by
  have same : ∀ log state, settleCtx at_ log state = at_ := fun _ _ => settleCtx_orderInvariant rfl
  obtain ⟨source, next, queued⟩ := token_next (log := log)
  obtain ⟨t, fuel', work', log', moved, rest⟩ := settle_moves (y := first) rfl first_running first_quiet next ran
  rw [same] at moved
  have stood := stood_of queued (unit_of moved)
  have stops := settle_stops (y := { t with reporting := [] }) rfl (firstBreadth_eq_none.mpr (by rw [stood.signals]; rfl))
    (by rw [nextToken_orderInvariant ordered_at]; exact earliest_eq_none.mpr (by rw [stood.tokens]; rfl)) (stood.unidle _) (by rw [same]; exact stood.unready _) stood.busy rest
  rw [stops]; exact stood

/-! ## The commit -/

/-- **The committed state, read off the start's step.** -/
theorem committed_once {b : State} (ran : step Registry.hooks program none input = .ok b) : ∃ u log clocked, Stood u ∧ Proofs.State.KeysAux clocked program u ∧ orderJournal program.options.branchSchedule clocked (.ok (u, log)) = .ok b := by
  have contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
  have loops := (Agreement.inputOpening_settles contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
    (complete_keeps contract Proofs.Step.bodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts) Proofs.Step.registered_framing (fun _ none_ => by cases none_)
    (fun _ _ _ => ⟨Proofs.Step.initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩) opened_ok).2
  rw [step_opening rfl, opened_ok] at ran
  change Laws.Step.closing program (pick opened).1 (settling Registry.hooks at_ (pick opened).1 begun) = .ok b at ran
  rw [loops] at ran
  cases looped : settle Registry.hooks at_ (closureBound at_) (closureWorkBound at_) (RunLog.record {} (.ofRoot .input)) [] begun with
  | error e => rw [looped, closing_error] at ran; cases ran
  | ok settled =>
    rw [looped] at ran
    obtain ⟨u, log⟩ := settled
    unfold Laws.Step.closing at ran
    obtain ⟨made, ordered, bounded⟩ := bind_ok ran
    obtain ⟨rfl, -⟩ := boundIdentities_ok.mp bounded
    exact ⟨u, log, _, starts_once looped, closure_keys (fun _ none_ => by cases none_) opened_ok looped, ordered⟩

/-- **A reachable resting state of the class.** -/
theorem resting_here {b : State} (ran : step Registry.hooks program none input = .ok b) : K5bOpening.Standing program rooms b ∧ ∀ o ∈ b.occurrences, o.element = ⟨"A"⟩ ∧ o.begun = true ∧ o.continuation = .flow := by
  obtain ⟨u, log, clocked, stood, ⟨formed, counted, keys⟩, made⟩ := committed_once ran
  have run := stood.running
  simp only [runningOf, Prod.mk.injEq] at run
  have batches : u.batchSignals = [] ∧ u.batchTokens = [] ∧ u.batchIntents = [] := ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1⟩
  have formedB := (Proofs.Step.committed_atRest (.start ran)).formed
  refine ⟨K5bCommitting.Standing.commits stood.standing formed keys counted stood.tokens batches formedB made, fun o inside => ?_⟩
  obtain ⟨old, was, rfl⟩ := compact_occurrenceRecord_of (orderJournal_spec formed counted batches made) inside
  have is_ := stood.records old was
  refine ⟨congrArg Occurrence.element is_, congrArg Occurrence.begun is_, ?_⟩
  show commitRekey _ _ _ _ old.continuation = .flow
  rw [show old.continuation = .flow from congrArg Occurrence.continuation is_]
  exact Continuation.rekey_flow _ _

end K5bTasker

#print axioms K5bTasker.starts_once
#print axioms K5bTasker.resting_here
