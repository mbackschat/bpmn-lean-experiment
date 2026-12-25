module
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

/-!
# Spike (K5b, eleventh pilot): the committed state in which `Tasker`'s User Task waits

The start's closure is one unit, a token that begins the task. What it leaves is `Standing`, and the commit keeps it (`Committing`).
-/

@[expose] public section

namespace K5bCommitting

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Agreement

/-- **What the commit orders against, of any closure of any program**: its counters are at or above its start's, and every occurrence is under its own scope occurrence. -/
theorem closure_keys {program : Program} {before : Option State} {input : Input} {clocked start : State} {settled : State × RunLog} {fuel work : Nat} {log : RunLog}
    (rests : ∀ state, before = some state → AtRest Registry.hooks program state)
    (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    (settling : settle Registry.hooks (inputCtx Registry.hooks program before input) fuel work log [] start = .ok settled) :
    Proofs.State.KeysAux clocked program settled.1 := by
  obtain ⟨cause, element, body, began⟩ := inputOpening_began (hookWrites := Proofs.Step.registeredWrites) Proofs.Step.phases.toClosurePhases
    Proofs.State.stateFacts Proofs.Step.registered_framing rests
    (fun _ _ _ => ⟨Proofs.Step.initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩) opened
  have aux := Proofs.Step.registered_keysAux
  have keys : ∀ occurrence ∈ clocked.occurrences, occurrence.id.scope = occurrence.scope := began.formed.owned.occurrenceKeys
  have moved := microStep_carries (aux.contract clocked) (aux.phases clocked) (aux.pipeline clocked) Proofs.Step.registered_framing (fun _ _ held => held.1)
    ⟨began.formed, .refl _, keys⟩ began.between began.byBody began.stepped
  have done := settle_carries (aux.contract clocked) (aux.phases clocked) Proofs.State.stateFacts (aux.pipeline clocked) Proofs.Step.registered_framing (fun _ _ held => held.1) _ _ _ _ _ _ moved.1 moved.2 settling
  rw [inputCtx_program] at done
  exact done.1

end K5bCommitting

namespace K5bArrived

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Step (journalDraft_eq groupsFresh_nil queueReleases_eq)
open K5bAccuracy (Wired)
open K5bBegun (PlainTask beginEffect TaskReads TaskWrites taskCells task_covers)

local instance waitsReaching : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String}

theorem waits_new (state : State) (kind : OpenKind) (o : Occurrence) : (state.openItem kind o).queuedSignals = state.queuedSignals ∧ (state.openItem kind o).interrupted = state.interrupted ∧
    ∃ item : OpenItem, item.site = .wait ∧ item.scope = o.scope ∧ (state.openItem kind o).openItems = state.openItems.insert item.id item := by
  rw [openItem_eq, putItem_eq]
  exact ⟨rfl, rfl, _, rfl, rfl, rfl⟩

theorem ended_rest {w : State} (quiet : releases ctx w.writes w = []) : (ended ctx v flow scope task w).queuedSignals = w.queuedSignals ∧ (ended ctx v flow scope task w).interrupted = w.interrupted ∧ (ended ctx v flow scope task w).openItems = w.openItems := by
  simp [ended, writeEnded, quiet, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]

theorem opened_rest (s : State) : (openedTask v flow task scope type_ s).1.queuedSignals = s.queuedSignals ∧ (openedTask v flow task scope type_ s).1.interrupted = s.interrupted := by
  simp [openedTask, beginOccurrence_eq, takeToken_eq]

/-- What `arrive_leaves` does not say: no signal queued, no mark, and the item its own occurrence's wait. -/
theorem arrive_rest (wired : Wired ctx) (plain : PlainTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    t.queuedSignals = s.queuedSignals ∧ t.interrupted = s.interrupted ∧ ∃ item : OpenItem, item.site = .wait ∧ item.scope = scope ∧ t.openItems = s.openItems.insert item.id item := by
  obtain ⟨_, stages⟩ := arrive_stages wired plain typed target unmarked unseeded s start
  have whole : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [stages] at whole
  cases made : behaves ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, lift, made, Except.map, Except.mapError] at whole
  | ok w =>
    have quiet := Arrives.quiet plain ⟨s, start, rfl⟩ made
    simp only [andThen, lift, made, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole
    subst whole
    obtain ⟨detail, shape⟩ := behaves_opens plain made
    obtain ⟨_, _, _, _, items, _⟩ := openedTask_kept (u := v) (f := flow) (d := task) (σ := scope) (type_ := type_) s
    have kept := opened_rest (v := v) (flow := flow) (task := task) (scope := scope) (type_ := type_) s
    obtain ⟨n1, n2, item, wait, at_, n3⟩ := waits_new (openedTask v flow task scope type_ s).1 (.userTask detail) (begunTask v flow task scope)
    rw [← shape] at n1 n2 n3
    have none_ : releases ctx w.writes w = [] := by rw [quiet.unwritten]; simp [releases]
    obtain ⟨f1, f2, f3⟩ := ended_rest (v := v) (flow := flow) (scope := scope) (task := task) none_
    exact ⟨f1.trans (n1.trans kept.1), f2.trans (n2.trans kept.2), item, wait, at_, f3.trans (n3.trans (by rw [items]))⟩

end K5bArrived

#print axioms K5bCommitting.closure_keys
#print axioms K5bArrived.arrive_rest
