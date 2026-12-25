module
public import Onward
public import Committing
public import Deciding
public import Arrived

import all Resting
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
import all Opening
import all Serving
import all Stands
import all Bound
import all Persisting
import all Completed
import all Kernel.Laws.Step.Inputs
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
import all Onward
import all Committing
import all Deciding
import all Arriving
import all Kernel.Proofs.State
import all Kernel.Laws.Step.Compacted

/-!
# Spike (K5b, eleventh pilot): the class lasts over every reachable state

A reachable state is one a start and completions of User Tasks lead to. For a program of the class each such state that runs is one the next opening
reads the class from, so the conclusion of `ClosuresAgree` holds at every one of them. Nothing of a state is computed: the class goes from the opening
through the closure (`kept_steps`), and over the commit (`Standing.commits`).
-/

@[expose] public section

namespace K5bEnduring

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Agreement Kernel.Proofs.Concurrency.Schedules
open Kernel.Proofs.Concurrency.Equal (Unlistened)
open K5bLanes K5bTies K5bDue K5bOpening K5bOnward K5bCommitting K5bResting K5bExchange
open Kernel.Laws.AdmissionRegistry (StageOne)
open K5bAccuracy (Wired)
open Kernel.Proofs.Concurrency.Equal (runningOf atOrBelow_suffix)

local instance waitsLasting : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {R opens : ElementId → Prop} {good : FlowId → Prop} {b s t : State} {input : Input}

/-! ## The commit's keys -/

/-- **What the commit asks of a settled state's keys**, of every program, input and opening. -/
theorem closure_keys {before : Option State} {clocked start : State} {settled : State × RunLog} {fuel work : Nat} {log : RunLog}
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

/-! ## The instance's end -/

theorem conclude_status {v : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {after : State} (unlistened : Unlistened ctx) (cancelled : t.draft.cancelled = []) (unwritten : t.writes = [])
    (ran : conclude Registry.hooks ctx v cause element owner t = .ok after) : after.status = t.status := by
  have quiet : ∀ u, Registry.hooks.written ctx [] u = .ok u := fun u => by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  unfold conclude at ran
  simp only [cancelled, List.foldlM_nil, pure, Except.pure, bind, Except.bind, unlistened.processEnd, unwritten, List.drop_nil, quiet, queueReleases_eq] at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · cases ran
        simp [queueBatch_grouped_eq, journalDraft_eq]

section
variable {u : State} {le : Issue → Issue → Bool} (bare : u.clearedOccurrences le State.root [] = [])
include bare
theorem clear_cancelled : (u.clearInside le State.root).draft.cancelled = u.draft.cancelled := by
  unfold State.clearInside State.recordCancelled
  simp only [bare, List.filter_nil, List.append_nil]
omit bare in
theorem clear_writes : (u.clearInside le State.root).writes = u.writes := by
  unfold State.clearInside State.recordCancelled; rfl
omit bare in
theorem clear_signals : (u.clearInside le State.root).batchSignals = u.batchSignals := by
  unfold State.clearInside State.recordCancelled; rfl
end

theorem cleared_none {u : State} {le : Issue → Issue → Bool} (none_ : u.occurrences = []) (ready : RangeKeyed u) : u.clearedOccurrences le State.root [] = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun o inside => ?_
  have := ((mem_clearedOccurrences_iff ready _ _ o).mp inside).1
  rw [none_] at this; cases this

theorem absorb_none {n : Nat} {u after : State} (none_ : u.batchSignals = []) (ran : absorb Registry.hooks ctx n u = .ok after) : after = u := by
  unfold absorb at ran
  rw [none_, List.drop_nil] at ran
  exact (Except.ok.inj ran).symm

theorem finish_status {u after : State} {v : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {n : Nat} {le : Issue → Issue → Bool} (unlistened : Unlistened ctx) (bare : u.clearedOccurrences le State.root [] = [])
    (cancelled : u.draft.cancelled = []) (unwritten : u.writes = []) (unqueued : u.batchSignals = []) {absorbed : State} (taken : absorb Registry.hooks ctx n (endInstance le .completed none u) = .ok absorbed)
    (ran : conclude Registry.hooks ctx v cause element owner absorbed = .ok after) : after.status = .completed := by
  rw [endInstance_eq] at taken
  have same := absorb_none (u := { u.clearInside le State.root with status := .completed, failure := none }) (show (u.clearInside le State.root).batchSignals = [] from (clear_signals (u := u) (le := le)).trans unqueued) taken
  subst same
  exact conclude_status (t := { u.clearInside le State.root with status := .completed, failure := none }) unlistened (show (u.clearInside le State.root).draft.cancelled = [] from (clear_cancelled bare).trans cancelled) (show (u.clearInside le State.root).writes = [] from (clear_writes (u := u) (le := le)).trans unwritten) ran

/-- **The closure that ends the instance leaves it no longer running.** -/
theorem completion_ends {after : State} (unlistened : Unlistened ctx) (none_ : s.occurrences = []) (formed : WellFormed program s) (cancelled : s.draft.cancelled = []) (unwritten : s.writes = []) (unqueued : s.batchSignals = [])
    (ran : completion Registry.hooks ctx s = .ok after) : after.status ≠ .running := by
  obtain ⟨-, -, next, absorbed, made, taken, concluded⟩ := microStep_ok ran
  cases made
  have r := formed.rangeKeyed
  rw [finish_status unlistened (u := { s with issuing := .ofRoot (.idle []), issueNext := 0 }) (cleared_none none_ ⟨r.1, r.2, r.3, r.4, r.5, r.6⟩) cancelled unwritten unqueued taken concluded]
  exact fun no => by cases no

/-- Where the root is idle nothing stands. -/
theorem bare_root (flat : Flat ctx R s) (idle : s.idle State.root = true) : s.occurrences = [] := by
  have formed := flat.rest.formed
  rw [Laws.State.idle_busyScopes formed.busy, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at idle
  refine List.eq_nil_iff_forall_not_mem.mpr fun o inside => ?_
  obtain ⟨id, found⟩ := mem_occurrenceList.mp inside
  obtain ⟨entry, stands, same⟩ := List.mem_map.mp (formed.owned.occurrenceScopes _ inside)
  obtain ⟨key, there⟩ := mem_scopeList.mp stands
  rw [← formed.distinct.scopesKeyed _ _ there] at there
  have leaf := idle_leaf formed idle there
  by_cases root : entry.id = State.root
  · refine idle ?_
    rw [busyScopes_eq]; simp only [List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨inside, flat.begun _ _ found⟩, same.symm.trans root⟩)))
  · have within : State.atOrBelow State.root entry.id = true := atOrBelow_suffix.mpr List.nil_suffix
    simp only [State.atOrBelow, Bool.or_eq_true, beq_iff_eq] at within
    exact within.elim (fun is_ => root is_) leaf

/-! ## The closure -/

theorem runs_keep (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) {c m : Config} {trace : List Action} (runs : Runs (closure Registry.hooks ctx) c trace m) (kept : Kept_ ctx R opens good c) : Kept_ ctx R opens good m := by
  induction runs with
  | nil => exact kept
  | cons offered ran _ ih => exact ih (kept_steps wired asked laid kept offered ran)

/-- **Where a closure of the class rests, nothing waits but what a completion ends.** -/
theorem closure_rests (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (laid : Laid ctx R opens good) {start : State} (along : Along ctx R opens good { start with reporting := [] }) (sole : Sole { start with reporting := [] })
    {trace : List Action} {settled : State × RunLog} (run : MRuns Registry.hooks (due ctx) (Metered.initial ctx start) trace (.ok settled)) (running : settled.1.status = .running) :
    Along ctx R opens good settled.1 ∧ Silent settled.1 ∧ settled.1.queuedTokens = ∅ ∧ idleChecks settled.1 = [] := by
  have begins : Kept_ ctx R opens good (K5bTies.at_ (Metered.initial ctx start)) := .inr ⟨rfl, along, sole⟩
  cases run with
  | @settled _ m reach rest =>
    rcases runs_keep wired asked laid (reaches_runs reach) begins with no | ⟨-, along, sole⟩
    · cases no
    · replace along : Along ctx R opens good m.state := along
      replace sole : Sole m.state := sole
      rcases rest with stopped | ⟨-, rested, -, -⟩
      · exact (stopped running).elim
      · have nothing : ∀ e, ¬ Due m.state e := fun e due => by
          have := due.1
          rw [show enabledUnits m.state none (idleChecks m.state) = [] from rested] at this; cases this
        have silent : Silent m.state := fun key => by
          cases found : m.state.queuedSignals[key]? with
          | none => rfl
          | some signal => exact (nothing _ (sole_due sole found)).elim
        refine ⟨along, silent, Std.ExtTreeMap.ext_getElem? fun key => ?_, List.eq_nil_iff_forall_not_mem.mpr fun entry inside => ?_⟩
        · cases found : m.state.queuedTokens[key]? with
          | none => simp
          | some token => exact (nothing _ (waits_due silent (e := .token key token) found)).elim
        · exact nothing _ (waits_due silent (e := .idle entry) ⟨inside, fun key _ found => by rw [silent key] at found; cases found⟩)
  | @finished _ m after reach _ finishes _ ran =>
    rcases runs_keep wired asked laid (reaches_runs reach) begins with no | ⟨-, along, -⟩
    · cases no
    · replace along : Along ctx R opens good m.state := along
      have run := along.flat.rest.running
      simp only [runningOf, Prod.mk.injEq] at run
      exact (completion_ends (K5bSilent.silent wired.stage.admitted) (bare_root along.flat finishes.2.2.2.1) along.flat.rest.formed (by rw [run.2.2.2.2.2.2]) run.2.2.2.2.2.1 run.2.2.2.1 ran running).elim

/-- What a path's state at rest hands on. -/
theorem standing_of (along : Along ctx R opens good s) (idleless : idleChecks s = []) : Standing ctx.program R s ∧ Named ctx R s := by
  have flat := along.flat
  have formed := flat.rest.formed
  have run := flat.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have recorded : ∀ {o}, o ∈ s.occurrences → s.occurrenceMap[o.id]? = some o := fun inside => (mem_occurrenceList_keyed formed.distinct.occurrencesKeyed).mp inside
  have entered : ∀ {entry}, entry ∈ s.scopes → s.scopeMap[entry.id]? = some entry := fun inside => (mem_scopeList_keyed formed.distinct.scopesKeyed).mp inside
  refine ⟨⟨flat.resting along.seated, flat.whole.bound, flat.rest.compact, fun entry inside => along.stays.uncalled _ _ (entered inside), idleless, ⟨run.2.1, run.2.2.2.2.1⟩, fun item inside => ?_, fun o inside element outer around declared rootless same => ?_⟩,
    fun o inside => along.stays.named _ _ (recorded inside)⟩
  · obtain ⟨key, found⟩ := mem_itemList.mp inside
    exact along.stays.unattached key item found
  · exact along.stays.levels _ _ (recorded inside) element declared rootless outer (same ▸ entered around)

/-! ## One input -/

/-- **A committed input as its closure and its commit.** -/
theorem step_parts {before : Option State} {clocked start : State} (invariant : program.options.branchSchedule = .orderInvariant) (rolled : program.options.continuationFailure = .rolledBack) (rests : ∀ state, before = some state → AtRest Registry.hooks program state)
    (opened : inputOpening Registry.hooks program before input = .ok (clocked, start)) (ran : step Registry.hooks program before input = .ok b) :
    ∃ settled : State × RunLog, settle Registry.hooks (inputCtx Registry.hooks program before input) (closureBound (inputCtx Registry.hooks program before input)) (closureWorkBound (inputCtx Registry.hooks program before input)) (RunLog.record {} (.ofRoot .input)) [] start = .ok settled ∧
      orderJournal program.options.branchSchedule clocked (.ok settled) = .ok b := by
  have loops := (Agreement.inputOpening_settles (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts) Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
    (complete_keeps (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts) Proofs.Step.bodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts) Proofs.Step.registered_framing rests
    (fun _ _ _ => ⟨Proofs.Step.initial_wellFormed program _ _ _, (Proofs.State.initial_between _ _ _).1⟩) opened).2
  rw [step_opening rolled, opened] at ran
  change Laws.Step.closing program clocked (settling Registry.hooks (inputCtx Registry.hooks program before input) clocked start) = .ok b at ran
  rw [loops] at ran
  generalize settle Registry.hooks (inputCtx Registry.hooks program before input) (closureBound (inputCtx Registry.hooks program before input)) (closureWorkBound (inputCtx Registry.hooks program before input)) (RunLog.record {} (.ofRoot .input)) [] start = looped at ran
  cases looped with
  | error e => rw [closing_error] at ran; cases ran
  | ok settled =>
    unfold Laws.Step.closing at ran
    obtain ⟨made, ordered, bounded⟩ := bind_ok ran
    obtain ⟨rfl, -⟩ := boundIdentities_ok.mp bounded
    exact ⟨settled, rfl, ordered⟩

/-- The kernel's own closure is a run of `due`. -/
theorem kernel_due (invariant : program.options.branchSchedule = .orderInvariant) {start : State} {settled : State × RunLog}
    (looped : settle Registry.hooks (closureCtx Registry.hooks program input) (closureBound (closureCtx Registry.hooks program input)) (closureWorkBound (closureCtx Registry.hooks program input)) (RunLog.record {} (.ofRoot .input)) [] start = .ok settled) :
    ∃ trace, MRuns Registry.hooks (due (closureCtx Registry.hooks program input)) (Metered.initial (closureCtx Registry.hooks program input) start) trace (.ok settled) := by
  have named : (closureCtx Registry.hooks program input).program = program := inputCtx_program
  obtain ⟨trace, kernel⟩ := (settle_metered Registry.hooks _ _ _ _ _ _).mp looped
  have carries := kernel_carries (hooks := Registry.hooks) (ctx := closureCtx Registry.hooks program input) (by rw [named]; exact invariant) (fun _ _ => settleCtx_orderInvariant invariant)
  exact ⟨trace, carries.runs (show SameBut (Metered.initial (closureCtx Registry.hooks program input) start) (Metered.initial (closureCtx Registry.hooks program input) start) from rfl) kernel⟩

/-- What a commit makes of the names. -/
theorem Named.commits {u : State} {log : RunLog} {clocked : State} {schedule : BranchSchedule} (standing : Named ctx R u) (spec : compactSpec schedule clocked log (ordered log u) = .ok b) : Named ctx R b := fun o inside => by
  obtain ⟨old, was, rfl⟩ := compact_occurrenceRecord_of spec inside
  obtain ⟨role, continues, element⟩ := standing old was
  refine ⟨role, ?_, element⟩
  show commitRekey _ _ _ _ old.continuation = .flow
  rw [continues]
  exact Continuation.rekey_flow _ _

/-- The commit leaves the status as the closure did. -/
theorem commit_status {u : State} {log : RunLog} {clocked : State} {schedule : BranchSchedule} (made : orderJournal schedule clocked (.ok (u, log)) = .ok b) : b.status = u.status := by
  obtain ⟨_, _, same, made⟩ := orderJournal_ok made
  cases same
  unfold compact at made
  split at made
  · cases made; rfl
  · split at made
    · cases made
    · split at made
      · cases made
      · dsimp only at made
        cases made
        rw [advance_frame, renameTouched_frame, renameState_eq]

/-- **An input that commits hands the class on**, whatever the committed state is, unless the instance ended. -/
theorem lasts {before : Option State} {clocked start : State} (stage : StageOne program) (rolled : program.options.continuationFailure = .rolledBack) (reached : ∀ state, before = some state → Proofs.Concurrency.Committed Registry.hooks program state)
    (opened : inputOpening Registry.hooks program before input = .ok (clocked, start)) (laid : Laid (closureCtx Registry.hooks program input) R opens good)
    (along : Along (closureCtx Registry.hooks program input) R opens good { start with reporting := [] }) (sole : Sole { start with reporting := [] })
    (ran : step Registry.hooks program before input = .ok b) (running : b.status = .running) : Standing program R b ∧ Named (closureCtx Registry.hooks program input) R b := by
  have named : (closureCtx Registry.hooks program input).program = program := inputCtx_program
  have rests := fun state given => Proofs.Step.committed_atRest (reached state given)
  have formedB : WellFormed program b := (Proofs.Step.committed_atRest (by
    cases before with
    | none => exact .start ran
    | some a => exact .step (reached a rfl) ran)).formed
  obtain ⟨⟨u, log⟩, looped, made⟩ := step_parts stage.invariant rolled rests opened ran
  obtain ⟨formed, counted, keys⟩ := closure_keys rests opened looped
  rw [inputCtx_orderInvariant stage.invariant] at looped
  obtain ⟨trace, run⟩ := kernel_due stage.invariant looped
  have asks : K5bDue.Asked (closureCtx Registry.hooks program input).program := by rw [named]; exact asked_of_stage stage
  rw [commit_status made] at running
  obtain ⟨along, -, tokenless, idleless⟩ := closure_rests (K5bAccuracy.wired_input stage) asks laid along sole run running
  have run := along.flat.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have batches : u.batchSignals = [] ∧ u.batchTokens = [] ∧ u.batchIntents = [] := ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1⟩
  obtain ⟨standing, names⟩ := standing_of along idleless
  rw [named] at standing
  exact ⟨Standing.commits standing formed keys counted tokenless batches formedB made, Named.commits names (orderJournal_spec formed counted batches made)⟩

/-! ## Every reachable state -/

/-- An input that brings no choice, no issuer and no answer is run in the start's context. -/
abbrev plainCtx (program : Program) : Ctx := closureCtx Registry.hooks program (.start { instanceId := "" })

theorem start_ctx {payload : StartInput} (choices : payload.conditionChoices = []) (issuer : payload.issuer = none) (answers : payload.answers = []) : closureCtx Registry.hooks program (.start payload) = plainCtx program := by
  unfold plainCtx Agreement.closureCtx inputCtx
  simp only [inputHead, inputAnswers, choices, issuer, answers]

theorem untaken (ctx : Ctx) (chain : TakeOrder) (resumed : State → Option Occurrence) : withTakeOrder ctx none chain resumed = ctx := by
  unfold withTakeOrder; cases ctx.program.options.branchSchedule <;> rfl

theorem command_ctx {data : CommandInput} (choices : data.conditionChoices = []) (issuer : data.issuer = none) (answers : data.answers = []) : closureCtx Registry.hooks program (.command data) = plainCtx program := by
  unfold plainCtx Agreement.closureCtx inputCtx
  simp only [untaken, inputHead, inputAnswers, choices, issuer, answers]

/-- Admission refuses the other values of both options under this order. -/
theorem options_of_stage (stage : StageOne program) : program.options.continuationFailure = .rolledBack ∧ program.options.submission = .outputSet := by
  have same := Laws.AdmissionRegistry.standards_of_admit stage.admitted stage.invariant
  rw [same]; exact ⟨rfl, rfl⟩

/-- **What the program owes**, in one place. -/
structure Owes (program : Program) (starts : StartInput → Prop) (R opens : ElementId → Prop) (good : FlowId → Prop) : Prop where
  stage : StageOne program
  unlimited : program.options.scopeChainSubmissionBytes = none
  laid : Laid (plainCtx program) R opens good
  exits : Exits (plainCtx program) good
  plain : ∀ payload, starts payload → payload.conditionChoices = [] ∧ payload.issuer = none ∧ payload.answers = []
  /-- What a start's opening leaves is of the class. -/
  begins : ∀ payload clocked start, starts payload → inputOpening Registry.hooks program none (.start payload) = .ok (clocked, start) → Along (plainCtx program) R opens good { start with reporting := [] } ∧ Sole { start with reporting := [] }

/-- The completion of a User Task that submits nothing. -/
structure Completes_ (data : CommandInput) : Prop where
  choices : data.conditionChoices = []
  issuer : data.issuer = none
  answers : data.answers = []
  action : data.action = .completeUserTask []

/-- **A state a start and completions of User Tasks lead to.** -/
inductive Served (program : Program) (starts : StartInput → Prop) : State → Prop where
  | start {payload : StartInput} {b : State} : starts payload → step Registry.hooks program none (.start payload) = .ok b → Served program starts b
  | next {b b' : State} {data : CommandInput} : Served program starts b → Completes_ data → step Registry.hooks program (some b) (.command data) = .ok b' → Served program starts b'

variable {starts : StartInput → Prop}

theorem Served.committed (served : Served program starts b) : Proofs.Concurrency.Committed Registry.hooks program b := by
  induction served with
  | start _ ran => exact .start ran
  | next _ _ ran ih => exact .step ih ran

theorem opening_of {before : Option State} (rolled : program.options.continuationFailure = .rolledBack) (ran : step Registry.hooks program before input = .ok b) : ∃ clocked start, inputOpening Registry.hooks program before input = .ok (clocked, start) := by
  rw [step_opening rolled] at ran
  cases opened : inputOpening Registry.hooks program before input with
  | error e => rw [opened] at ran; cases ran
  | ok pair => exact ⟨_, _, rfl⟩

theorem opening_running {clocked start : State} (opened : inputOpening Registry.hooks program (some b) input = .ok (clocked, start)) : b.status = .running := by
  cases inputOpening_ok opened with
  | running running => exact running

/-- **The class lasts**: every reachable state that runs is one the next opening reads the class from. -/
theorem Served.standing (owes : Owes program starts R opens good) (served : Served program starts b) (running : b.status = .running) : Standing program R b ∧ Named (plainCtx program) R b := by
  induction served with
  | @start payload b asked ran =>
    obtain ⟨clocked, start, opened⟩ := opening_of (options_of_stage owes.stage).1 ran
    obtain ⟨choices, issuer, answers⟩ := owes.plain payload asked
    have same := start_ctx (program := program) choices issuer answers
    obtain ⟨along, sole⟩ := owes.begins _ _ _ asked opened
    have := lasts owes.stage (options_of_stage owes.stage).1 (fun _ none_ => by cases none_) opened (same ▸ owes.laid) (same ▸ along) sole ran running
    rw [same] at this; exact this
  | @next b b' data served asked ran ih =>
    obtain ⟨clocked, start, opened⟩ := opening_of (options_of_stage owes.stage).1 ran
    have same := command_ctx (program := program) asked.choices asked.issuer asked.answers
    obtain ⟨standing, names⟩ := ih (opening_running opened)
    obtain ⟨along, sole⟩ := task_begins owes.stage served.committed standing (same ▸ owes.laid) (same ▸ names) (same ▸ owes.exits) (options_of_stage owes.stage).2 owes.unlimited asked.action opened
    have := lasts owes.stage (options_of_stage owes.stage).1 (fun _ given => by cases given; exact served.committed) opened (same ▸ owes.laid) along sole ran running
    rw [same] at this; exact this

/-- **The conclusion of `ClosuresAgree` at every reachable state**: from any state a start and completions of User Tasks lead to, and the completion of any
User Task there, for every pair of claimed schedules. -/
theorem served_agrees (owes : Owes program starts R opens good) (served : Served program starts b) {data : CommandInput} (asked : Completes_ data) {clocked start : State} (opened : inputOpening Registry.hooks program (some b) (.command data) = .ok (clocked, start)) :
    ∀ (schedule schedule' : Sched), Claimed (closureCtx Registry.hooks program (.command data)) schedule → Claimed (closureCtx Registry.hooks program (.command data)) schedule' →
      ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns Registry.hooks schedule (Metered.initial (closureCtx Registry.hooks program (.command data)) start) trace (.ok settled) → Laws.Step.closing program clocked (.ok settled) = .ok left →
      Agrees Registry.hooks program (closureCtx Registry.hooks program (.command data)) clocked start left schedule' := by
  obtain ⟨standing, names⟩ := served.standing owes (opening_running opened)
  have same := command_ctx (program := program) asked.choices asked.issuer asked.answers
  exact task_agrees owes.stage served.committed standing (same ▸ owes.laid) (same ▸ names) (same ▸ owes.exits) (options_of_stage owes.stage).2 owes.unlimited asked.action opened

/-- And at the start. -/
theorem started_agrees (owes : Owes program starts R opens good) {payload : StartInput} (asked : starts payload) {clocked start : State} (opened : inputOpening Registry.hooks program none (.start payload) = .ok (clocked, start)) :
    ∀ (schedule schedule' : Sched), Claimed (closureCtx Registry.hooks program (.start payload)) schedule → Claimed (closureCtx Registry.hooks program (.start payload)) schedule' →
      ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
      MRuns Registry.hooks schedule (Metered.initial (closureCtx Registry.hooks program (.start payload)) start) trace (.ok settled) → Laws.Step.closing program clocked (.ok settled) = .ok left →
      Agrees Registry.hooks program (closureCtx Registry.hooks program (.start payload)) clocked start left schedule' := by
  obtain ⟨choices, issuer, answers⟩ := owes.plain payload asked
  have same := start_ctx (program := program) choices issuer answers
  obtain ⟨along, sole⟩ := owes.begins _ _ _ asked opened
  exact committed_agrees owes.stage (fun _ none_ => by cases none_) opened (same ▸ owes.laid) (same ▸ along) sole

end K5bEnduring

#print axioms K5bEnduring.closure_keys
#print axioms K5bEnduring.completion_ends
#print axioms K5bEnduring.closure_rests
#print axioms K5bEnduring.standing_of
#print axioms K5bEnduring.lasts
#print axioms K5bEnduring.Served.standing
#print axioms K5bEnduring.served_agrees
#print axioms K5bEnduring.started_agrees
