module
public import Resting
import all Resting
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
# What the path's class keeps across a commit

`Resting` is what `K5bLanes.Flat` and `Seated` say of what stands, with nothing said of queued work. A settled closure's commit renames every
identity it issued, and `Resting` survives the renaming, so the next input's closure finds it.
-/

@[expose] public section

namespace K5bResting

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State K5bLanes

variable {ctx : Ctx} {R : ElementId → Prop} {program : Program} {schedule : BranchSchedule} {log : RunLog} {start s b : State}

/-- **What stands of a path's state.** -/
structure Resting (program : Program) (R : ElementId → Prop) (s : State) : Prop where
  unlooped : s.slots.multiInstanceMap = ∅
  runless : s.slots.compensation.runMap = ∅
  unretained : s.slots.compensation.retained = ∅
  unheld : s.slots.heldMap = ∅
  unparked : s.slots.parkedMap = ∅
  unmarked : s.interrupted = ∅
  itemless : ∀ item ∈ itemList s.openItems, item.passive = false
  begun : ∀ o ∈ s.occurrences, o.begun = true
  rooms : ∀ entry ∈ s.scopes, entry.id ≠ State.root → entry.calledInstance = none ∧
    ∃ o ∈ s.occurrences, entry.occurrence = some o.id ∧ entry.element = some o.element ∧ R o.element ∧ o.role = .element ∧ o.continuation = .flow
  unhosted : ∀ entry ∈ s.scopes, ∀ h, entry.occurrence = some h → ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ h ∧ item.attachedTo ≠ some h
  sole : ∀ entry ∈ s.scopes, ∀ entry' ∈ s.scopes, ∀ h, entry.occurrence = some h → entry'.occurrence = some h → entry.id = entry'.id
  seated : ∀ entry ∈ s.scopes, ∀ o ∈ s.occurrences, ∀ element, ∀ outer ∈ s.scopes, entry.occurrence = some o.id → program.element? o.element = some element →
    o.scope ≠ State.root → outer.id = o.scope → element.header.parent = outer.element

theorem _root_.K5bLanes.Flat.resting (flat : Flat ctx R s) (seated : Seated ctx.program s) : Resting ctx.program R s := by
  have formed := flat.whole.mixed.placed.1
  have inner_ : ∀ {entry}, entry ∈ s.scopes → s.scopeMap[entry.id]? = some entry := fun inside => (mem_scopeList_keyed formed.distinct.scopesKeyed).mp inside
  have recorded : ∀ {o}, o ∈ s.occurrences → s.occurrenceMap[o.id]? = some o := fun inside => (mem_occurrenceList_keyed formed.distinct.occurrencesKeyed).mp inside
  exact {
    unlooped := flat.unlooped, runless := flat.runless, unretained := flat.unretained, unheld := flat.unheld, unparked := flat.unparked, unmarked := flat.unmarked
    itemless := fun item inside => by obtain ⟨key, found⟩ := mem_itemList.mp inside; exact flat.itemless key item found
    begun := fun o inside => flat.begun _ _ (recorded inside)
    rooms := fun entry inside other => by
      obtain ⟨-, uncalled, o, owns, record, more⟩ := flat.rooms _ _ (inner_ inside) other
      exact ⟨uncalled, o, mem_occurrenceList.mpr ⟨_, record⟩, owns, more⟩
    unhosted := fun entry inside h owns => flat.unhosted _ _ _ (inner_ inside) owns
    sole := fun entry inside entry' inside' h owns owns' => flat.sole _ _ _ _ h (inner_ inside) (inner_ inside') owns owns'
    seated := fun entry inside o there element outer around owns declared rootless is_ =>
      seated _ entry o element outer (inner_ inside) owns (recorded there) declared rootless (is_ ▸ inner_ around) }

theorem empty_fold {α β γ δ : Type} [Ord α] [Std.TransOrd α] [Ord γ] [Std.TransOrd γ] {m : Std.ExtTreeMap α β} (none_ : m = ∅) (f : Std.ExtTreeMap γ δ → α → β → Std.ExtTreeMap γ δ) (init : Std.ExtTreeMap γ δ) : m.foldl f init = init := by
  subst none_; rfl

variable {u : State}

theorem hosts (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) {x : OccurrenceId} {o : Occurrence} (issued : OccurrenceIssued u x) (inside : o ∈ u.occurrences)
    (same : renameId (commitRenaming schedule start log u) x = renameId (commitRenaming schedule start log u) o.id) : x = o.id := renamed_apart facts.counted facts.issued facts.owned facts.rooted keys issued inside same

theorem issued_ (facts : OrderedFacts start u) {o : Occurrence} (inside : o ∈ u.occurrences) : OccurrenceIssued u o.id := facts.issued.occurrences _ inside

theorem owned (facts : OrderedFacts start u) {entry : ScopeOccurrence} (inside : entry ∈ u.scopes) {h : OccurrenceId} (owns : entry.occurrence = some h) : ∃ o ∈ u.occurrences, o.id = h :=
  let ⟨o, there, is_, _⟩ := facts.owned.scopeOwners _ inside h owns; ⟨o, there, is_⟩

theorem rootly (facts : OrderedFacts start u) {entry : ScopeOccurrence} (inside : entry ∈ u.scopes) : renameScope (commitRenaming schedule start log u) entry.id = State.root ↔ entry.id = State.root :=
  renamed_root facts.rooted (renameBy_fixes _) (ScopeIssued.layered (facts.issued.scopes _ inside))

theorem compensations (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : b.slots.compensation.runMap = ∅ ∧ b.slots.compensation.retained = ∅ := by
    have runs_ : u.slots.compensation.runMap = ∅ := resting.runless
    have retained_ : u.slots.compensation.retained = ∅ := resting.unretained
    rcases compact_compensation spec with ⟨_, rfl⟩ | moved
    · exact ⟨runs_, retained_⟩
    · rw [moved, renameSlots_eq]
      have noRuns : touchedRunsOf u.slots.compensation = [] := by unfold touchedRunsOf touchedFound; rw [runs_]; simp
      have noRetained : touchedRetainedOf u.slots.compensation = [] := by unfold touchedRetainedOf touchedFound; rw [retained_]; simp
      dsimp only
      rw [noRuns]
      refine ⟨?_, ?_⟩
      · show (Compensations.moveRuns [] [] _).runMap = ∅
        exact runs_
      · unfold renameRetained; rw [noRetained]; exact retained_

theorem unmarked_ (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : b.interrupted = ∅ := by
    rcases compact_cases spec with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact resting.unmarked
    · unfold compacted
      rw [advance_frame, renameState_eq]
      exact empty_fold resting.unmarked _ _

theorem rooms_ (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : ∀ entry ∈ b.scopes, entry.id ≠ State.root → entry.calledInstance = none ∧
    ∃ o ∈ b.occurrences, entry.occurrence = some o.id ∧ entry.element = some o.element ∧ R o.element ∧ o.role = .element ∧ o.continuation = .flow := fun entry inside other => by
  obtain ⟨old, was, is_⟩ := compact_scope_of spec inside
  rw [is_.id] at other
  obtain ⟨uncalled, o, there, owns, element, room, role, continues⟩ := resting.rooms old was fun root => other ((rootly facts was).mpr root)
  refine ⟨by rw [is_.calledInstance, uncalled]; rfl, _, compact_occurrenceRecord_mem spec (occurrences_apart facts.counted facts.issued facts.owned facts.rooted keys keyed) there, by rw [is_.occurrence, owns]; rfl, by rw [is_.element]; exact element, room, role, ?_⟩
  show commitRekey schedule start log u o.continuation = .flow
  rw [continues]; exact Continuation.rekey_flow _ _

theorem unhosted_ (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : ∀ entry ∈ b.scopes, ∀ h, entry.occurrence = some h → ∀ item ∈ itemList b.openItems, item.id.occurrence ≠ h ∧ item.attachedTo ≠ some h := fun entry inside h owns item there => by
  obtain ⟨old, was, is_⟩ := compact_scope_of spec inside
  obtain ⟨it, wait, rfl⟩ := compact_item spec there
  rw [is_.occurrence] at owns
  obtain ⟨h', owns', rfl⟩ := Option.map_eq_some_iff.mp owns
  obtain ⟨o, stands, rfl⟩ := owned facts was owns'
  obtain ⟨one, two⟩ := resting.unhosted old was _ owns' it wait
  refine ⟨fun same => ?_, fun same => ?_⟩
  · rw [renamedItem_occurrence] at same
    exact one (hosts facts keys (item_issued facts.issued facts.owned (s := u) wait) stands same)
  · rw [openItem_attachedTo_def] at same two
    rw [mapHost_host?] at same
    obtain ⟨host, at_, named⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨o', stands', rfl, _⟩ := facts.owned.attachments it wait host (by rw [openItem_attachedTo_def]; exact at_)
    rw [hosts facts keys (issued_ facts stands') stands named] at at_
    exact two at_

theorem sole_ (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : ∀ entry ∈ b.scopes, ∀ entry' ∈ b.scopes, ∀ h, entry.occurrence = some h → entry'.occurrence = some h → entry.id = entry'.id := fun entry inside entry' inside' h owns owns' => by
  obtain ⟨old, was, is_⟩ := compact_scope_of spec inside
  obtain ⟨old', was', is_'⟩ := compact_scope_of spec inside'
  rw [is_.occurrence] at owns; rw [is_'.occurrence] at owns'
  obtain ⟨x, ownsX, rfl⟩ := Option.map_eq_some_iff.mp owns
  obtain ⟨y, ownsY, same⟩ := Option.map_eq_some_iff.mp owns'
  obtain ⟨o, stands, rfl⟩ := owned facts was ownsX
  obtain ⟨o', stands', rfl⟩ := owned facts was' ownsY
  rw [hosts facts keys (issued_ facts stands') stands same] at ownsY
  rw [is_.id, is_'.id, resting.sole old was old' was' _ ownsX ownsY]

theorem seated_ (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : ∀ entry ∈ b.scopes, ∀ o ∈ b.occurrences, ∀ element, ∀ outer ∈ b.scopes, entry.occurrence = some o.id → program.element? o.element = some element →
    o.scope ≠ State.root → outer.id = o.scope → element.header.parent = outer.element := fun entry inside o there element outer around owns declared rootless at_ => by
  obtain ⟨old, was, is_⟩ := compact_scope_of spec inside
  obtain ⟨r, stands, rfl⟩ := compact_occurrenceRecord_of spec there
  obtain ⟨above, was', is_'⟩ := compact_scope_of spec around
  rw [is_.occurrence] at owns
  obtain ⟨x, ownsX, same⟩ := Option.map_eq_some_iff.mp owns
  obtain ⟨o', stands', rfl⟩ := owned facts was ownsX
  rw [hosts facts keys (issued_ facts stands') stands same] at ownsX
  have scope_ : r.scope ∈ scopeIds u := facts.owned.occurrenceScopes r stands
  obtain ⟨holder, holds, is_r⟩ := List.mem_map.mp scope_
  rw [is_'.id] at at_
  have level : above.id = r.scope := renameScope_apart facts.counted facts.rooted (facts.issued.scopes above was') scope_ at_
  rw [is_'.element]
  refine resting.seated old was r stands element above was' ownsX declared (fun root => rootless ?_) level
  show renameScope _ r.scope = State.root
  rw [← level]; exact (rootly facts was').mpr (level.trans root)

/-- **The commit's renaming keeps it.** -/
theorem Resting.compacts (resting : Resting program R u) (facts : OrderedFacts start u) (keys : ∀ o ∈ u.occurrences, o.id.scope = o.scope) (keyed : OccurrencesKeyed u.occurrenceMap) (spec : compactSpec schedule start log u = .ok b) : Resting program R b where
  unlooped := by rw [compact_slots spec, renameSlots_eq]; exact empty_fold resting.unlooped _ _
  runless := (compensations resting facts keys keyed spec).1
  unretained := (compensations resting facts keys keyed spec).2
  unheld := by rw [compact_slots spec, renameSlots_eq]; exact empty_fold resting.unheld _ _
  unparked := by rw [compact_slots spec, renameSlots_eq]; exact empty_fold resting.unparked _ _
  unmarked := unmarked_ resting facts keys keyed spec
  itemless := fun item inside => by
    obtain ⟨old, was, rfl⟩ := compact_item spec inside
    have := resting.itemless old was
    rw [openItem_passive_def] at this ⊢
    show (old.site.mapHost _).passive = false
    revert this
    cases old.site <;> unfold ItemSite.mapHost ItemSite.passive <;> exact fun h => h
  begun := fun o inside => by obtain ⟨old, was, rfl⟩ := compact_occurrenceRecord_of spec inside; exact resting.begun old was
  rooms := rooms_ resting facts keys keyed spec
  unhosted := unhosted_ resting facts keys keyed spec
  sole := sole_ resting facts keys keyed spec
  seated := seated_ resting facts keys keyed spec

/-- **The commit keeps it.** -/
theorem Resting.commits (resting : Resting program R s) (formed : WellFormed program s) (keys : ∀ o ∈ s.occurrences, o.id.scope = o.scope) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = []) (made : orderJournal schedule start (.ok (s, log)) = .ok b) : Resting program R b :=
  Resting.compacts (u := ordered log s) ⟨resting.unlooped, resting.runless, resting.unretained, resting.unheld, resting.unparked, resting.unmarked, resting.itemless, resting.begun, resting.rooms, resting.unhosted, resting.sole, resting.seated⟩
    (ordered_facts log formed counted batches) keys formed.distinct.occurrencesKeyed (orderJournal_spec formed counted batches made)

end K5bResting

#print axioms K5bResting.Resting.commits
