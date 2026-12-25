module

public import Walking
public import Meeting
public import Crossing
public import Exits
public import Closers
public import Scribes
public import Closes
public import Queued
import all Walking
import all Meeting
import all Crossing
import all Exits
import all Closers
import all Scribes
import all Closes
import all Queued
import all Splitter
import all Paths
import all Lanes
import all Signalled
import all Begun
import all Lineage
import all Mixed
import all Accuracy
import all Kernel.Laws.Step.Opening
import all Kernel.Laws.State
import all Kernel.Proofs.Concurrency.Agreement
import all Kernel.Proofs.Concurrency.Unframed
import all Allots
import all Passages
import all Throughs
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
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
import all Kernel.State.ParkedOrder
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
import all Kernel.Step.Offer
import all Kernel.Step.OfferQueue
import all Kernel.Step.Order
import all Kernel.Step.Root

/-!
# The exchange happens

A law about two completions that both ran says nothing where one of them fails. Here each succeeds, the second also after the first, and the concrete
program's two writing Sub-Processes give an instance in which nothing is assumed: both orders run, both end in one state.
-/

public section

namespace K5bSplitter

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Bridge (Apart')
open K5bGeneral K5bExchange K5bTies K5bClosers K5bLanes K5bDue
open K5bTallied (tally Stands)
open K5bAccuracy (Wired)

local instance waitsGoing : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}
  {writes writes' : List (String × Value)} {flows flows' : List FlowId}

/-- The outputs are written where each value lies in the domain and each name lands. -/
theorem wrote_goes {ref : OccurrenceKey} (within : ∀ b ∈ writes, inValueDomain ctx.program.options.bounds b.2 = true)
    (lands : ∀ b ∈ writes, ∀ u : State, u.slots = s.slots → ∃ target, landing ctx o.scope b.1 u = .ok target) (durable : s.transients = []) : ∃ t, wrote ctx o writes ref s = .ok t := by
  unfold wrote
  rw [Laws.Registry.hooks_writeOutputs]
  unfold Feature.Data.writeOutputs
  induction writes generalizing s with
  | nil => exact ⟨_, rfl⟩
  | cons first rest ih =>
    obtain ⟨name, value⟩ := first
    obtain ⟨target, land⟩ := lands _ List.mem_cons_self s rfl
    have one : Feature.Data.write ctx (penned ref) o.scope s (name, value) = .ok ((s.recordWrite target name (some value) (penned ref).source).setVariable target name value) := by
      rw [write_landing ctx (penned_plain ref), land, within _ List.mem_cons_self]
      simp [Except.bind, durable]
    rw [List.foldlM_cons, one]
    exact ih (fun b inside => within b (List.mem_cons_of_mem _ inside)) (fun b inside u same => lands b (List.mem_cons_of_mem _ inside) u (same.trans (by simp [setVariable_eq, State.recordWrite, State.recordWrites]))) (by simpa [setVariable_eq, State.recordWrite, State.recordWrites] using durable)

/-- **The completion succeeds.** -/
theorem closer_goes (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (within : ∀ b ∈ writes, inValueDomain ctx.program.options.bounds b.2 = true)
    (lands : ∀ b ∈ writes, ∀ u : State, u.slots = s.slots → ∃ target, landing ctx o.scope b.1 u = .ok target) (durable : s.transients = []) : ∃ t, tally ctx v x entry s = .ok t := by
  obtain ⟨h, same⟩ := closer_eq (v := v) wired model closes.idles
  obtain ⟨m, made⟩ := wrote_goes (ctx := ctx) (o := o) (ref := key s o) (s := K5bTallied.begins v s) within lands durable
  exact ⟨_, by rw [same, made]; rfl⟩

/-- **The second succeeds after the first**, as it does before it. -/
theorem closers_go (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (model : Model ctx o header payload type_ writes flows) (model' : Model ctx o' header' payload' type' writes' flows')
    (a : Pends ctx v x entry o s) (b : Pends ctx w x' entry' o' s) (pair : Pair v w o o') (untokened : s.queuedTokens[v]? = none) (apart : Apart' (closerEffect o writes) (closerEffect o' writes'))
    (ran : tally ctx v x entry s = .ok t) (ran' : tally ctx w x' entry' s = .ok u) : ∃ y, tally ctx w x' entry' t = .ok y := by
  have left := closer_left wired model a.closes ran
  have formed := (closer_whole wired asked whole a untokened left.bound ran).mixed.placed.1
  have after := a.survives wired model b pair formed ran
  obtain ⟨cells, -⟩ := closers_apart a.closes b.closes pair whole.called (free_of asked whole) a.unheld b.unheld apart
  obtain ⟨t', made, kept⟩ := (closer_held wired model a.closes).located s ⟨a.closes, rfl⟩ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  obtain ⟨y, one, _⟩ := (closer_held wired model' b.closes).located t ⟨after.closes, after.found.trans b.found.symm⟩ (fun c reads => by
    by_cases own : c = .running
    · subst own; exact left.running.trans a.closes.rest.running.symm
    · exact ((kept c).2 fun written => (cells c written own).1 reads).1) u () (lift_ok.mpr ran')
  exact ⟨y, lift_ok.mp one⟩

/-- What the program's two Sub-Processes write: a declared name, a value in the domain. -/
theorem writes_of {o : Occurrence} (inside : rooms o.element) (begun : o.begun = true) (role : o.role = .element) (continues : o.continuation = .flow) :
    ∃ header payload type_ writes flows, Model at_ o header payload type_ writes flows ∧ (∀ b ∈ writes, inValueDomain at_.program.options.bounds b.2 = true) ∧ ∀ b ∈ writes, program.variables.contains b.1 = true := by
  rcases inside with is_ | is_
  · exact ⟨_, _, _, _, _, model_of (id := "Y") (start := "SY") (target := "a") (value := true) (incoming := "f1") (outgoing := "f3") rfl (by decide +kernel) (by decide +kernel) is_ begun role continues, by
      rw [named]; exact ⟨by decide +kernel, by decide +kernel⟩⟩
  · exact ⟨_, _, _, _, _, model_of (id := "Z") (start := "SZ") (target := "b") (value := false) (incoming := "f2") (outgoing := "f4") rfl (by decide +kernel) (by decide +kernel) is_ begun role continues, by
      rw [named]; exact ⟨by decide +kernel, by decide +kernel⟩⟩

theorem no_definition : first.slots.instances.toList.all (fun e => e.2.definition.isNone) = true := by decide +kernel

theorem lands_ {name : String} (declared : program.variables.contains name = true) (base : ScopeOccurrenceId) (u : State) (same : u.slots = first.slots) : ∃ target, landing at_ base name u = .ok target := by
  unfold landing
  split
  · exact ⟨_, rfl⟩
  · have none_ : (u.slots.instances[u.instanceRoot base]?.bind (·.definition)) = none := by
      rw [same]
      cases found : first.slots.instances[u.instanceRoot base]? with
      | none => rfl
      | some instance_ =>
        have := List.all_eq_true.mp no_definition _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
        simpa using this
    rw [none_, named]
    simp only [Program.declares, declared, ite_true]
    exact ⟨_, rfl⟩

/-- At a state of the path every completion of a Sub-Process succeeds. -/
theorem Reached.goes {M : TreeMap UnitKey Token compare} {Q : TreeMap UnitKey Signal compare} {X : List ScopeOccurrenceId} {ran : List UnitKey} (at_s : Reached M Q X ran s) (idle : K5bLanes.Live s (.idle x))
    (model : Model at_ o header payload type_ writes flows) (pends : Pends at_ v x entry o s) : ∃ t, tally at_ v x entry s = .ok t := by
  obtain ⟨v', entry', o', pends', room, begun, role, continues, -⟩ := at_s.flat.pends idle.1
  obtain rfl := Option.some.inj (pends.found.symm.trans pends'.found)
  have ids : o'.id = o.id := Option.some.inj (pends'.closes.idles.owner.symm.trans pends.closes.idles.owner)
  obtain rfl : o' = o := Option.some.inj (pends'.closes.idles.record.symm.trans (ids ▸ pends.closes.idles.record))
  obtain ⟨_, _, _, writes', _, model', within, declared⟩ := writes_of room begun role continues
  have calm := pends.closes.idles.uninterrupted
  obtain rfl : writes = writes' := Except.ok.inj ((model.resolves s x calm).symm.trans (model'.resolves s x calm))
  exact closer_goes wired model pends.closes within (fun b inside u same => lands_ (declared b inside) _ u (same.trans at_s.slots)) at_s.durable.1

/-- **No empty theorem.** The program is admitted, a run of it reaches `s`, both idle checks are due there, their completions write two variables at the process's level, both orders succeed and both end in one state. Nothing is assumed. -/
theorem exchange_happens : AdmissionRegistry.admit program = none ∧ ∃ s, Path at_ rooms first s ∧ ∃ entry entry', entry ≠ entry' ∧ Due s (.idle entry) ∧ Due s (.idle entry') ∧
    SquareAt (closure Registry.hooks at_) Eq ⟨[], false, s⟩ (.unit (.idle entry)) (.unit (.idle entry')) ∧
      ∃ t u y, ranUnit Registry.hooks at_ (.idle entry) s = some t ∧ ranUnit Registry.hooks at_ (.idle entry') t = some y ∧ ranUnit Registry.hooks at_ (.idle entry') s = some u ∧ ranUnit Registry.hooks at_ (.idle entry) u = some y := by
  refine ⟨admitted, ?_⟩
  obtain ⟨s, M, Q, ran, at_s, untokened, unsignalled⟩ := after_ends
  have quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none := fun k => by
    cases found : s.queuedSignals[k]? with
    | none => rfl
    | some _ => rw [at_s.signals] at found; exact (unsignalled _ _ found).elim
  have liveY := at_s.idles untokened unsignalled (x := roomY) (List.mem_cons_of_mem _ List.mem_cons_self) root_below
  have liveZ := at_s.idles untokened unsignalled (x := roomZ) List.mem_cons_self root_below
  obtain ⟨flat', _, lined'⟩ := at_s.path.keeps wired asked modelled flat lined
  obtain ⟨entry, inside, isY⟩ := liveY.1
  obtain ⟨entry', inside', isZ⟩ := liveZ.1
  have other : entry ≠ entry' := fun same => rooms_apart (isY.symm.trans (same ▸ isZ))
  have due : Due s (.idle entry) := (K5bTwins.due_rest quiet).mpr (.inr ⟨_, inside, rfl⟩)
  have due' : Due s (.idle entry') := (K5bTwins.due_rest quiet).mpr (.inr ⟨_, inside', rfl⟩)
  refine ⟨s, at_s.path, entry, entry', other, due, due', idles_square (c := ⟨[], false, s⟩) wired asked modelled flat' lined' at_s.durable.2 due due' other, ?_⟩
  obtain ⟨v, w, e, e', o, o', _, _, _, _, _, _, writes, writes', _, _, model, model', pends, pends', bare, bare', pair, apart⟩ := idles_apart wired asked modelled flat' lined' liveY liveZ rooms_apart
  obtain rfl : e = entry := Option.some.inj (pends.found.symm.trans (isY ▸ entry_at flat' inside))
  obtain rfl : e' = entry' := Option.some.inj (pends'.found.symm.trans (isZ ▸ entry_at flat' inside'))
  have unit := pends.unit
  have unit' := pends'.unit
  rw [← isY] at unit pends
  rw [← isZ] at unit' pends'
  obtain ⟨t, one⟩ := at_s.goes (isY ▸ liveY) model pends
  obtain ⟨u, two⟩ := at_s.goes (isZ ▸ liveZ) model' pends'
  obtain ⟨y, after⟩ := closers_go wired asked flat'.whole model model' pends pends' pair bare apart one two
  obtain ⟨u', two', after'⟩ := closers_meet wired asked flat'.whole model model' pends pends' pair bare bare' apart one after
  exact ⟨t, u', y, (idle_run unit).mpr one, (idle_run unit').mpr after, (idle_run unit').mpr two', (idle_run unit).mpr after'⟩

#print axioms exchange_happens

end K5bSplitter
