module

public import Splitting
import all Splitting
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
# What the path's units ask of the concrete program

Each fact is of the program alone: which elements run through, which Sub-Processes are entered, and what a completion writes.
-/

@[expose] public section

namespace K5bSplitter

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bThroughs K5bClosers

theorem every (P : Element → Bool) (all : program.elements.all P = true) {id : ElementId} {e : Element} (found : program.element? id = some e) : P e = true :=
  List.all_eq_true.mp all e (Laws.IL.element?_mem found)

theorem no_join (source join : ElementId) : ¬ SplitClosing program source (some join) := by
  rintro ⟨regions, closes⟩
  have small : program.elements.all (fun e => match e.gateway? with | some (_, p) => decide (p.incoming.length < 2) | none => true) = true := by decide +kernel
  have : ∀ {anchor : Element} {outs : List FlowId} {firsts : List ElementId}, ¬ Closes program anchor outs false firsts join regions := by
    rintro anchor outs firsts ⟨depth, at_⟩
    cases depth with
    | zero => exact at_
    | succ depth =>
      obtain ⟨gate, header, payload, seated, _, gateway, _, incoming, two, _⟩ := at_
      have := List.all_eq_true.mp small gate seated
      rw [gateway] at this
      have := of_decide_eq_true this
      omega
  rcases closes with ⟨_, _, _, closes⟩ | ⟨_, _, _, _, _, closes⟩ <;> exact this closes

theorem no_wait {id : ElementId} {e : Element} (found : program.element? id = some e) : ¬ AwaitsStimulus e := fun waits => by
  have := every (fun e => !Admission.Flow.awaitsStimulus e) (by decide +kernel) found
  rw [Laws.Admission.Flow.awaitsStimulus_iff.mpr waits] at this; cases this

theorem no_handler {id : ElementId} {e : Element} (found : program.element? id = some e) : ¬ Handler e := by
  have := every (fun e => !e.isCompensationActivity && (e.scope?.all fun s => s.2.kind.start?.isNone)) (by decide +kernel) found
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  rintro (activity | ⟨subscription, ⟨header, payload, scope, start⟩, _⟩)
  · rw [activity] at this; cases this.1
  · rw [scope] at this; simp [start] at this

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

theorem no_process (header : Header) : program.processOf header = none := by simp [Program.processOf, program]

theorem encloses_parent {a b : ElementId} (encloses : Encloses program a b) : ∃ e, program.element? a = some e ∧ e.header.parent.isSome = true := by
  induction encloses with
  | within inside =>
    induction inside with
    | parent found parent => exact ⟨_, found, by rw [parent]; rfl⟩
    | trans _ _ ih _ => exact ih
  | call _ _ at_ _ _ => rw [no_process] at at_; cases at_
  | trans _ _ ih _ => exact ih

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
  { kind := .embedded, children := [⟨start⟩, ⟨start ++ "E"⟩], envelope := { incoming := [⟨incoming⟩], outgoing := [⟨outgoing⟩], outputs := [{ target, source := .expression (.literal (.bool value)) }] } }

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
    simp [lastWrites, keyed]
  selects := flows_of (e := writer id start target value incoming outgoing) (by simp only [writer_eq, Element.outgoing, Element.envelope?, payload_]; simpa using free)
  ordered := ordered_
  deaf := deaf
  unreleased := unreleased

theorem modelled : Modelled at_ rooms := fun o inside begun role continues => by
  rcases inside with is_ | is_
  · exact ⟨_, _, _, _, _, model_of (id := "Y") (start := "SY") (target := "a") (value := true) (incoming := "f1") (outgoing := "f3") rfl (by decide +kernel) (by decide +kernel) is_ begun role continues⟩
  · exact ⟨_, _, _, _, _, model_of (id := "Z") (start := "SZ") (target := "b") (value := false) (incoming := "f2") (outgoing := "f4") rfl (by decide +kernel) (by decide +kernel) is_ begun role continues⟩

/-! ## The units that run an element through, and the two that enter a Sub-Process -/

theorem onward_of {id : ElementId} {e : Element} (found : program.element? id = some e) {flow : FlowId} (onward : Onward program e flow) : flow ∈ e.outgoing := by
  rcases onward with inside | ⟨header, payload, name, other, event, links, _⟩
  · exact inside
  · have := every (fun e => e.event?.all fun p => p.2.linkThrow?.isNone) (by decide +kernel) found
    rw [event] at this; simp [links] at this

theorem unenclosed {a b : ElementId} {e : Element} (found : program.element? a = some e) (top : e.header.parent = none) : ¬ Encloses program a b := fun encloses => by
  obtain ⟨e', found', parent⟩ := encloses_parent encloses
  rw [found] at found'; cases found'; rw [top] at parent; cases parent

/-- An element that ends or goes on by one flow. -/
theorem passing_one {id : ElementId} {e : Element} (found : program.element? id = some e)
    (level : (e.outgoing.all fun flow => match (program.target? flow).bind program.element? with | some target => target.header.parent == e.header.parent | none => true) = true) (few : e.outgoing.length ≤ 1) :
    Passing at_ rooms id e e.outgoing where
  declared := by rw [named]; exact found
  unawaited := no_wait found
  unjoined := fun source => by rw [named]; exact no_join _ _
  quiet := no_terminate id
  onward := fun flow inside target targets => by
    rw [named] at targets ⊢
    refine ⟨⟨flow, .inl inside, targets⟩, ?_⟩
    obtain ⟨to, at_, declared⟩ := targets
    have := List.all_eq_true.mp level flow inside
    rw [at_] at this
    simpa [declared] using this
  ends := fun none_ => ⟨fun target ⟨flow, onward, _⟩ => by rw [named] at onward; (nomatch (none_ ▸ onward_of found onward : flow ∈ ([] : List FlowId))), no_handler found⟩
  splits := .inl few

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
  child := by
    have inside := List.mem_of_find?_eq_some enters
    have starts := List.find?_some enters
    refine ⟨child, ?_, by rw [named]; exact ⟨inside, .inl starts⟩⟩
    rw [named, ← is_]
    exact (Laws.AdmissionRegistry.canonical_of_admit admitted).element child (Laws.IL.mem_children inside)

/-! ## The program's elements, one by one -/

def split : Element := .gateway (header "P" "parallelGateway") { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩] }

theorem split_through : Through at_ ⟨"P"⟩ "parallelGateway" (.flows [⟨"f1"⟩, ⟨"f2"⟩]) [⟨"f1"⟩, ⟨"f2"⟩] := through_of (e := split) rfl (by decide +kernel) rfl (.inl rfl)

theorem split_found : program.element? ⟨"P"⟩ = some split := by rfl

theorem split_forks : Laws.Flow.Forks program ⟨"P"⟩ := .inr ⟨split, split_found, .inr ⟨header "P" "parallelGateway", _, rfl, .inl rfl⟩⟩

theorem split_leaving : ∀ flow ∈ ([⟨"f1"⟩, ⟨"f2"⟩] : List FlowId), Laws.Flow.Leaving program ⟨"P"⟩ flow := fun flow inside => .inl ⟨split, split_found, inside⟩

theorem split_leaves (id : FlowId) (leaving : Laws.Flow.Leaving program ⟨"P"⟩ id) : ∃ flow ∈ program.flows, flow.id = id ∧ flow.source = ⟨"P"⟩ := by
  have all : split.outgoing.all (fun id => program.flows.any fun flow => flow.id == id && flow.source == ⟨"P"⟩) = true := by decide +kernel
  rcases leaving with ⟨e, found, inside⟩ | ⟨none_, _⟩
  · rw [split_found] at found; cases found
    obtain ⟨flow, member, is_⟩ := List.any_eq_true.mp (List.all_eq_true.mp all id inside)
    simp only [Bool.and_eq_true, beq_iff_eq] at is_
    exact ⟨flow, member, is_⟩
  · rw [split_found] at none_; cases none_

theorem split_top (origin : Element) (is_ : Laws.Flow.OriginOf program ⟨"P"⟩ origin) (sub : ElementId) (_ : rooms sub) : ¬ Laws.Flow.Encloses program origin.header.id sub := by
  rcases is_ with found | ⟨none_, _⟩
  · rw [split_found] at found; cases found; exact unenclosed (a := ⟨"P"⟩) split_found rfl
  · rw [split_found] at none_; cases none_

theorem split_passing : Passing at_ rooms ⟨"P"⟩ split [⟨"f1"⟩, ⟨"f2"⟩] where
  declared := by rw [named]; rfl
  unawaited := no_wait (id := ⟨"P"⟩) rfl
  unjoined := fun source => by rw [named]; exact no_join _ _
  quiet := no_terminate _
  onward := fun flow inside target targets => by
    rw [named] at targets ⊢
    refine ⟨⟨flow, .inl inside, targets⟩, ?_⟩
    obtain ⟨to, at_, declared⟩ := targets
    have := List.all_eq_true.mp (show ([⟨"f1"⟩, ⟨"f2"⟩] : List FlowId).all (fun flow => match (program.target? flow).bind program.element? with | some target => target.header.parent == none | none => true) = true by decide +kernel) flow inside
    rw [at_] at this
    simpa [declared, split, header, Element.header] using this
  ends := fun none_ => nomatch none_
  splits := by rw [named]; exact .inr ⟨split_forks, by decide, split_leaving, split_leaves, split_top⟩

theorem nest_Y : Nesting at_ rooms ⟨"Y"⟩ (header_ "Y") (payload_ "SY" "a" true "f1" "f3") ⟨"SY"⟩ "subProcess" :=
  nesting_of (child := begins "SY" "g1" (some ⟨"Y"⟩)) (.inl rfl) rfl (by decide +kernel) rfl rfl rfl (by decide +kernel)
theorem nest_Z : Nesting at_ rooms ⟨"Z"⟩ (header_ "Z") (payload_ "SZ" "b" false "f2" "f4") ⟨"SZ"⟩ "subProcess" :=
  nesting_of (child := begins "SZ" "g2" (some ⟨"Z"⟩)) (.inr rfl) rfl (by decide +kernel) rfl rfl rfl (by decide +kernel)

theorem start_Y : Through at_ ⟨"SY"⟩ "startEvent" .outgoing [⟨"g1"⟩] ∧ Passing at_ rooms ⟨"SY"⟩ (begins "SY" "g1" (some ⟨"Y"⟩)) [⟨"g1"⟩] :=
  ⟨through_of (e := begins "SY" "g1" (some ⟨"Y"⟩)) rfl (by decide +kernel) rfl (.inr ⟨rfl, by decide +kernel⟩), passing_one (e := begins "SY" "g1" (some ⟨"Y"⟩)) rfl (by decide +kernel) (by decide)⟩
theorem start_Z : Through at_ ⟨"SZ"⟩ "startEvent" .outgoing [⟨"g2"⟩] ∧ Passing at_ rooms ⟨"SZ"⟩ (begins "SZ" "g2" (some ⟨"Z"⟩)) [⟨"g2"⟩] :=
  ⟨through_of (e := begins "SZ" "g2" (some ⟨"Z"⟩)) rfl (by decide +kernel) rfl (.inr ⟨rfl, by decide +kernel⟩), passing_one (e := begins "SZ" "g2" (some ⟨"Z"⟩)) rfl (by decide +kernel) (by decide)⟩
theorem end_Y : Through at_ ⟨"SYE"⟩ "endEvent" (.flows []) [] ∧ Passing at_ rooms ⟨"SYE"⟩ (ends "SYE" "g1" (some ⟨"Y"⟩)) [] :=
  ⟨through_of (e := ends "SYE" "g1" (some ⟨"Y"⟩)) rfl (by decide +kernel) rfl (.inl rfl), passing_one (e := ends "SYE" "g1" (some ⟨"Y"⟩)) rfl (by decide +kernel) (by decide)⟩
theorem end_Z : Through at_ ⟨"SZE"⟩ "endEvent" (.flows []) [] ∧ Passing at_ rooms ⟨"SZE"⟩ (ends "SZE" "g2" (some ⟨"Z"⟩)) [] :=
  ⟨through_of (e := ends "SZE" "g2" (some ⟨"Z"⟩)) rfl (by decide +kernel) rfl (.inl rfl), passing_one (e := ends "SZE" "g2" (some ⟨"Z"⟩)) rfl (by decide +kernel) (by decide)⟩

end K5bSplitter
