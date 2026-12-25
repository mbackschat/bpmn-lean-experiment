module

public import Running
import all Running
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
# Two live idle Sub-Processes, reached

The seven units of the concrete program, run from its first state.
-/

@[expose] public section

namespace K5bSplitter

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bThroughs K5bClosers

local instance : Waits := .all

def keyY : UnitKey := key0.tokenUnit 0
def keyZ : UnitKey := key0.tokenUnit 1
def roomY : ScopeOccurrenceId := State.root.child ⟨"Y"⟩ (.fresh keyY 2)
def roomZ : ScopeOccurrenceId := State.root.child ⟨"Z"⟩ (.fresh keyZ 2)

theorem reached_first : Reached first.queuedTokens first.queuedSignals [] first.transitions.keys first where
  path := .refl
  tokens := rfl
  signals := rfl
  scopes := fun x entry found => .inl (root_only x entry found).1
  stands := fun _ inside => nomatch inside
  records := fun id o found => (no_records id o found).elim
  items := fun k item found => no_items k item found
  past := fun w there => by
    rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?]
    exact Option.isSome_iff_ne_none.mpr there

/-- The first token's place, whatever its source. -/
theorem first_token : ∃ source, first.queuedTokens[key0]? = some (.flow ⟨"f0"⟩ State.root source) := by
  have there : (first.queuedTokens[key0]?).isSome = true := by decide +kernel
  obtain ⟨token, found⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨_, source, same⟩ := token_only key0 token found
  exact ⟨source, same ▸ found⟩

theorem ran_first : first.transitions.keys.all (fun k => k.path.length < 1) = true := by decide +kernel

theorem new_of {k : UnitKey} (long : 0 < k.path.length) : k ∉ first.transitions.keys := fun inside => by
  have := List.all_eq_true.mp ran_first k inside
  simp only [decide_eq_true_eq] at this; omega

theorem token_ne {p q : UnitKey} {i j : Nat} (other : i ≠ j) : p.tokenUnit i ≠ q.tokenUnit j := fun same => other (UnitStep.token.inj (UnitKey.push_inj.mp same).2)

theorem parent_ne {p q : UnitKey} {a b : UnitStep} (other : p ≠ q) : p.push a ≠ q.push b := fun same => other (UnitKey.push_inj.mp same).1

theorem get_insert {β : Type} {m : TreeMap UnitKey β compare} {k k' : UnitKey} {b : β} : (m.insert k b)[k']? = if k = k' then some b else m[k']? := by
  rw [Std.ExtTreeMap.getElem?_insert]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
theorem get_erase {β : Type} {m : TreeMap UnitKey β compare} {k k' : UnitKey} : (m.erase k)[k']? = if k = k' then none else m[k']? := by
  rw [Std.ExtTreeMap.getElem?_erase]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq]

theorem at_insert {β : Type} {m : TreeMap UnitKey β compare} (k : UnitKey) (b : β) : (m.insert k b)[k]? = some b := get_insert.trans (ite_eq_left rfl)
theorem past_insert {β : Type} {m : TreeMap UnitKey β compare} {k k' : UnitKey} {b : β} {o : Option β} (other : k ≠ k') (found : m[k']? = o) : (m.insert k b)[k']? = o := get_insert.trans ((ite_eq_right other).trans found)
theorem past_erase {β : Type} {m : TreeMap UnitKey β compare} {k k' : UnitKey} {o : Option β} (other : k ≠ k') (found : m[k']? = o) : (m.erase k)[k']? = o := get_erase.trans ((ite_eq_right other).trans found)

def startY : UnitKey := keyY.signalUnit 0
def startZ : UnitKey := keyZ.signalUnit 0
def endY : UnitKey := startY.tokenUnit 0
def endZ : UnitKey := startZ.tokenUnit 0

theorem keys_apart : [key0, keyY, keyZ, startY, startZ, endY, endZ].Pairwise (· ≠ ·) := by decide +kernel

/-- **The split.** -/
theorem after_split : ∃ s source, Reached ((((first.queuedTokens.erase key0).insert keyY (.flow ⟨"f1"⟩ State.root source))).insert keyZ (.flow ⟨"f2"⟩ State.root source)) (first.queuedSignals.erase key0) [] (key0 :: first.transitions.keys) s := by
  obtain ⟨source, found⟩ := first_token
  obtain ⟨s, at_s⟩ := reached_first.token (p := .ofRoot .input) (i := 0) (e := ⟨"P"⟩) (element := split) found (by decide +kernel) rfl split_through split_passing
    (fun u => split_sends (header := header "P" "parallelGateway") (payload := { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩] }) (by rw [named]; rfl) rfl (by decide) rfl) (new_of (by decide +kernel))
  exact ⟨s, _, at_s⟩

/-- **Both entered.** -/
theorem after_nests : ∃ s source, Reached ((((first.queuedTokens.erase key0).insert keyY (.flow ⟨"f1"⟩ State.root source)).insert keyZ (.flow ⟨"f2"⟩ State.root source)).erase keyY |>.erase keyZ)
    (((first.queuedSignals.erase key0).insert startY (K5bInner.inward ⟨"Y"⟩ ⟨"SY"⟩ keyY State.root)).insert startZ (K5bInner.inward ⟨"Z"⟩ ⟨"SZ"⟩ keyZ State.root)) [roomZ, roomY] (keyZ :: keyY :: key0 :: first.transitions.keys) s := by
  obtain ⟨s, source, at_s⟩ := after_split
  have apart := keys_apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at apart
  obtain ⟨t, at_t⟩ := at_s.nests (p := key0) (i := 0) (flow := ⟨"f1"⟩) (source := source) (past_insert apart.2.1.1.symm (at_insert _ _)) (by decide +kernel) nest_Y
    (by show keyY ∉ _; simp only [List.mem_cons, not_or]; exact ⟨apart.1.1.symm, new_of (by decide +kernel)⟩)
  obtain ⟨u, at_u⟩ := at_t.nests (p := key0) (i := 1) (flow := ⟨"f2"⟩) (source := source) (past_erase apart.2.1.1 (at_insert _ _)) (by decide +kernel) nest_Z
    (by show keyZ ∉ _; simp only [List.mem_cons, not_or]; exact ⟨apart.2.1.1.symm, apart.1.2.1.symm, new_of (by decide +kernel)⟩)
  exact ⟨u, source, at_u⟩

/-- What is queued once both are entered, before the starts run. -/
abbrev tokens2 (source : Option FlowSource) : TreeMap UnitKey Token compare := (((first.queuedTokens.erase key0).insert keyY (.flow ⟨"f1"⟩ State.root source)).insert keyZ (.flow ⟨"f2"⟩ State.root source)).erase keyY |>.erase keyZ
abbrev signals2 : TreeMap UnitKey Signal compare := ((first.queuedSignals.erase key0).insert startY (.begin (K5bBegun.asks ⟨"SY"⟩ roomY))).insert startZ (.begin (K5bBegun.asks ⟨"SZ"⟩ roomZ))

/-- **Both starts.** -/
theorem after_starts : ∃ s source sourceY sourceZ, Reached ((((tokens2 source).erase startY).insert endY (.flow ⟨"g1"⟩ roomY sourceY)).erase startZ |>.insert endZ (.flow ⟨"g2"⟩ roomZ sourceZ))
    ((signals2.erase startY).erase startZ) [roomZ, roomY] (startZ :: startY :: keyZ :: keyY :: key0 :: first.transitions.keys) s := by
  obtain ⟨s, source, at_s⟩ := after_nests
  have apart := keys_apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at apart
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, ⟨e1, e2⟩, f1, _⟩ := apart
  have old : ∀ {k : UnitKey}, 0 < k.path.length → k ∉ first.transitions.keys := new_of
  obtain ⟨t, at_t⟩ := at_s.begins (p := keyY) (i := 0) (scope := roomY) (e := ⟨"SY"⟩) (past_insert d1.symm (at_insert _ _)) start_Y.1 start_Y.2
    (fun u inner => start_sends (by rw [named]; rfl) rfl inner) (by
      show startY ∉ _
      simp only [List.mem_cons, not_or]; exact ⟨c1.symm, b2.symm, a3.symm, old (by decide +kernel)⟩)
  obtain ⟨u, at_u⟩ := at_t.begins (p := keyZ) (i := 0) (scope := roomZ) (e := ⟨"SZ"⟩) (past_erase d1 (at_insert _ _)) start_Z.1 start_Z.2
    (fun u inner => start_sends (by rw [named]; rfl) rfl inner) (by
      show startZ ∉ _
      simp only [List.mem_cons, not_or]; exact ⟨d1.symm, c2.symm, b3.symm, a4.symm, old (by decide +kernel)⟩)
  exact ⟨u, source, _, _, at_u⟩

theorem apart_ : (∀ k ∈ [endY, endZ], k ∉ startZ :: startY :: keyZ :: keyY :: key0 :: first.transitions.keys) ∧ startZ ≠ endY ∧ endY ≠ endZ := by
  have apart := keys_apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at apart
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, ⟨e1, e2⟩, f1, _⟩ := apart
  have old : ∀ {k : UnitKey}, 0 < k.path.length → k ∉ first.transitions.keys := new_of
  refine ⟨fun k inside => ?_, e1, f1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  simp only [List.mem_cons, not_or]
  rcases inside with rfl | rfl
  · exact ⟨e1.symm, d2.symm, c3.symm, b4.symm, a5.symm, old (by decide +kernel)⟩
  · exact ⟨e2.symm, d3.symm, c4.symm, b5.symm, a6.symm, old (by decide +kernel)⟩

/-- What is queued once both starts ran. -/
abbrev tokens3 (source sourceY sourceZ : Option FlowSource) : TreeMap UnitKey Token compare := (((tokens2 source).erase startY).insert endY (.flow ⟨"g1"⟩ roomY sourceY)).erase startZ |>.insert endZ (.flow ⟨"g2"⟩ roomZ sourceZ)
abbrev signals3 : TreeMap UnitKey Signal compare := (signals2.erase startY).erase startZ

theorem ends_send (id flow : String) (sub : String) (v : UnitKey) (scope : ScopeOccurrenceId) (incoming : FlowId) (declared : program.element? ⟨id⟩ = some (ends id flow (some ⟨sub⟩))) (u : State) (unframed : program.framesElement (ends id flow (some ⟨sub⟩)) = false) :
    Sends at_ (.flows []) (begunTask v incoming ⟨id⟩ scope) u := by
  refine end_sends (by rw [named]; exact declared) rfl rfl rfl (by rw [named]; exact unframed)

theorem after_end_Y : ∃ s source sourceY sourceZ, Reached ((tokens3 source sourceY sourceZ).erase endY) (signals3.erase endY) [roomZ, roomY] (endY :: startZ :: startY :: keyZ :: keyY :: key0 :: first.transitions.keys) s := by
  obtain ⟨s, source, sourceY, sourceZ, at_s⟩ := after_starts
  obtain ⟨t, at_t⟩ := at_s.token (p := startY) (i := 0) (flow := ⟨"g1"⟩) (scope := roomY) (source := sourceY) (e := ⟨"SYE"⟩) (past_insert apart_.2.2.symm (past_erase apart_.2.1 (at_insert _ _))) (by decide +kernel) rfl end_Y.1 end_Y.2
    (fun u => ends_send "SYE" "g1" "Y" _ _ _ rfl u (by decide +kernel)) (apart_.1 endY (by simp))
  exact ⟨t, source, sourceY, sourceZ, at_t⟩

theorem after_end_Z : ∃ s source sourceY sourceZ ran, Reached (((tokens3 source sourceY sourceZ).erase endY).erase endZ) ((signals3.erase endY).erase endZ) [roomZ, roomY] ran s := by
  obtain ⟨s, source, sourceY, sourceZ, at_s⟩ := after_end_Y
  obtain ⟨t, at_t⟩ := at_s.token (p := startZ) (i := 0) (flow := ⟨"g2"⟩) (scope := roomZ) (source := sourceZ) (e := ⟨"SZE"⟩) (past_erase apart_.2.2 (at_insert _ _)) (by decide +kernel) rfl end_Z.1 end_Z.2
    (fun u => ends_send "SZE" "g2" "Z" _ _ _ rfl u (by decide +kernel)) (fun inside => (List.mem_cons.mp inside).elim apart_.2.2.symm (apart_.1 endZ (by simp)))
  exact ⟨t, source, sourceY, sourceZ, _, at_t⟩

theorem none_erased {β : Type} {m : TreeMap UnitKey β compare} {k k' : UnitKey} {b : β} (there : (m.erase k)[k']? = some b) : k ≠ k' ∧ m[k']? = some b := by
  rw [get_erase] at there
  split at there
  · cases there
  · exact ⟨by assumption, there⟩
theorem past_inserted {β : Type} {m : TreeMap UnitKey β compare} {k k' : UnitKey} {b c : β} (there : (m.insert k c)[k']? = some b) (other : k ≠ k') : m[k']? = some b := by
  rw [get_insert, ite_eq_right other] at there; exact there

/-- **Both ends**: nothing is queued. -/
theorem after_ends : ∃ s M Q ran, Reached M Q [roomZ, roomY] ran s ∧ (∀ (k : UnitKey) token, M[k]? ≠ some token) ∧ ∀ (k : UnitKey) signal, Q[k]? ≠ some signal := by
  obtain ⟨s, source, sourceY, sourceZ, ran, at_s⟩ := after_end_Z
  refine ⟨s, _, _, ran, at_s, fun k token there => ?_, fun k signal there => ?_⟩
  · obtain ⟨notZ, there⟩ := none_erased there
    obtain ⟨notY, there⟩ := none_erased there
    obtain ⟨_, there⟩ := none_erased (past_inserted there notZ)
    obtain ⟨_, there⟩ := none_erased (past_inserted there notY)
    obtain ⟨notZ, there⟩ := none_erased there
    obtain ⟨notY, there⟩ := none_erased there
    obtain ⟨not0, there⟩ := none_erased (past_inserted (past_inserted there notZ) notY)
    exact not0 (token_only k token there).1.symm
  · obtain ⟨_, there⟩ := none_erased there
    obtain ⟨_, there⟩ := none_erased there
    obtain ⟨notZ, there⟩ := none_erased there
    obtain ⟨notY, there⟩ := none_erased there
    obtain ⟨_, there⟩ := none_erased (past_inserted (past_inserted there notZ) notY)
    exact no_signals k signal there

theorem rooms_apart : roomY ≠ roomZ := fun same => by
  have := Equal.child_inj same
  have keys := Issue.fresh.inj this
  exact token_ne (by decide) keys.1

/-- **No empty theorem**: the two writing completions of an admitted program do meet, at a state a run of it reaches. Nothing is assumed. -/
theorem meets : ∃ s, Path at_ rooms first s ∧ ∃ v w entry entry', UnitKey.idleUnit? roomY = some v ∧ UnitKey.idleUnit? roomZ = some w ∧ s.scopeMap[roomY]? = some entry ∧ s.scopeMap[roomZ]? = some entry' ∧
    ∀ m y, K5bTallied.tally at_ v roomY entry s = .ok m → K5bTallied.tally at_ w roomZ entry' m = .ok y → ∃ u, K5bTallied.tally at_ w roomZ entry' s = .ok u ∧ K5bTallied.tally at_ v roomY entry u = .ok y := by
  obtain ⟨s, M, Q, ran, at_s, untokened, unsignalled⟩ := after_ends
  have below : ∀ {e : ElementId} {i : Issue}, State.root.child e i ≠ State.root := fun same => by
    have := congrArg ScopeOccurrenceId.segments same
    simp [ScopeOccurrenceId.child_segments] at this
  exact ⟨s, at_s.path, paths_meet wired asked modelled at_s.path flat lined (at_s.idles untokened unsignalled (List.mem_cons_of_mem _ List.mem_cons_self) below) (at_s.idles untokened unsignalled List.mem_cons_self below) rooms_apart⟩

#print axioms meets

end K5bSplitter
