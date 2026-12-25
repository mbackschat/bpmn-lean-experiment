module

public import Stepping
public import Tended
import all Stepping
import all Tended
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
# The path of the concrete program, run

From the one token before the split, seven units: the split, each Sub-Process entered, each inner start and each inner end. Every one succeeds, the
two Sub-Processes' idle checks are due at the end, and `paths_meet` exchanges them. The states below the first are reached by the theorems about each
unit, not by evaluation: a scope occurrence's key is hashed by an opaque function, which Lean's kernel cannot run.
-/

@[expose] public section

namespace K5bSplitter

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal K5bAccuracy K5bGeneral K5bLanes K5bLines K5bThroughs K5bClosers

local instance : Waits := .all

/-- A state of the path: what is queued, which Sub-Processes stand and which units ran. -/
structure Reached (M : TreeMap UnitKey Token compare) (Q : TreeMap UnitKey Signal compare) (X : List ScopeOccurrenceId) (ran : List UnitKey) (s : State) : Prop where
  path : Path at_ rooms first s
  tokens : s.queuedTokens = M
  signals : s.queuedSignals = Q
  scopes : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → x = State.root ∨ x ∈ X ∧ entry.frame = false ∧ entry.parent = some State.root
  stands : ∀ x ∈ X, ∃ entry, s.scopeMap[x]? = some entry
  records : ∀ (id : OccurrenceId) (o : Occurrence), s.occurrenceMap[id]? = some o → o.scope = State.root
  items : ∀ (k : ItemKey) (item : OpenItem), s.openItems[k]? ≠ some item
  durable : s.transients = [] ∧ s.status = .running
  slots : s.slots = first.slots
  past : ∀ w : UnitKey, s.transitions[w]? ≠ none → w ∈ ran

variable {M : TreeMap UnitKey Token compare} {Q : TreeMap UnitKey Signal compare} {X : List ScopeOccurrenceId} {ran : List UnitKey} {s : State} {v : UnitKey}

theorem Reached.flat (at_s : Reached M Q X ran s) : Flat at_ rooms s := (at_s.path.keeps wired asked modelled K5bSplitter.flat lined).1

theorem Reached.unran (at_s : Reached M Q X ran s) (new : v ∉ ran) : s.transitions.contains v = false := by
  cases found : s.transitions[v]? with
  | none => rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, found]; rfl
  | some _ => exact (new (at_s.past v (by rw [found]; simp))).elim

theorem unseeded_token (p : UnitKey) (i : Nat) : p.tokenUnit i ≠ .ofRoot .seed := UnitKey.push_ne_ofRoot _ _ _
theorem unseeded_signal (p : UnitKey) (i : Nat) : p.signalUnit i ≠ .ofRoot .seed := UnitKey.push_ne_ofRoot _ _ _

theorem past_after {t : State} (at_s : Reached M Q X ran s) (same : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?) (w : UnitKey) (there : t.transitions[w]? ≠ none) : w ∈ v :: ran := by
  by_cases is_ : w = v
  · exact is_ ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (at_s.past w (by rw [← same w is_]; exact there))

theorem Reached.after {t : State} (at_s : Reached M Q X ran s) {tokens : List Token} (passed : Passed v tokens s t) (path : Path at_ rooms first t) : Reached (queuing v tokens (M.erase v)) (Q.erase v) X (v :: ran) t where
  path := path
  tokens := by rw [passed.tokens, at_s.tokens]
  signals := by rw [passed.signals, at_s.signals]
  scopes := by rw [passed.scopes]; exact at_s.scopes
  stands := by rw [passed.scopes]; exact at_s.stands
  records := by rw [passed.records]; exact at_s.records
  items := by rw [passed.items]; exact at_s.items
  durable := ⟨passed.durable.1.trans at_s.durable.1, passed.durable.2.trans at_s.durable.2⟩
  slots := passed.slots.trans at_s.slots
  past := past_after at_s passed.ran

/-- **An element a token reaches.** -/
theorem Reached.token {p : UnitKey} {i : Nat} (at_s : Reached M Q X ran s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId}
    (found : M[p.tokenUnit i]? = some (.flow flow scope source)) (target : program.target? flow = some e) (unmarked : element.jobBefore = false) (through : Through at_ e type_ leave flows) (passing : Passing at_ rooms e element flows)
    (sends : ∀ u, Sends at_ leave (begunTask (p.tokenUnit i) flow e scope) u) (new : p.tokenUnit i ∉ ran) :
    ∃ t, Reached (queuing (p.tokenUnit i) (flows.map (Token.flow · scope (Feature.Flow.leaveSource (begunTask (p.tokenUnit i) flow e scope)))) (M.erase (p.tokenUnit i))) (Q.erase (p.tokenUnit i)) X (p.tokenUnit i :: ran) t := by
  have flat := at_s.flat
  have queued : s.queuedTokens[p.tokenUnit i]? = some (.flow flow scope source) := by rw [at_s.tokens]; exact found
  have target_ : at_.program.target? flow = some e := by rw [named]; exact target
  have start : K5bArrived.ArriveStart at_ (p.tokenUnit i) flow scope source s := ⟨⟨flat.rest, queued, at_s.unran new⟩, flat.whole.bound, flat.runless⟩
  have unmarked_ : (at_.program.element? e).any (·.jobBefore) = false := by rw [passing.declared]; exact unmarked
  obtain ⟨t, done⟩ := token_runs wired through target_ unmarked_ (unseeded_token p i) tokenUnit_unoffered start flat.unlooped sends
  have unsignalled : s.queuedSignals[p.tokenUnit i]? = none := by
    cases there : s.queuedSignals[p.tokenUnit i]? with
    | none => rfl
    | some _ => obtain ⟨q, j, same⟩ := flat.signals _ _ there; exact (unlike same).elim
  have passed := token_passes wired through target_ unmarked_ (unseeded_token p i) tokenUnit_unoffered start flat.unlooped unsignalled sends done
  exact ⟨t, at_s.after passed (at_s.path.step (.token queued target_ unmarked through passing sends done))⟩

/-- **An element a queued begin reaches.** -/
theorem Reached.begins {p : UnitKey} {i : Nat} (at_s : Reached M Q X ran s) {scope : ScopeOccurrenceId} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId}
    (found : Q[p.signalUnit i]? = some (.begin (K5bBegun.asks e scope))) (through : Through at_ e type_ leave flows) (passing : Passing at_ rooms e element flows)
    (sends : ∀ u, startsInstance u scope = false → Sends at_ leave (K5bBegun.made (p.signalUnit i) e scope) u) (new : p.signalUnit i ∉ ran) :
    ∃ t, Reached (queuing (p.signalUnit i) (flows.map (Token.flow · scope (Feature.Flow.leaveSource (K5bBegun.made (p.signalUnit i) e scope)))) (M.erase (p.signalUnit i))) (Q.erase (p.signalUnit i)) X (p.signalUnit i :: ran) t := by
  have flat := at_s.flat
  have queued : s.queuedSignals[p.signalUnit i]? = some (.begin (K5bBegun.asks e scope)) := by rw [at_s.signals]; exact found
  obtain ⟨rootless, entry, stands⟩ := flat.stands _ _ queued
  have start : K5bBegun.BeginStart at_ (p.signalUnit i) e scope s := ⟨⟨flat.rest, queued, at_s.unran new⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; rfl), flat.whole.bound, flat.runless⟩
  have inner := fun u alike => inner_start flat stands rootless (u := u) alike
  have untokened : s.queuedTokens[p.signalUnit i]? = none := by
    cases there : s.queuedTokens[p.signalUnit i]? with
    | none => rfl
    | some _ => obtain ⟨q, j, same⟩ := flat.tokens _ _ there; exact (unlike same.symm).elim
  obtain ⟨t, done⟩ := signal_runs wired through (unseeded_signal p i) signalUnit_unoffered start flat.unlooped fun u alike => sends u (inner u alike)
  have passed := signal_passes wired through (unseeded_signal p i) signalUnit_unoffered start flat.unlooped untokened (fun u alike => sends u (inner u alike)) done
  exact ⟨t, at_s.after passed (at_s.path.step (.begins queued through passing sends done))⟩

open K5bInner in
/-- The scope occurrence a Sub-Process is entered as is no frame. -/
theorem nest_frame {ctx : Ctx} {t : State} (wired : Wired ctx) {R : ElementId → Prop} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (target : ctx.program.target? flow = some sub) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    ∃ entry : ScopeOccurrence, t.scopeMap[(scope.child sub (.fresh v 2) : ScopeOccurrenceId)]? = some entry ∧ entry.frame = false ∧ entry.id = scope.child sub (.fresh v 2) ∧ (t.transients = s.transients ∧ t.status = s.status) := by
  obtain ⟨_, same⟩ := nest_stages wired nesting.plain nesting.typed target nesting.unmarked unseeded s start_
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  simp only [andThen, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
  subst whole_
  have run := start_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  unfold nests; rw [recordOwned_nil]
  simp [K5bHosts.firesEnded, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, enterScope_eq, State.signal, openedTask, beginOccurrence_eq, takeToken_eq]

open K5bInner in
theorem nest_runs {ctx : Ctx} (wired : Wired ctx) {R : ElementId → Prop} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (target : ctx.program.target? flow = some sub) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s) : ∃ t, tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t := by
  obtain ⟨_, same⟩ := nest_stages wired nesting.plain nesting.typed target nesting.unmarked unseeded s start_
  simp only [andThen, Except.mapError] at same
  exact ⟨_, lift_ok.mp same⟩

/-- The scope occurrences after one more, below the root, was entered. -/
theorem scopes_grown {t : State} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} (at_s : Reached M Q X ran s) (grown : t.scopeMap = s.scopeMap.insert x entry) (unframed : entry.frame = false) (parent : entry.parent = some State.root) :
    (∀ (y : ScopeOccurrenceId) (e : ScopeOccurrence), t.scopeMap[y]? = some e → y = State.root ∨ y ∈ x :: X ∧ e.frame = false ∧ e.parent = some State.root) ∧ ∀ y ∈ x :: X, ∃ e, t.scopeMap[y]? = some e := by
  constructor
  · intro y e there
    rw [grown, Std.ExtTreeMap.getElem?_insert] at there
    split at there
    · rename_i is_
      cases there
      exact .inr ⟨List.mem_cons.mpr (.inl (Std.LawfulEqCmp.eq_of_compare is_).symm), unframed, parent⟩
    · exact (at_s.scopes y e there).imp_right fun ⟨inside, rest⟩ => ⟨List.mem_cons_of_mem _ inside, rest⟩
  · intro y inside
    rw [grown, Std.ExtTreeMap.getElem?_insert]
    split
    · exact ⟨_, rfl⟩
    · rename_i other
      rcases List.mem_cons.mp inside with rfl | inside
      · exact (other Std.ReflCmp.compare_self).elim
      · exact at_s.stands y inside

theorem entry_parent {scope : ScopeOccurrenceId} {sub : ElementId} {issue : Issue} {entry : ScopeOccurrence} (keyed : entry.id = scope.child sub issue) : entry.parent = some scope := by
  show entry.id.parent? = _
  rw [keyed]; exact ScopeOccurrenceId.parent?_child _ _ _

/-- What entering leaves, with the entry's place. -/
theorem nest_grown {ctx : Ctx} {t : State} (wired : Wired ctx) {R : ElementId → Prop} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (nesting : Nesting ctx R sub header payload start type_) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (target : ctx.program.target? flow = some sub) (unseeded : v ≠ .ofRoot .seed) (start_ : K5bArrived.ArriveStart ctx v flow scope source s) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    t.openItems = s.openItems ∧ t.queuedTokens = s.queuedTokens.erase v ∧ t.queuedSignals = s.queuedSignals.insert (v.signalUnit 0) (K5bInner.inward sub start v scope) ∧ (∃ host : Occurrence, host.scope = scope ∧ t.occurrenceMap = s.occurrenceMap.insert host.id host) ∧
      ∃ entry : ScopeOccurrence, t.scopeMap = s.scopeMap.insert (scope.child sub (.fresh v 2)) entry ∧ entry.frame = false ∧ entry.parent = some scope ∧ (t.transients = s.transients ∧ t.status = s.status) ∧ t.slots = s.slots := by
  obtain ⟨slots, items, tokens, signals, records, _, ⟨entry, _, -, -, -, scopes⟩, _⟩ := K5bInner.nest_leaves wired nesting.plain nesting.typed target nesting.unmarked unseeded start_ ran
  obtain ⟨entry', stands, unframed, id_, durable⟩ := nest_frame wired nesting target unseeded start_ ran
  rw [scopes, Std.ExtTreeMap.getElem?_insert_self] at stands
  cases stands
  exact ⟨items, tokens, signals, ⟨_, rfl, records⟩, _, scopes, unframed, entry_parent id_, durable, slots⟩

/-- **A Sub-Process is entered** from the process's level. -/
theorem Reached.nests {p : UnitKey} {i : Nat} (at_s : Reached M Q X ran s) {flow : FlowId} {source : Option FlowSource} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String}
    (found : M[p.tokenUnit i]? = some (.flow flow State.root source)) (target : program.target? flow = some sub) (nesting : Nesting at_ rooms sub header payload start type_) (new : p.tokenUnit i ∉ ran) :
    ∃ t, Reached (M.erase (p.tokenUnit i)) (Q.insert ((p.tokenUnit i).signalUnit 0) (K5bInner.inward sub start (p.tokenUnit i) State.root)) (State.root.child sub (.fresh (p.tokenUnit i) 2) :: X) (p.tokenUnit i :: ran) t := by
  have flat := at_s.flat
  have queued : s.queuedTokens[p.tokenUnit i]? = some (.flow flow State.root source) := by rw [at_s.tokens]; exact found
  have target_ : at_.program.target? flow = some sub := by rw [named]; exact target
  have start_ : K5bArrived.ArriveStart at_ (p.tokenUnit i) flow State.root source s := ⟨⟨flat.rest, queued, at_s.unran new⟩, flat.whole.bound, flat.runless⟩
  obtain ⟨t, done⟩ := nest_runs wired nesting target_ (unseeded_token p i) start_
  obtain ⟨items, tokens, signals, ⟨host, lies, records⟩, entry, scopes, unframed, parent, durable, slots⟩ := nest_grown wired nesting target_ (unseeded_token p i) start_ done
  have grown := scopes_grown at_s scopes unframed parent
  refine ⟨t, ⟨at_s.path.step (.nests queued target_ nesting done), by rw [tokens, at_s.tokens], by rw [signals, at_s.signals], grown.1, grown.2, fun id o there => ?_, by rw [items]; exact at_s.items, ⟨durable.1.trans at_s.durable.1, durable.2.trans at_s.durable.2⟩, slots.trans at_s.slots,
    past_after at_s (nest_marks wired nesting target_ (unseeded_token p i) start_ done).2⟩⟩
  rw [records, Std.ExtTreeMap.getElem?_insert] at there
  split at there
  · cases there; exact lies
  · exact at_s.records id o there

/-- **An idle check is due** where nothing is queued. -/
theorem Reached.idles (at_s : Reached M Q X ran s) (untokened : ∀ (k : UnitKey) token, M[k]? ≠ some token) (unsignalled : ∀ (k : UnitKey) signal, Q[k]? ≠ some signal) {x : ScopeOccurrenceId} (inside : x ∈ X) (below : x ≠ State.root) : K5bLanes.Live s (.idle x) := by
  have flat := at_s.flat
  have run := flat.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨entry, found⟩ := at_s.stands x inside
  obtain ⟨_, unframed, _⟩ := (at_s.scopes x entry found).resolve_left below
  refine ⟨(K5bTwins.idle_iff flat.rest.formed run.2.2.1).mpr ⟨entry, found, by simp [below, unframed], fun c busy => ?_⟩, fun key request queued => by rw [at_s.signals] at queued; exact (unsignalled _ _ queued).elim⟩
  cases busy with
  | token there _ => rw [at_s.tokens] at there; exact untokened _ _ there
  | item there _ _ => exact at_s.items _ _ there
  | record there _ lies => exact below (lies.symm.trans (at_s.records _ _ there))
  | scope there parent =>
    rcases at_s.scopes _ _ there with rfl | ⟨_, _, up⟩
    · have keyed := flat.rest.formed.distinct.scopesKeyed _ _ there
      rw [show ScopeOccurrence.parent _ = ScopeOccurrenceId.parent? _ from rfl, keyed] at parent; cases parent
    · rw [up] at parent; cases parent; exact below rfl
  | parked there _ => rw [flat.unparked] at there; simp at there
  | held there _ => rw [flat.unheld] at there; simp at there

end K5bSplitter
