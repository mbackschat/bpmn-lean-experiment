module

public import Kernel.Laws.Hooks
public import Kernel.Laws.State.Invariant
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.State.Occurrence
import all Kernel.IL.Reads
import all Kernel.State.Summarized
import all Kernel.State.Map
import all Kernel.State.Token
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.IL.Reads

/-! Pilot (K5b): the vocabulary of the footprint proofs, one cell of a state and what a step reads and writes of them. -/

@[expose] public section

section
/-! # Spike: a step that reads and writes keyed cells, and the one frame law

`Cell` names `State`'s content below the part (`Laws.State.Part`), with the indexes a hook reads by key. The indexes
that count or gather over many keys are no cells: they are functions of the content, so the frame law leaves them to one
uniqueness law each. `Local step footprint` is what one hook states, in its own vocabulary; it composes (`Local.bind`);
and `Local.square` is the frame law: two local steps whose footprints are apart run in either order to states that agree
on every cell. -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State

/-- A keyed cell of `State`. -/
inductive Cell where
  | record (id : OccurrenceId) | scope (id : ScopeOccurrenceId) | binding (scope : ScopeOccurrenceId) (name : String)
  /-- Whether a scope occurrence has a map of bindings at all, which a first write in it would change (`VarsBound`). -/
  | bound (scope : ScopeOccurrenceId)
  | item (key : ItemKey)
  /-- The open items of which `p` holds, what a hook that scans the items reads: whoever writes an item writes it for
  every `p` the item, before or after, satisfies. -/
  | itemsWhere (p : OpenItem → Bool)
  | itemOrdinal (id : OccurrenceId) | scopeOrdinal (slot : ScopeSlot) | occurrenceOrdinal (slot : ScopeSlot)
  | issued (issue : Issue) | activation (slot : ActivationSlot) | token (unit : UnitKey) | signal (unit : UnitKey)
  | outbox (unit : UnitKey) | transition (unit : UnitKey) | idled (unit : UnitKey) | parkedBy (unit : UnitKey)
  | owners (owner : OccurrenceId) | attached (host : OccurrenceId) | ref (key : OccurrenceKey) | parked (id : OccurrenceId)
  | held (id : OccurrenceId)
  /-- Whether an interrupting Event Sub-Process ended the work in a scope occurrence (`State.interrupted`). -/
  | interrupted (scope : ScopeOccurrenceId)
  /-- Whether an occurrence's end listeners raised (`State.endRaised`). -/
  | endRaised (id : OccurrenceId)
  /-- The held entries of which `p` holds, what a write's search for the occurrences it releases reads. -/
  | heldWhere (p : OccurrenceId → HeldEntry → Bool)
  /-- Which item of the Multi-Instance `body` runs in `scope` (`MultiInstanceRun.activeIndex`), all that naming the scope occurrence
  reads of the loop: another instance's end changes the loop's record, never this (probed 2026-12-23: a sibling's writer queued beside
  the end, 84 orders, one result). -/
  | seat (body : OccurrenceId) (scope : ScopeOccurrenceId)
  | body (id : OccurrenceId) | touchedBody (id : OccurrenceId) | calls (scope : ScopeOccurrenceId)
  | left (name : InstanceName)
  /-- The compensation registry's entries: its runs, its retained records and the marks of what the closure touched. -/
  | run (key : RunKey) | retained (issue : Issue)
  /-- Whether the run `key` is in the compensation runs' holder index at `context` (`Compensations.holders`), which a
  write's scope name reads; keyed by run, so removals of runs that lie apart write apart. -/
  | holder (context : ScopeOccurrenceId) (key : RunKey) | touchedRun (key : RunKey) | touchedRecord (issue : Issue)
  /-- The running micro-step's own parts: its issuer, its batches, its writes and its draft. -/
  | running
  | instanceId | status | clock | failure | handledError | completionBase | nextOrder | journal | intents | offerSeed
  /-- The closure's transient variables (`State.transients`), which no unit extends (`Writer.transients` is empty at every site). -/
  | transients

/-- The running micro-step's own parts. -/
def runningOf (s : State) := (s.issuing, s.issueNext, s.batchTokens, s.batchSignals, s.batchIntents, s.writes, s.draft)

/-- The item of the Multi-Instance `body` that runs in `scope`. -/
def seatIn (s : State) (body : OccurrenceId) (scope : ScopeOccurrenceId) : Option Nat :=
  (s.slots.multiInstanceMap[body]?).bind fun run => (run.asRun body).activeIndex scope

/-- `t` holds in the cell what `s` holds. -/
def Cell.Agree : Cell → State → State → Prop
  | .record id, s, t => t.occurrenceMap[id]? = s.occurrenceMap[id]?
  | .scope id, s, t => t.scopeMap[id]? = s.scopeMap[id]?
  | .binding at_ name, s, t => (t.variables[at_]?).bind (·[name]?) = (s.variables[at_]?).bind (·[name]?)
  | .bound at_, s, t => (t.variables[at_]?).isSome = (s.variables[at_]?).isSome
  | .item key, s, t => t.openItems[key]? = s.openItems[key]?
  | .itemsWhere p, s, t => (t.openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item
  | .itemOrdinal id, s, t => t.itemOrdinals[id]? = s.itemOrdinals[id]?
  | .scopeOrdinal slot, s, t => t.scopeOrdinals[slot]? = s.scopeOrdinals[slot]?
  | .occurrenceOrdinal slot, s, t => t.occurrenceOrdinals[slot]? = s.occurrenceOrdinals[slot]?
  | .issued issue, s, t => t.issued[issue]? = s.issued[issue]?
  | .activation slot, s, t => t.activations[slot]? = s.activations[slot]?
  | .token unit, s, t => t.queuedTokens[unit]? = s.queuedTokens[unit]?
  | .signal unit, s, t => t.queuedSignals[unit]? = s.queuedSignals[unit]?
  | .outbox unit, s, t => t.outboxes[unit]? = s.outboxes[unit]?
  | .transition unit, s, t => t.transitions[unit]? = s.transitions[unit]?
  | .idled unit, s, t => t.idled[unit]? = s.idled[unit]?
  | .parkedBy unit, s, t => t.slots.parkedBy[unit]? = s.slots.parkedBy[unit]?
  | .owners owner, s, t => t.owners[owner]? = s.owners[owner]?
  | .attached host, s, t => t.attached[host]? = s.attached[host]?
  | .ref key, s, t => t.refs[key]? = s.refs[key]?
  | .parked id, s, t => t.slots.parkedMap[id]? = s.slots.parkedMap[id]?
  | .held id, s, t => t.slots.heldMap[id]? = s.slots.heldMap[id]?
  | .interrupted at_, s, t => t.interrupted[at_]? = s.interrupted[at_]?
  | .endRaised id, s, t => t.endRaised[id]? = s.endRaised[id]?
  | .heldWhere p, s, t => t.slots.heldMap.filter p = s.slots.heldMap.filter p
  | .seat owner at_, s, t => seatIn t owner at_ = seatIn s owner at_
  | .body id, s, t => t.slots.multiInstanceMap[id]? = s.slots.multiInstanceMap[id]?
  | .touchedBody id, s, t => t.slots.touchedBodies[id]? = s.slots.touchedBodies[id]?
  | .calls at_, s, t => t.slots.instances[at_]? = s.slots.instances[at_]?
  | .left name, s, t => t.leftInstances[name]? = s.leftInstances[name]?
  | .run key, s, t => t.slots.compensation.runMap[key]? = s.slots.compensation.runMap[key]?
  | .holder context key, s, t =>
    (t.slots.compensation.holders.getD context ∅).contains key = (s.slots.compensation.holders.getD context ∅).contains key
  | .retained issue, s, t => t.slots.compensation.retained[issue]? = s.slots.compensation.retained[issue]?
  | .touchedRun key, s, t => t.slots.compensation.touchedRuns[key]? = s.slots.compensation.touchedRuns[key]?
  | .touchedRecord issue, s, t => t.slots.compensation.touchedRetained[issue]? = s.slots.compensation.touchedRetained[issue]?
  | .running, s, t => runningOf t = runningOf s
  | .instanceId, s, t => t.instanceId = s.instanceId
  | .status, s, t => t.status = s.status
  | .clock, s, t => t.logicalTimeMs = s.logicalTimeMs
  | .failure, s, t => t.failure = s.failure
  | .handledError, s, t => t.handledError = s.handledError
  | .completionBase, s, t => t.completionBase = s.completionBase
  | .nextOrder, s, t => t.nextOrder = s.nextOrder
  | .journal, s, t => t.journal = s.journal
  | .intents, s, t => t.intents = s.intents
  | .offerSeed, s, t => t.offerSeed = s.offerSeed
  | .transients, s, t => t.transients = s.transients

theorem Cell.Agree.refl (c : Cell) (s : State) : c.Agree s s := by cases c <;> rfl

theorem Cell.Agree.symm {c : Cell} {s t : State} (agree : c.Agree s t) : c.Agree t s := by
  cases c <;> exact Eq.symm agree

theorem Cell.Agree.trans {c : Cell} {s t u : State} (one : c.Agree s t) (two : c.Agree t u) : c.Agree s u := by
  cases c <;> exact Eq.trans two one

/-! ## Local steps -/

/-- The cells a step reads and the cells it writes. -/
structure Footprint where
  reads : Cell → Prop
  writes : Cell → Prop

/-! ## Composition -/

/-- `f`, then `g` on what it left. -/
def andThen {α β : Type} (f : State → Except Failure (State × α)) (g : α → State → Except Failure (State × β)) (s : State) :
    Except Failure (State × β) :=
  match f s with
  | .error e => .error e
  | .ok (t, a) => g a t

/-! ## What a scope occurrence sees -/

/-- `x` is `base` or a scope occurrence above it. -/
def Above (base x : ScopeOccurrenceId) : Prop := x.segments <:+ base.segments

/-- The bindings a scope occurrence holds, an absent map read as an empty one: what every reader of variables reads. -/
theorem frame_ext {s t : State} {scope : ScopeOccurrenceId} (agree : ∀ name, (Cell.binding scope name).Agree s t) :
    t.variables.getD scope ∅ = s.variables.getD scope ∅ := by
  refine Std.ExtTreeMap.ext_getElem? fun name => ?_
  have at_ := agree name
  simp only [Cell.Agree] at at_
  simp only [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases one : t.variables[scope]? <;> cases two : s.variables[scope]? <;> rw [one, two] at at_ <;> simpa using at_

/-- The chain of scope occurrences of `base`, without their variables: what names its process instance. -/
inductive Chain (base : ScopeOccurrenceId) : Cell → Prop where
  | scope {x} : Above base x → Chain base (.scope x)

/-- The process instance's root scope occurrence of `base` reads only `base`'s chain, and lies on it. -/
theorem instanceRoot_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Chain base c → c.Agree s s') :
    s'.instanceRoot base = s.instanceRoot base ∧ Above base (s.instanceRoot base) ∧
      ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := by
  have found : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have top : Above base State.root := by simp [Above, State.root, ScopeOccurrenceId.ofSegments_segments]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.instanceRoot.go s' segments x same = State.instanceRoot.go s segments x same ∧
        Above base (State.instanceRoot.go s segments x same) := by
    intro segments
    induction segments with
    | nil => intro x same above; exact ⟨by simp only [State.instanceRoot.go], by simp only [State.instanceRoot.go]; exact top⟩
    | cons segment rest ih =>
      intro x same above
      have up : Above base (x.up same) := List.IsSuffix.trans ⟨[segment], by simp [same]⟩ above
      have next := ih (x.up same) rfl up
      simp only [State.instanceRoot.go, State.calledRoot, State.stands, found x above]
      rw [next.1]
      refine ⟨rfl, ?_⟩
      by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
      · simp only [called, ite_true]; exact above
      · by_cases stands : (s.scopeOf? x).isSome = true
        · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true]; exact next.2
        · simp only [called, stands, ite_false, Bool.false_eq_true]; exact top
  have at_ := walk _ base rfl (List.suffix_refl _)
  exact ⟨by simp only [State.instanceRoot, at_.1], by simp only [State.instanceRoot]; exact at_.2, found⟩

theorem instanceOf_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Chain base c → c.Agree s s')
    (named : Cell.instanceId.Agree s s') : s'.instanceOf base = s.instanceOf base := by
  obtain ⟨root, above, found⟩ := instanceRoot_seen agree
  simp only [Cell.Agree] at named
  simp only [State.instanceOf, root, found _ above, named]

end Kernel.Laws.Cells

end

section
/-! # Spike: every standing scope occurrence has a map of bindings

`Owned.variableScopes` states the converse: every map belongs to a standing scope occurrence. This direction is what makes
a first write of a name keep the cell `Cell.bound`: were a scope occurrence without a map, two writers of different names
in it would both write whether it has one. -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State

/-! ## What the split buys -/

/-- A binding as its readers take it: an absent map reads as an empty one. -/
theorem binding_getD (s : State) (scope : ScopeOccurrenceId) (name : String) :
    (s.variables.getD scope ∅)[name]? = (s.variables[scope]?).bind (·[name]?) := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases s.variables[scope]? <;> simp

end Kernel.Laws.Cells

end

section
/-! Spike: lemmas the footprint draft added to the law modules, kept here until each returns to its owner. -/

open Kernel
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)
variable {ctx : Ctx}

/-! From `Kernel/Laws/IL/Reads.lean`. -/
namespace Kernel.Laws.IL

end Kernel.Laws.IL

/-! From `Kernel/Laws/Hooks.lean`. -/
namespace Kernel.Laws.Hooks

theorem sameAt_append {names : NameSet} {a b c d : List (String × Value)} (front : SameAt names a b) (back : SameAt names c d) :
    SameAt names (a ++ c) (b ++ d) :=
  ⟨fun every => by rw [front.every every, back.every every],
    fun name held => by rw [List.find?_append, List.find?_append, front.named name held, back.named name held]⟩

end Kernel.Laws.Hooks

/-! From `Kernel/Laws/State.lean`. -/
namespace Kernel.Laws.State

end Kernel.Laws.State

/-! From `Kernel/Laws/State/Slots.lean`. -/
namespace Kernel.Laws.State

end Kernel.Laws.State

/-! From `Kernel/Laws/Work.lean`. -/
namespace Kernel.Laws.Work

end Kernel.Laws.Work

/-! From `Kernel/Laws/Step/Stale.lean`. -/
namespace Kernel.Laws.Step


end Kernel.Laws.Step

/-! From `Kernel/Laws/Listeners.lean`. -/
namespace Kernel.Laws.Listeners

end Kernel.Laws.Listeners

end

section
/-! # Spike: from the names a text declares to the cells an evaluation reads

`ReadsAt base names` are the cells an evaluation from `base` reads of which the account says `names`: the chain of scope
occurrences, and in each the bindings of the names the set holds, every binding for a set of every name.
`visible_sameAt` turns agreement on them into `Laws.IL.SameAt`, which the features' evaluation laws take. -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State
open Kernel.Laws.IL (SameAt)

/-- The cells an evaluation from `base` reads that reads the names `names`. -/
inductive ReadsAt (base : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | scope {x} : Above base x → ReadsAt base names (.scope x)
  | binding {x name} : Above base x → Laws.IL.Holds names name → ReadsAt base names (.binding x name)

/-- A name's first entry in a map listed in key order, some names hidden, is the map's own entry. -/
theorem find_filter_toList (m : Variables) (shown : String → Bool) (name : String) :
    (m.toList.filter fun entry => shown entry.1).find? (·.1 == name) = if shown name then (m[name]?).map (name, ·) else none := by
  rw [List.find?_filter]
  simp only [Bool.decide_and, Bool.decide_eq_true]
  by_cases visible : shown name = true
  · simp only [visible, ite_true]
    cases held : m[name]? with
    | none =>
      refine List.find?_eq_none.mpr fun entry inside => ?_
      have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (show (entry.1, entry.2) ∈ m.toList from inside)
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      rintro - same
      rw [same, held] at found; cases found
    | some value =>
      have inside : (name, value) ∈ m.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr held
      have some_ : (m.toList.find? fun entry => shown entry.1 && entry.1 == name).isSome = true :=
        List.find?_isSome.mpr ⟨_, inside, by simp [visible]⟩
      obtain ⟨entry, hit⟩ := Option.isSome_iff_exists.mp some_
      have named := List.find?_some hit
      have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (show (entry.1, entry.2) ∈ m.toList from List.mem_of_find?_eq_some hit)
      simp only [Bool.and_eq_true, beq_iff_eq] at named
      rw [named.2, held] at found
      rw [hit, Option.map_some]
      exact congrArg some (Prod.ext named.2 (Option.some.inj found).symm)
  · simp only [visible, Bool.false_eq_true, ite_false]
    refine List.find?_eq_none.mpr fun entry _ => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro shows same
    exact visible (same ▸ shows)

/-- The same names in two frames: what each frame of a chain gives an evaluation of `names`. -/
theorem frame_sameAt {program : Program} {names : NameSet} {x : ScopeOccurrenceId} {s s' : State}
    (found : s'.scopeOf? x = s.scopeOf? x) (agree : ∀ name, Laws.IL.Holds names name → (Cell.binding x name).Agree s s') :
    SameAt names (s.frame program x) (s'.frame program x) := by
  have shows : s'.shows program x = s.shows program x := by
    funext name; simp only [State.shows, found]
  refine ⟨fun every => ?_, fun name held => ?_⟩
  · simp only [State.frame, State.ownVariables, shows, frame_ext fun name => agree name (.inl every)]
  · have at_ := agree name held
    simp only [Cell.Agree] at at_
    simp only [State.frame, State.ownVariables, shows]
    rw [find_filter_toList _ (s.shows program x), find_filter_toList _ (s.shows program x), binding_getD, binding_getD, at_]

/-- **Agreement on the declared names of the chain is reading alike at them.** For a set of every name the hypothesis asks
every binding of every scope occurrence of the chain, and the conclusion is equal lists. -/
theorem visible_sameAt {program : Program} {base : ScopeOccurrenceId} {names : NameSet} {s s' : State}
    (agree : ∀ c, ReadsAt base names c → c.Agree s s') : SameAt names (s.visible program base) (s'.visible program base) := by
  have found : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have frame : ∀ x, Above base x → SameAt names (s.frame program x) (s'.frame program x) := fun x above =>
    frame_sameAt (found x above) fun name held => agree _ (.binding above held)
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      SameAt names (State.visible.go s program segments x same) (State.visible.go s' program segments x same) := by
    intro segments
    induction segments with
    | nil =>
      intro x same above
      have : x = State.root := ScopeOccurrenceId.ext (by simp [same, State.root, ScopeOccurrenceId.ofSegments_segments])
      subst this
      simp only [State.visible.go]
      exact frame _ above
    | cons segment rest ih =>
      intro x same above
      have up : Above base (x.up same) := List.IsSuffix.trans ⟨[segment], by simp [same]⟩ above
      have next := ih (x.up same) rfl up
      simp only [State.visible.go, State.calledRoot, State.stands, found x above]
      refine Laws.Hooks.sameAt_append (frame x above) ?_
      by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
      · simp only [called, ite_true]; exact .refl _ _
      · by_cases stands : (s.scopeOf? x).isSome = true
        · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true]; exact next
        · simp only [called, stands, ite_false, Bool.false_eq_true]; exact .refl _ _
  exact walk _ _ rfl (List.suffix_refl _)

/-- The cells of a whole evaluation: what it reads at the declared names, and the clock. -/
inductive EvalAt (scope : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | seen {c} : ReadsAt scope names c → EvalAt scope names c
  | clock : EvalAt scope names .clock

/-- The evaluation context of the second state is the first's with variables that read alike, the form
`Laws.Hooks.Declared` takes. -/
theorem evalContext_sameAt {program : Program} {scope : ScopeOccurrenceId} {names : NameSet} {s s' : State}
    (agree : ∀ c, EvalAt scope names c → c.Agree s s') :
    ∃ variables, s'.evalContext program scope = { s.evalContext program scope with variables } ∧
      SameAt names (s.evalContext program scope).variables variables := by
  have clock := agree _ .clock
  simp only [Cell.Agree] at clock
  refine ⟨s'.visible program scope, ?_, ?_⟩
  · simp only [State.evalContext, clock]
  · simpa only [State.evalContext] using visible_sameAt (program := program) fun c reads => agree c (.seen reads)

end Kernel.Laws.Cells

end

section
/-! # Spike: the registered write and entry are local at the names the IL accounts for

The footprints here are stated from name sets: `writeOutputs` at the targets it writes, `enterActivity` at
`Kernel.beginReads` of its element. Neither law names another feature. -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

/-! ## Where a write lands -/

section Landing

variable {base : ScopeOccurrenceId} {names : NameSet} {s s' : State}

end Landing

/-! ## A write's journal names its scope occurrence -/

theorem keyOf_seen {o : Occurrence} {s s' : State} (agree : ∀ c, Chain o.scope c → c.Agree s s') (named : Cell.instanceId.Agree s s') :
    s'.keyOf o = s.keyOf o := by
  simp only [State.keyOf, instanceOf_seen agree named]

theorem occurrence?_seen {id : OccurrenceId} {s s' : State} (agree : (Cell.record id).Agree s s') : s'.occurrence? id = s.occurrence? id := by
  simp only [Cell.Agree] at agree; simp only [State.occurrence?, agree]

/-! ## The registered write -/

/-! ## The registered entry -/

end Kernel.Laws.Cells

end

section
/-! # Spike: the end of a unit that wrote is local, the releases it queues included

`conclude` after a write reads the held occurrences the write may release by predicate (`Cell.heldWhere`), and queues their
releases under the unit's own keys. That an open Conditional is offered the write is left out by a premise (`Unoffered`). -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State Kernel.Laws.Step

/-! ## Local from one state -/

/-- A cell that is a view of keyed ones: what a scan finds. Two steps may both write one, each its own entry, since the
keyed cells settle it (`Cell.Agree.keyed`); only a step that reads one is at odds with a step that writes it. -/
def Cell.Scan : Cell → Prop
  | .itemsWhere _ => True
  | .heldWhere _ => True
  | _ => False

/-- `Local` from the one state `s` where the step ran: all the frame law takes. A scan it writes agrees after it where it
agreed before. -/
def LocalAt {α : Type} (Holds : State → Prop) (step : State → Except Failure (State × α)) (F : Footprint) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → ∀ t a, step s = .ok (t, a) → ∃ t', step s' = .ok (t', a) ∧
    ∀ c, (F.writes c → (c.Scan → c.Agree s s') → c.Agree t t') ∧ (¬ F.writes c → c.Agree s t ∧ c.Agree s' t')

/-! ## The releases a write queues -/

theorem filterMap_same {α β : Type} {f g : α → Option β} : ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same x (.head _), filterMap_same rest fun y inside => same y (.tail _ inside)]

/-! ## The end of a writing unit -/

end Kernel.Laws.Cells

end

section
/-! # Spike: a run's locality stage by stage, and the cells a unit owns

`LocalAt.bind` composes the stages of one run from the one state it starts in, so a unit's footprint is the union of its
stages' at the states they ran in. `Owns unit` are the cells keyed under `unit` itself, which no other unit touches; what
is left of a footprint is what units may share. Neither names a feature. -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State Kernel.Laws.Step

/-! ## Composition from one state -/

/-- What one stage and then the next read and write. A scan the first wrote still counts as read when the next reads it. -/
def Footprint.seq (F G : Footprint) : Footprint where
  reads c := F.reads c ∨ (¬ F.writes c ∨ c.Scan) ∧ G.reads c
  writes c := F.writes c ∨ G.writes c

theorem LocalAt.bind {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F G : Footprint} {s : State} (localF : LocalAt Holds f F s)
    (holds : Holds s) (localG : ∀ t a, f s = .ok (t, a) → LocalAt Then (g a) G t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) :
    LocalAt Holds (andThen f g) (F.seq G) s := by
  intro s' atS' agree u b ran
  unfold andThen at ran ⊢
  cases ranF : f s with
  | error e => rw [ranF] at ran; cases ran
  | ok made =>
    obtain ⟨t, a⟩ := made
    rw [ranF] at ran
    have agreeF : ∀ c, F.reads c → c.Agree s s' := fun c reads => agree c (.inl reads)
    obtain ⟨t', ranF', cells⟩ := localF s' atS' agreeF t a ranF
    have carried : ∀ c, (¬ F.writes c ∨ c.Scan → c.Agree s s') → c.Agree t t' := fun c before => by
      by_cases written : F.writes c
      · exact (cells c).1 written fun scan => before (.inr scan)
      · have kept := (cells c).2 written
        exact kept.1.symm.trans ((before (.inl written)).trans kept.2)
    obtain ⟨u', ran', cells'⟩ := localG t a ranF t' (keeps s' t' a atS' agreeF ranF')
      (fun c reads => carried c fun open_ => agree c (.inr ⟨open_, reads⟩)) u b ran
    refine ⟨u', by rw [ranF']; exact ran', fun c => ⟨fun written before => ?_, fun unwritten => ?_⟩⟩
    · by_cases byG : G.writes c
      · exact (cells' c).1 byG fun scan => carried c fun _ => before scan
      · have kept := (cells' c).2 byG
        exact kept.1.symm.trans (((cells c).1 (written.resolve_right byG) before).trans kept.2)
    · have one := (cells c).2 fun h => unwritten (.inl h)
      have two := (cells' c).2 fun h => unwritten (.inr h)
      exact ⟨one.1.trans two.1, one.2.trans two.2⟩

theorem LocalAt.widen {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F G : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (reads : ∀ c, F.reads c → G.reads c) (writes : ∀ c, F.writes c → G.writes c)
    (covered : ∀ c, G.writes c → ¬ c.Scan → F.writes c ∨ G.reads c) : LocalAt Holds f G s := by
  intro s' atS' agree t a ran
  obtain ⟨t', ran', cells⟩ := localF s' atS' (fun c inside => agree c (reads c inside)) t a ran
  refine ⟨t', ran', fun c => ⟨fun written before => ?_, fun unwritten => (cells c).2 fun h => unwritten (writes c h)⟩⟩
  by_cases byF : F.writes c
  · exact (cells c).1 byF before
  · have kept := (cells c).2 byF
    refine kept.1.symm.trans (Cell.Agree.trans ?_ kept.2)
    by_cases scan : c.Scan
    · exact before scan
    · exact agree c ((covered c written scan).resolve_left byF)

/-- Stages local at one footprint compose at it. -/
theorem LocalAt.next {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Footprint} {s : State} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (localF : LocalAt Holds f F s) (holds : Holds s) (localG : ∀ t a, f s = .ok (t, a) → LocalAt Then (g a) F t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) : LocalAt Holds (andThen f g) F s :=
  (localF.bind holds localG keeps).widen (fun _ reads => reads.elim id And.right) (fun _ writes => writes.elim id id)
    fun c written keyed => .inr (covers c written keyed)

theorem LocalAt.weaken {α : Type} {Holds Fewer : State → Prop} {f : State → Except Failure (State × α)} {F : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (implies : ∀ s, Fewer s → Holds s) : LocalAt Fewer f F s :=
  fun s' atS' => localF s' (implies s' atS')

/-! ## What a unit owns -/

/-! ## What a unit that has not run cannot be read by -/

end Kernel.Laws.Cells

end

section
/-! # Spike: what the subtree walk reads

`State.inSubtree` takes its fuel from how many scope occurrences stand, so it reads that count; the count decides
nothing (`climbsTo_enough`), and the walk reads only the scope occurrences `Above` the one it starts from. -/

namespace Kernel.Laws.Cells

open Kernel Kernel.Laws.State

theorem climbs_parent {s : State} {x parent : ScopeOccurrenceId} (found : (s.scopeOf? x).bind (·.parent) = some parent) :
    x ∈ s.scopeMap ∧ ∃ segment, x.segments = segment :: parent.segments := by
  obtain ⟨entry, at_, link⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨held, named⟩ := Option.filter_eq_some_iff.mp (show (s.scopeMap[x]?).filter (·.id == x) = some entry from at_)
  have up : x.parent? = some parent := by rw [← beq_iff_eq.mp named]; exact link
  exact ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [held]; rfl), ScopeOccurrenceId.parent?_eq_some.mp up⟩

/-- A walk whose fuel and steps behind it outnumber the standing scope occurrences never runs out: each step leaves a
standing one behind it for a shorter key. -/
theorem climbsTo_step {s : State} {owner : ScopeOccurrenceId} : ∀ (fuel : Nat) (x : ScopeOccurrenceId) (behind : List ScopeOccurrenceId),
    behind.Nodup → (∀ y ∈ behind, y ∈ s.scopeMap ∧ x.segments.length < y.segments.length) → s.scopeMap.size + 1 ≤ fuel + behind.length →
    State.climbsTo s owner (fuel + 1) x = State.climbsTo s owner fuel x
  | 0, x, behind, distinct, standing, enough => by
    have := distinct.length_le_of_subset (l₂ := s.scopeMap.keys) fun y inside => Std.ExtTreeMap.mem_keys.mpr (standing y inside).1
    rw [Std.ExtTreeMap.length_keys] at this
    omega
  | fuel + 1, x, behind, distinct, standing, enough => by
    rw [climbsTo_succ, climbsTo_succ s owner x fuel]
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => rfl
    | some parent =>
      obtain ⟨stands, segment, longer⟩ := climbs_parent found
      have next := climbsTo_step (s := s) (owner := owner) fuel parent (x :: behind)
        (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩)
        (fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact ⟨stands, by rw [longer]; simp⟩
          · have := standing y later
            rw [longer] at this
            exact ⟨this.1, by have := this.2; simp only [List.length_cons] at this; omega⟩)
        (by simp only [List.length_cons]; omega)
      simp only [next]

theorem climbsTo_enough (s : State) (owner x : ScopeOccurrenceId) (more : Nat) :
    State.climbsTo s owner (s.scopeMap.size + 1 + more) x = State.inSubtree s owner x := by
  induction more with
  | zero => rw [inSubtree_def]
  | succ more ih =>
    rw [← ih, ← Nat.add_assoc]
    exact climbsTo_step _ x [] .nil (fun _ h => (nomatch h)) (by simp only [List.length_nil]; omega)

/-- **The subtree walk reads the scope occurrences above the one it starts from**, and no count of the others. -/
theorem inSubtree_seen {s s' : State} {x : ScopeOccurrenceId} (agree : ∀ y, Above x y → (Cell.scope y).Agree s s')
    (owner : ScopeOccurrenceId) : s'.inSubtree owner x = s.inSubtree owner x := by
  have walk : ∀ fuel y, Above x y → State.climbsTo s' owner fuel y = State.climbsTo s owner fuel y := by
    intro fuel
    induction fuel with
    | zero => intro y _; rfl
    | succ fuel ih =>
      intro y above
      have same : s'.scopeOf? y = s.scopeOf? y := by
        have := agree y above
        simp only [Cell.Agree] at this
        simp only [State.scopeOf?, this]
      rw [climbsTo_succ, climbsTo_succ]
      simp only [State.calledRoot, same]
      cases found : (s.scopeOf? y).bind (·.parent) with
      | none => rfl
      | some parent =>
        obtain ⟨_, segment, longer⟩ := climbs_parent found
        simp only [ih parent (List.IsSuffix.trans ⟨[segment], by simp [longer]⟩ above)]
        rfl
  rw [← climbsTo_enough s owner x s'.scopeMap.size, ← climbsTo_enough s' owner x s.scopeMap.size,
    show s'.scopeMap.size + 1 + s.scopeMap.size = s.scopeMap.size + 1 + s'.scopeMap.size by omega]
  exact walk _ x (List.suffix_refl _)

end Kernel.Laws.Cells

end

/-! ## What an offer of a batch reads and writes, over any hooks -/

section
namespace PilotQ3.Offer
open Kernel Kernel.Laws.State Kernel.Laws.Cells

/-- A run that fails from `s` fails from every state of `Holds` that agrees with `s` on what it reads. -/
def FailsAt {α : Type} (Holds : State → Prop) (f : State → Except Failure (State × α)) (F : Kernel.Laws.Cells.Footprint) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → ∀ e, f s = .error e → ∃ e', f s' = .error e'

end PilotQ3.Offer

namespace PilotOffered
open Kernel Kernel.Laws.State Kernel.Laws.Cells PilotQ3.Offer

variable {s : State}

/-- `f` from `s` reads and writes within `F`, and fails from every state that agrees with `s` there. -/
structure Runs {α : Type} (Holds : State → Prop) (f : State → Except Failure (State × α)) (F : Kernel.Laws.Cells.Footprint) (s : State) : Prop where
  located : LocalAt Holds f F s
  fails : FailsAt Holds f F s

end PilotOffered

namespace Kernel.Laws.Hooks
open Kernel Kernel.Laws.State Kernel.Laws.Cells

/-- The condition an open item waits for, by the subscription its element declares. -/
def conditionFor (ctx : Ctx) (item : OpenItem) : Option ConditionTrigger := (subscription? ctx item.element).bind (·.trigger.condition?)

/-- The occurrence whose own scope occurrence an item's condition reads from, and that scope occurrence. -/
def hostOf (item : OpenItem) : OccurrenceId := item.attachedTo.getD item.id.occurrence
def homeOf (s : State) (item : OpenItem) : ScopeOccurrenceId := s.ownScope (hostOf item) item.scope

/-- `item` stands in `s`, waits for a condition, and the condition reads one of `names`. -/
def Wakes (ctx : Ctx) (names : List String) (s : State) (item : OpenItem) : Prop :=
  s.openItems[item.id]? = some item ∧ item.kind.view.conditional.isSome = true ∧
    ∃ trigger, conditionFor ctx item = some trigger ∧ ∃ name ∈ names, Laws.IL.Holds (expressionReads trigger.condition) name

/-- What an offer of a batch of `names` reads: the scan for the items it wakes (`wakes`), their entries, homes, chains and names. -/
inductive OfferReads (ctx : Ctx) (names : List String) (wakes : OpenItem → Bool) (s : State) : Cell → Prop where
  | running : OfferReads ctx names wakes s .running
  | clock : OfferReads ctx names wakes s .clock
  | instanceId : OfferReads ctx names wakes s .instanceId
  | scan : OfferReads ctx names wakes s (.itemsWhere wakes)
  | entry {item} : Wakes ctx names s item → OfferReads ctx names wakes s (.item item.id)
  | owners {item} : Wakes ctx names s item → OfferReads ctx names wakes s (.owners (hostOf item))
  | home {item k} : Wakes ctx names s item → k ∈ (s.owners.getD (hostOf item) ∅).keys → OfferReads ctx names wakes s (.scope k)
  | above {item y} : Wakes ctx names s item → Above (homeOf s item) y → OfferReads ctx names wakes s (.scope y)
  | deep {item y} : Wakes ctx names s item → Above item.scope y → OfferReads ctx names wakes s (.scope y)
  | binding {item trigger y name} : Wakes ctx names s item → conditionFor ctx item = some trigger → Above (homeOf s item) y →
      Laws.IL.Holds (expressionReads trigger.condition) name → OfferReads ctx names wakes s (.binding y name)
  | record {item} : Wakes ctx names s item → OfferReads ctx names wakes s (.record item.id.occurrence)
  | named {item occurrence y} : Wakes ctx names s item → s.occurrenceMap[item.id.occurrence]? = some occurrence → Above occurrence.scope y →
      OfferReads ctx names wakes s (.scope y)

/-- What it writes: the running lists, the woken entries, and the scans one of them satisfies with another conditional kind. -/
inductive OfferWrites (ctx : Ctx) (names : List String) (s : State) : Cell → Prop where
  | running : OfferWrites ctx names s .running
  | entry {item} : Wakes ctx names s item → OfferWrites ctx names s (.item item.id)
  | scan {item p kind} : Wakes ctx names s item → kind.view.conditional.isSome = true → p { item with kind } = true → OfferWrites ctx names s (.itemsWhere p)

/-- What an offer of a batch of `names` reads and writes, `wakes` telling the items it wakes. -/
def offerCells (ctx : Ctx) (names : List String) (wakes : OpenItem → Bool) (s : State) : Kernel.Laws.Cells.Footprint :=
  ⟨OfferReads ctx names wakes s, OfferWrites ctx names s⟩

/-- An item records what its condition says now, by `value`, or waits for no condition. -/
def Recorded (value : State → ScopeOccurrenceId → Expression → Except Failure Bool) (s : State) (item : OpenItem) (trigger : ConditionTrigger) : Prop :=
  item.kind.view.conditional = none ∨ ∃ detail now, item.kind = .conditional detail ∧ detail.lastValue = some now ∧ value s (homeOf s item) trigger.condition = .ok now

/-- **What an offer asks of the state it runs in**: every item it does not wake records what its condition says now, or lies outside
the subtree of every write. -/
def Ready (value : State → ScopeOccurrenceId → Expression → Except Failure Bool) (ctx : Ctx) (writes : List WriteEvent) (s : State) : Prop :=
  ∀ item trigger, s.openItems[item.id]? = some item → conditionFor ctx item = some trigger → ¬ Wakes ctx (writes.map (·.name)) s item →
    Recorded value s item trigger ∨ ∀ write ∈ writes, s.inSubtree write.scope (homeOf s item) = false

end Kernel.Laws.Hooks
end
