module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.Scopes
public import Kernel.Proofs.Step.Scopes
public import Kernel.Laws.MultiInstance.Rules
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.State.Summarized

/-! Scratch (K5b Q4 calibration, step 2): Scopes' operations record (`Laws.Scopes.ScopesOps`, 14 fields) for
`Laws.Step.NestedInv`, field by field, from the `WellFormed` fill (`Proofs.Step.scopesOps`) and the State writer laws of
`Laws.State.Nested`. Each field is its own theorem so the fill rate is read per field; a field that needs a premise the
record does not carry states it as an extra hypothesis, named for who would supply it. -/

@[expose] public section

namespace K5bQ4.ScopesNested

open Kernel Kernel.Laws.State
open Kernel.Laws.Step (NestedInv)

variable {program : Program}

theorem hold {state : State} {held : Occurrence} (holds : NestedInv program state) (member : held ∈ state.occurrences) :
    NestedInv program (state.hold held) :=
  ⟨(Proofs.Step.scopesOps (program := program)).hold state held holds.1 member, holds.2.same rfl rfl rfl rfl⟩

theorem cancel {state : State} (id : OccurrenceId) (holds : NestedInv program state) :
    NestedInv program (state.signal (.cancel id)) :=
  ⟨(Proofs.Step.scopesOps (program := program)).cancel state id holds.1,
    signal_nests holds.2 (fun _ same => by cases same) fun _ _ _ _ _ _ same => by cases same⟩

theorem owner {state : State} {scope : ScopeOccurrence} {occurrence : Occurrence} (holds : NestedInv program state)
    (member : scope ∈ state.scopes) (owned : occurrence ∈ state.occurrences) (link : scope.occurrence = some occurrence.id) :
    occurrence.begun = true :=
  (Proofs.Step.scopesOps (program := program)).owner state scope occurrence holds.1 member owned link

theorem complete {state : State} {occurrence : Occurrence} {leave : Leave} {writes : Outputs} {rule : WriteRule}
    (holds : NestedInv program state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unnamed : ∀ selected, leave = .flows selected → selected = []) :
    NestedInv program (state.signal (.complete occurrence.id leave writes rule)) :=
  ⟨(Proofs.Step.scopesOps (program := program)).complete state occurrence leave writes rule holds.1 member begun unnamed,
    signal_nests holds.2 (fun _ same => by cases same) fun _ _ _ _ _ _ same => by cases same⟩

theorem disarm {state : State} (host : OccurrenceId) (holds : NestedInv program state) :
    NestedInv program (state.disarm host) :=
  ⟨(Proofs.Step.scopesOps (program := program)).disarm state host holds.1,
    holds.2.shrink (.of_lists (fun _ inside => by rw [disarm_def] at inside; exact inside)
      (fun _ inside => (disarm_occurrences state host).subset inside)
      (fun _ inside => by rw [disarm_def] at inside; exact inside) (fun _ inside => by rw [disarm_def] at inside; exact inside))⟩

theorem clearInside_shrinks' {le : Issue → Issue → Bool} {state : State} (formed : WellFormed program state)
    (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : Shrinks state (state.clearInside le scope keep) :=
  .of_lists (fun _ inside => (clearInside_shrinks state scope keep).1.subset inside)
    (fun _ inside => by
      rw [clearInside_occurrences formed.rangeKeyed] at inside
      exact (List.mem_filter.mp inside).1)
    (fun _ inside => (allQueuedTokens_clearInside state scope keep).subset inside)
    (fun _ inside => allSignals_clearInside state scope keep ▸ inside)

theorem clear {le : Issue → Issue → Bool} {state : State} {occurrence : Occurrence} {inner : Option OccurrenceId}
    (holds : NestedInv program state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (ready : ∀ id ∈ inner.toList, Beginnable state occurrence.scope id ∧ Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope ∧
        StartsUnder program found.element occurrence.element) :
    NestedInv program (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)) ∧
      occurrence ∈ (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)).occurrences ∧
      ∀ id ∈ inner.toList,
        Beginnable (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)) occurrence.scope id ∧
        Unclaimed (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)) id := by
  obtain ⟨formed, rest⟩ := (Proofs.Step.scopesOps (program := program)).clear le state occurrence inner holds.1 member begun ready
  exact ⟨⟨formed, holds.2.shrink (clearInside_shrinks' holds.1 _ _)⟩, rest⟩

theorem clearFired {le : Issue → Issue → Bool} {state : State} {scope : ScopeOccurrenceId} (holds : NestedInv program state)
    (present : scope ∈ scopeIds state) :
    NestedInv program (state.clearInside le scope) ∧ scope ∈ scopeIds (state.clearInside le scope) := by
  obtain ⟨formed, rest⟩ := (Proofs.Step.scopesOps (program := program)).clearFired le state scope holds.1 present
  exact ⟨⟨formed, holds.2.shrink (clearInside_shrinks' holds.1 _ _)⟩, rest⟩

theorem recordWrites {state : State} (facts : List WriteFact) (holds : NestedInv program state) :
    NestedInv program (state.recordWrites facts) :=
  ⟨(Proofs.Step.scopesOps (program := program)).recordWrites state facts holds.1,
    holds.2.same (by rw [recordWrites_eq]) (by rw [recordWrites_eq]) (by rw [recordWrites_eq]; rfl) (by rw [recordWrites_eq]; rfl)⟩

theorem endInstance {state : State} {status : InstanceStatus} {failure : Option InstanceFailure}
    (holds : NestedInv program state) (recorded : failure.isSome = true ↔ status = .failed) :
    NestedInv program (state.signal (.endInstance status failure)) :=
  ⟨(Proofs.Step.scopesOps (program := program)).endInstance state status failure holds.1 recorded,
    signal_nests holds.2 (fun _ same => by cases same) fun _ _ _ _ _ _ same => by cases same⟩

theorem handling {state : State} (handledError : Option InstanceFailure) (holds : NestedInv program state) :
    NestedInv program { state with handledError } :=
  ⟨(Proofs.Step.scopesOps (program := program)).handling state handledError holds.1, holds.2.same rfl rfl rfl rfl⟩

theorem interrupt {state : State} (interrupted : TreeMap ScopeOccurrenceId Unit compare) (holds : NestedInv program state) :
    NestedInv program { state with interrupted } :=
  ⟨(Proofs.Step.scopesOps (program := program)).interrupt state interrupted holds.1, holds.2.same rfl rfl rfl rfl⟩

theorem signalScopes (program : Program) (state : State) (signal : Signal) : (state.signal signal).scopes = state.scopes :=
  (Proofs.Step.scopesOps (program := program)).signalScopes state signal

/-! ## The two fields the record's premises do not settle -/

/-- What every queued `occur` names: an issued scope occurrence (the K5b hubs calibration's `occursIssued`). -/
def OccursIssued (s : State) : Prop :=
  ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s → ScopeIssued s scope

/-- **`enter`**, as the hubs calibration measured it (`spikes/k5b-hubs/NestedEnter.lean`): two premises the record does
not carry, `known` (Scopes' own lookup) and `occursIssued` (the producers of `Signal.occur`). -/
theorem enter {state : State} {element : ElementId} {locals : List (String × Value)} {occurrence : Occurrence}
    {inner : Option OccurrenceId} (holds : NestedInv program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (named : element = occurrence.element)
    (claimable : ∀ id ∈ inner.toList, Beginnable state occurrence.scope id ∧ Unclaimed state id)
    (known : (program.element? element).isSome = true) (occursIssued : OccursIssued state) :
    NestedInv program (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id)).1.occurrences = state.occurrences ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id)).2 ∈
        scopeIds (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id ∈ inner.toList,
        Beginnable (state.enterScope element occurrence.scope locals (some occurrence.id)).1
          (state.enterScope element occurrence.scope locals (some occurrence.id)).2 id ∧
        Unclaimed (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id := by
  obtain ⟨formed, rest⟩ := (Proofs.Step.scopesOps (program := program)).enter state element locals occurrence inner holds.1 member
    begun named claimable
  refine ⟨⟨formed, ?_⟩, rest⟩
  subst named
  exact enterScope_nests holds.1 holds.2 (holds.1.owned.occurrenceScopes occurrence member) known
    (fun holder held same => holds.2.2.occurrences occurrence member holder held same) occursIssued locals (some occurrence.id)

/-- **`begin`**, with the premise the record does not carry: the begin lies where it begins (`BeginPlaced`), DC17's
IL-level placement. `Laws.Flow.BeginAnchored`, the record's premise, places by process (`Linked`, `AnchoredBy`) and
reads Multi-Instance runs, compensation records, called roots and held raises, none of which `Nests` places. -/
theorem begin {state : State} {request : BeginRequest} (holds : NestedInv program state)
    (stands : request.scope ∈ scopeIds state) (inner : request.inner = none) (flow : request.continuation = .flow)
    (owned : ∀ id, request.reserved = some id → ∃ entry ∈ state.scopes, entry.id = request.scope ∧ entry.occurrence.isSome)
    (nodup : (names request).Nodup)
    (admitted : ∀ id ∈ names request, Beginnable state request.scope id ∧ Unclaimed state id)
    (anchored : Laws.Flow.BeginAnchored (NestedInv program) program state request)
    (placed : BeginPlaced program state request) :
    NestedInv program (state.signal (.begin request)) :=
  ⟨(Proofs.Step.scopesOps (program := program)).begin state request holds.1 stands inner flow owned nodup admitted
      (anchored.mono fun _ => And.left),
    signal_nests holds.2 (fun _ same => by cases same; exact placed) fun _ _ _ _ _ _ same => by cases same⟩

/-- **What Scopes' callers of `begin` can supply** (`Laws.Scopes.entered_anchored`'s premises, both call sites): a
child of the element a standing scope occurrence was entered for, begun in it, lies there by its IL parent, under
`IdsUnique`, an admission fact. -/
theorem entered_placed {state : State} {request : BeginRequest} {entry : ScopeOccurrence} {anchor : ElementId}
    (ids : Laws.MultiInstance.IdsUnique program) (formed : WellFormed program state) (member : entry ∈ state.scopes)
    (named : entry.id = request.scope) (element : entry.element = some anchor)
    (child : ∃ child ∈ program.children (some anchor), child.header.id = request.element)
    (reserved : ∀ occurrence ∈ state.occurrences, request.reserved = some occurrence.id → occurrence.element = request.element) :
    BeginPlaced program state request := by
  obtain ⟨found, inside, same⟩ := child
  have lookup : program.element? request.element = some found :=
    Laws.IL.element?_unique (Laws.IL.mem_children inside) same fun other otherIn otherNamed =>
      nodup_map_eq ids.headers otherIn (Laws.IL.mem_children inside) (otherNamed.trans same.symm)
  have parent : found.header.parent = some anchor := by
    unfold Program.children at inside
    have := (List.mem_filter.mp inside).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  refine ⟨fun holder held at_ => ?_, reserved⟩
  have same' : holder = entry :=
    nodup_map_eq formed.distinct.scopes held member (at_.trans named.symm)
  subst same'
  exact .lies (.inside element (by rw [ilParent_of_element lookup, parent]))

/-- **`entered_placed`'s `reserved` half, discharged at the implicit-start site** (`Laws.Scopes.implicitBegins_keeps`):
its begins name no reservation. -/
theorem entered_placed_bare {state : State} {request : BeginRequest} {entry : ScopeOccurrence} {anchor : ElementId}
    (ids : Laws.MultiInstance.IdsUnique program) (formed : WellFormed program state) (member : entry ∈ state.scopes)
    (named : entry.id = request.scope) (element : entry.element = some anchor)
    (child : ∃ child ∈ program.children (some anchor), child.header.id = request.element)
    (unreserved : request.reserved = none) : BeginPlaced program state request :=
  entered_placed ids formed member named element child fun _ _ same => by rw [unreserved] at same; cases same

/-- **The `reserved` half at the triggered-start site, restated** (`Laws.Scopes.behaveSubProcess_keeps`, the begin
`{ element := start, scope, reserved := entry.inner }` of `Feature.Scopes.behaveSubProcess`): exactly the fact that the
occurrence the entry's `inner` names is of the start `innerStart?` chose. Scopes holds no such fact; `entry.inner` is the
`inner` of the Event Sub-Process's begin request (`Step.Begin`, `ScopeEntry.inner := request.inner`), which only
`Feature.Subscriptions.fireEventStart` sets (`inner := some item.id.occurrence`, the start subscription's reservation). -/
def InnerOfStart (state : State) (inner : Option OccurrenceId) (start : ElementId) : Prop :=
  ∀ occurrence ∈ state.occurrences, inner = some occurrence.id → occurrence.element = start

theorem entered_placed_inner {state : State} {entry : ScopeOccurrence} {anchor start : ElementId}
    {inner : Option OccurrenceId} {scope : ScopeOccurrenceId}
    (ids : Laws.MultiInstance.IdsUnique program) (formed : WellFormed program state) (member : entry ∈ state.scopes)
    (named : entry.id = scope) (element : entry.element = some anchor)
    (child : ∃ child ∈ program.children (some anchor), child.header.id = start)
    (innerOf : InnerOfStart state inner start) :
    BeginPlaced program state { element := start, scope, reserved := inner } :=
  entered_placed ids formed member named element child innerOf

end K5bQ4.ScopesNested
