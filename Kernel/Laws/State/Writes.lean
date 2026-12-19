module

public import Kernel.Laws.State.Parts
public import Kernel.Laws.State.Counters
public import Kernel.Laws.State.BusyIndex

/-! # Laws of the kernel state: what each operation writes

Each state operation keeps every part outside its write set (`Laws.State.Writes`, `KeptOutside`), read from its
equation, or for `State.reserve` and `State.removeVariable`, whose bodies this module does not open, from the facts
records that do (`Laws.State.Reserves`, `Laws.State.SameButVariables`). A phase that applies several operations writes within the
union of theirs (`KeptOutside.trans`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- Closes a part an operation's equation leaves as it was, or one its write set holds. -/
syntax "outside" : tactic
macro_rules
  | `(tactic| outside) => `(tactic| (intro p out; cases p <;> first | rfl | exact absurd (by decide +kernel) out))

theorem signal_keptOutside (s : State) (signal : Signal) : KeptOutside Writes.signal s (s.signal signal) := by
  rw [signal_eq]; outside

theorem markEndRaised_keptOutside (s : State) (id : OccurrenceId) : KeptOutside [.endRaised] s (s.markEndRaised id) := by
  rw [markEndRaised_eq]; outside

theorem issuePosition_keptOutside (s : State) : KeptOutside Writes.issue s s.issuePosition.1 := by
  rw [issuePosition_eq]; outside

theorem recordWrites_keptOutside (s : State) (facts : List WriteFact) :
    KeptOutside Writes.recordWrites s (s.recordWrites facts) := by
  rw [recordWrites_eq]; outside

theorem holdTransient_keptOutside (s : State) (scope : ScopeOccurrenceId) (name : String) :
    KeptOutside Writes.holdTransient s (s.holdTransient scope name) := by
  rw [holdTransient_eq]; outside

theorem setVariable_keptOutside (s : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    KeptOutside Writes.setVariable s (s.setVariable target name value) := by
  rw [setVariable_eq]; outside

theorem setUnoffered_keptOutside (s : State) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    KeptOutside Writes.setUnoffered s (s.setUnoffered target name value) := by
  rw [setUnoffered_eq]; outside

theorem startReserved_keptOutside (s : State) (occurrence : Occurrence) (sourceType : String) :
    KeptOutside Writes.startReserved s (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨_, made⟩ := startReserved_placed s occurrence sourceType begun
    rw [made]; outside
  · rw [startReserved_begun s sourceType begun]
    exact .refl _ s

theorem closeOwnItems_keptOutside (s : State) (id : OccurrenceId) :
    KeptOutside Writes.closeOwnItems s (s.closeOwnItems id) := by
  rw [closeOwnItems_def]; outside

theorem disarm_keptOutside (s : State) (host : OccurrenceId) : KeptOutside Writes.disarm s (s.disarm host) := by
  rw [disarm_def]; outside

theorem retain_keptOutside (s : State) (taken : List Issue) (added : List Compensable) :
    KeptOutside Writes.retain s (s.retain taken added) := by
  rw [retain_eq]; outside

theorem emit_keptOutside (s : State) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    KeptOutside Writes.emit s (s.emit flows scope source) := by
  rw [emit_eq]; outside

theorem park_keptOutside (s : State) (waiting : Parked) : KeptOutside Writes.park s (s.park waiting) := by
  rw [park_eq]; outside

theorem removeVariable_keptOutside (s : State) (target : ScopeOccurrenceId) (name : String) :
    KeptOutside Writes.removeVariable s (s.removeVariable target name) := by
  have same := removeVariable_same s target name
  have batch : (s.removeVariable target name).batchTokens = s.batchTokens := by
    have tokens := same.tokens
    rw [allQueuedTokens, allQueuedTokens, same.queued] at tokens
    exact List.append_cancel_left tokens
  intro p out
  cases p
  all_goals first | exact absurd (by decide +kernel) out | skip
  all_goals dsimp only [Part.Agree]
  case instanceId => exact same.instanceId
  case status => exact same.status
  case scopeMap => exact same.scopeMap
  case occurrenceMap => exact same.occurrenceMap
  case batchTokens => exact batch
  case queuedTokens => exact same.queued
  case openItems => exact same.items
  case itemOrdinals => exact same.ordinals
  case scopeOrdinals => exact same.scopeOrdinals
  case occurrenceOrdinals => exact same.occurrenceOrdinals
  case issuing => exact same.issuing
  case issueNext => exact same.issueNext
  case issued => exact same.issued
  case activations => exact same.activations
  case nextOrder => exact same.nextOrder
  case outboxes => exact same.outboxes
  case failure => exact same.failure
  case journal => exact same.journal
  case transitions => exact same.transitions
  case offerRounds => exact same.offerRounds
  case draft => exact same.draft
  case busyCount => exact same.busyCount
  case idled => exact same.idled
  case tokensIn => exact same.index
  case owners => exact same.owners
  case attached => exact same.attached
  case elements => exact same.elements
  case reachIn => exact same.reachIn
  case reporting => exact same.reporting
  case calledIn => exact same.calledIn
  case refs => exact same.refs
  all_goals exact congrArg _ same.slots

theorem enterScope_keptOutside {frame : Bool} (s : State) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (owner : Option OccurrenceId) :
    KeptOutside Writes.enterScope s (s.enterScope element parent locals owner frame).1 := by
  rw [enterScope_eq]; outside

theorem clearInside_keptOutside (le : Issue → Issue → Bool) (s : State) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : KeptOutside Writes.clearInside s (s.clearInside le scope keep) := by
  obtain ⟨_, cleared⟩ := clearInside_eq (le := le) s scope keep
  rw [cleared]; outside

theorem leaveScope_keptOutside (le : Issue → Issue → Bool) (s : State) (scope : ScopeOccurrenceId) :
    KeptOutside Writes.leaveScope s (s.leaveScope le scope) := by
  rw [(leaveScope_eq (le := le) s scope).1]
  exact (clearInside_keptOutside le s scope []).then (by outside)

/-- A reservation writes the occurrence it inserts, its report and its issue; the activation table it keeps once keyed
(`Reserves.activated`). -/
theorem reserve_keptOutside {s : State} (keyed : ActivationsKeyed s) (element : ElementId) (scope : ScopeOccurrenceId)
    (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    KeptOutside Writes.reserve s (s.reserve element scope role continuation released).1 := by
  have reserves := reserve_reserves s element scope role continuation released
  have batch : (s.reserve element scope role continuation released).1.batchTokens = s.batchTokens := by
    have tokens := reserves.tokens
    rw [allQueuedTokens, allQueuedTokens, reserves.queued] at tokens
    exact List.append_cancel_left tokens
  intro p out
  cases p
  all_goals first | exact absurd (by decide +kernel) out | skip
  all_goals dsimp only [Part.Agree]
  case instanceId => exact reserves.instanceId
  case status => exact reserves.status
  case scopeMap => exact reserves.scopeMap
  case batchTokens => exact batch
  case queuedTokens => exact reserves.queued
  case variables => exact reserves.variables
  case openItems => exact reserves.itemMap.1
  case itemOrdinals => exact reserves.itemMap.2
  case scopeOrdinals => exact reserves.scopeOrdinals
  case occurrenceOrdinals => exact reserves.occurrenceOrdinals
  case issuing => exact reserves.issuing
  case activations => exact (reserves.activated keyed).activations
  case nextOrder => exact reserves.nextOrder
  case batchSignals => exact reserves.batchSignals
  case queuedSignals => exact reserves.queuedSignals
  case outboxes => exact reserves.outboxes
  case failure => exact reserves.failure
  case journal => exact reserves.journal
  case transitions => exact reserves.transitions
  case offerRounds => exact reserves.offerRounds
  case draft => exact reserves.draft
  case busyCount => exact reserves.busyCount
  case idled => exact reserves.idled
  case tokensIn => exact reserves.index
  case owners => exact reserves.ownersIndex
  case attached => exact reserves.attachedIndex
  case elements => exact reserves.elementsIndex
  case reachIn => exact reserves.reachIndex
  case calledIn => exact reserves.calledIndex
  all_goals exact congrArg _ reserves.slots

end Kernel.Laws.State
