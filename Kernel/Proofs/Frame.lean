module

public import Kernel.Proofs.Frame.Alongside
public import Kernel.Proofs.Frame.Both
public import Kernel.Laws.State.RemovalIssuer

/-! # Proofs: `Step`'s phases beside `WellFormed`

`Step`'s phases keep a property carried beside `Laws.State.WellFormed` that the state operations they apply keep
(`closurePhases_alongside`, `phases_alongside`), from the records of `Kernel.Proofs.Frame.Alongside`. Every proof lane
that carries a property beside `WellFormed` imports this module or the records' rather than another lane's; it reads no
feature, so it lies in no feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Frame

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed)

/-- The phases a micro-step's body runs keep a property beside `WellFormed` that the state operations they apply keep:
the phases that read `WellFormed` alone read its first half, and the others keep the second by `BodyAlongside` of the
step's program. -/
theorem bodyPhases_alongside {rel : Program → State → Prop} (phases : Laws.Step.BodyPhases WellFormed)
    (side : ∀ program, BodyAlongside program (rel program)) :
    Laws.Step.BodyPhases fun program s => WellFormed program s ∧ rel program s where
  clock _ s atMs holds :=
    ⟨phases.clock _ _ atMs holds.1,
      (side _).frame s _ .same holds.2⟩
  dequeue _ s signals holds fewer :=
    ⟨phases.dequeue _ _ signals holds.1 fewer, (side _).dequeue s signals holds.1 fewer.sublist holds.2⟩
  unqueue _ s unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, (side _).unqueue s unit holds.1 holds.2⟩
  untoken _ s unit issuer holds := ⟨phases.untoken _ _ unit issuer holds.1, (side _).untoken s unit issuer holds.1 holds.2⟩
  queueWrite _ _ scope writes rule holds :=
    ⟨phases.queueWrite _ _ scope writes rule holds.1, (side _).toFrameAlongside.signal holds.2 _⟩
  queueRemove _ _ scope names holds :=
    ⟨phases.queueRemove _ _ scope names holds.1, (side _).toFrameAlongside.signal holds.2 _⟩
  queueRelease _ _ occurrence holds :=
    ⟨phases.queueRelease _ _ occurrence holds.1, (side _).toFrameAlongside.signal holds.2 _⟩
  takeHeld _ _ id holds := ⟨phases.takeHeld _ _ id holds.1, (side _).toFrameAlongside.takeHeld holds.2 id⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, (side _).toFrameAlongside.recordActivation holds.2 occurrence⟩
  armIssued _ _ host element scope holds := phases.armIssued _ _ host element scope holds.1
  armScopeIssued _ _ scope holds := phases.armScopeIssued _ _ scope holds.1
  armGatewayIssued _ _ occurrence gateway scope holds :=
    phases.armGatewayIssued _ _ occurrence gateway scope holds.1
  endRecorded _ _ status failure holds := phases.endRecorded _ _ status failure holds.1
  admittedSignal _ _ unit request holds := phases.admittedSignal _ _ unit request holds.1
  admittedToken _ _ request popped holds := phases.admittedToken _ _ request popped holds.1
  completeQueued _ _ id leave writes rule holds := phases.completeQueued _ _ id leave writes rule holds.1
  resumable _ _ scope activity trigger leave resume unit holds :=
    phases.resumable _ _ scope activity trigger leave resume unit holds.1
  raisable _ _ raised origin unit holds := phases.raisable _ _ raised origin unit holds.1
  housed _ _ occurrence holds := phases.housed _ _ occurrence holds.1
  issued _ _ occurrence holds := phases.issued _ _ occurrence holds.1
  keyed _ _ holds := phases.keyed _ _ holds.1
  issuer _ _ holds := phases.issuer _ _ holds.1
  bodied _ _ occurrence holds := phases.bodied _ _ occurrence holds.1
  newest _ _ request role sourceType holds := phases.newest _ _ request role sourceType holds.1
  unrun _ _ request role sourceType holds := phases.unrun _ _ request role sourceType holds.1
  unowned _ _ request role sourceType holds := phases.unowned _ _ request role sourceType holds.1
  parkedBegun _ _ waiting occurrence holds := phases.parkedBegun _ _ waiting occurrence holds.1
  endInstance _ le s status failure holds recorded := by
    refine ⟨phases.endInstance _ le _ status failure holds.1 recorded, ?_⟩
    rw [Laws.Step.endInstance_eq]
    exact (side _).frame (s.clearInside le State.root) _ .same
      ((side _).clearInside le s State.root [] holds.1 holds.1.rooted.1 (fun _ _ none => by cases none) holds.2)
  begin _ s request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, (side _).begin s request role sourceType holds.1 stands admitted assigned origin holds.2⟩, begun.2⟩
  reserve _ s element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands (pending.imp fun _ => And.imp_left And.left)
      (popped.imp fun _ => Exists.imp fun _ => Exists.imp fun _ queued => queued.imp fun _ held => held.1)
    ⟨⟨reserved.1, (side _).reserve s element scope holds.1 stands (pending.imp fun _ => And.imp_left And.right) popped
      holds.2⟩, reserved.2⟩
  cancel _ le s id holds popped :=
    ⟨phases.cancel _ le _ id holds.1 (popped.imp fun _ held => held.1), (side _).cancel le s id holds.1 holds.2⟩

/-- The phases a closure runs keep a property beside `WellFormed` that the state operations they apply keep: the body's
by `bodyPhases_alongside`, journalling the draft and moving the batches by `ClosureAlongside`, and the issuer resets
when `rel` reads no issuer (`reissue`). -/
theorem closurePhases_alongside {rel : Program → State → Prop} (phases : Laws.Step.ClosurePhases WellFormed)
    (side : ∀ program, ClosureAlongside program (rel program))
    (reissue : ∀ program s unit, rel program s → rel program { s with issuing := unit, issueNext := 0 }) :
    Laws.Step.ClosurePhases fun program s => WellFormed program s ∧ rel program s :=
  { bodyPhases_alongside phases.toBodyPhases fun program => (side program).toBodyAlongside with
    journal := fun _ s unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended,
        (side _).journal s unit transition holds.1 holds.2 fresh started ended⟩
    queueBatch := fun _ s unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1,
        (side _).queueBatch s unit grouped groups holds.1 holds.2⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, reissue _ _ unit holds.2⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, reissue _ _ _ holds.2⟩
    unreport := fun _ s holds => ⟨phases.unreport _ _ holds.1, (side _).unreport s holds.2⟩ }

/-- `Step`'s phases keep a property beside `WellFormed` that the state operations they apply keep
(`closurePhases_alongside`), ordering the journal by `StepAlongside.runOrder`. -/
theorem phases_alongside {rel : Program → State → Prop} (phases : Laws.Step.Phases WellFormed)
    (side : ∀ program, StepAlongside program (rel program))
    (reissue : ∀ program s unit, rel program s → rel program { s with issuing := unit, issueNext := 0 }) :
    Laws.Step.Phases fun program s => WellFormed program s ∧ rel program s :=
  { closurePhases_alongside phases.toClosurePhases (fun program => (side program).toClosureAlongside) reissue with
    runOrder := fun _ start s log holds counters batches keys after made =>
      ⟨phases.runOrder _ start s log holds.1 counters batches keys after made,
        (side _).runOrder start s log holds.1 holds.2 counters batches keys after made⟩ }

/-! ## The counters a closure starts from (DC12)

No counter rises inside a closure: every identity a closure issues goes into the issue table, and a removal only prunes
the counters of what it removes. So the closure keeps `Laws.State.CountersFrom start` of the state `start` it began
from, the premise `Laws.Step.Phases.runOrder` compacts under. One record per writer group; every field but the
removals' keeps the three counter maps. -/

section Counters

variable (start : State) (program : Program)

theorem countersFrom_frame : FrameAlongside program (Laws.State.CountersFrom start) where
  frame _ _ moved held := held.same moved.scopeOrdinals moved.occurrenceOrdinals moved.itemOrdinals moved.nextOrder
    moved.activations
  emit _ _ _ _ _ _ held := by rw [Laws.State.emit_eq]; exact held.same rfl rfl rfl
  complete _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  park _ _ _ _ held := by rw [Laws.State.park_eq]; exact held.same rfl rfl rfl
  arm _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  armGateway _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  raise _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  signalBegin _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  takeCompletion _ held := by rw [Laws.State.takeCompletion_eq]; exact held.same rfl rfl rfl
  enterScope _ _ _ _ _ _ _ _ held := by rw [Laws.State.enterScope_eq]; exact held.same rfl rfl rfl
  reserve s element scope formed _ _ _ held :=
    have reserves := Laws.State.reserve_reserves s element scope
    held.same reserves.scopeOrdinals reserves.occurrenceOrdinals reserves.itemMap.2
      ((Laws.State.orders_kept s).1 element scope .element) (reserves.activated formed.activations).activations
  leaveScope le _ scope _ _ _ held := Laws.State.leaveScope_countersFrom held scope
  clearInside le _ scope keep _ _ _ held := Laws.State.clearInside_countersFrom held scope keep
  disarm _ host _ held := Laws.State.disarm_countersFrom held host
  setVariable s target name value _ held :=
    have same := Laws.State.setVariable_same s target name value
    held.same same.scopeOrdinals same.occurrenceOrdinals same.ordinals ((Laws.State.orders_kept s).2.2.2.1 target name value)
      same.activations
  removeVariable s target name _ held :=
    have same := Laws.State.removeVariable_same s target name
    held.same same.scopeOrdinals same.occurrenceOrdinals same.ordinals ((Laws.State.orders_kept s).2.2.2.2 target name)
      same.activations

theorem countersFrom_stores : StoresAlongside program (Laws.State.CountersFrom start) :=
  { countersFrom_frame start program with storeRuns := fun _ _ _ _ _ _ held _ _ => held.same rfl rfl rfl }

theorem countersFrom_alongside : Alongside program (Laws.State.CountersFrom start) :=
  { countersFrom_frame start program with
    instanceBegin := fun _ _ _ _ held => by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
    defer := fun _ _ _ _ held => by rw [Laws.State.deferBegins_eq]; exact held.same rfl rfl rfl
    leaveInstance := fun le _ _ scope _ _ _ _ held => Laws.State.leaveScope_countersFrom held scope
    runs := fun _ _ _ _ _ held => held.same rfl rfl rfl }

theorem countersFrom_occurs : OccursAlongside program (Laws.State.CountersFrom start) where
  reserve s element scope formed _ _ _ held :=
    have reserves := Laws.State.reserve_reserves s element scope
    held.same reserves.scopeOrdinals reserves.occurrenceOrdinals reserves.itemMap.2
      ((Laws.State.orders_kept s).1 element scope .element) (reserves.activated formed.activations).activations
  reserveJob s element scope formed _ _ _ held :=
    have reserves := Laws.State.reserve_reserves s element scope .job
    held.same reserves.scopeOrdinals reserves.occurrenceOrdinals reserves.itemMap.2
      ((Laws.State.orders_kept s).1 element scope .job) (reserves.activated formed.activations).activations
  occur _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.same rfl rfl rfl
  enterCalled _ _ _ _ _ formed _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact held.same rfl rfl rfl

theorem countersFrom_closure : ClosureAlongside program (Laws.State.CountersFrom start) :=
  { countersFrom_frame start program with
    unreport := fun _ held => held.same rfl rfl rfl
    dequeue := fun _ _ _ _ held => held.same rfl rfl rfl
    unqueue := fun _ _ _ held => held.same rfl rfl rfl
    untoken := fun s unit _ _ held => by rw [Laws.State.takeToken_eq]; exact held.same rfl rfl rfl
    begin := fun s request role sourceType formed _ _ _ _ held => by
      have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
      rcases begins.itemMap.2 with same | ⟨_, _, _, erased⟩
      · exact held.same begins.scopeOrdinals begins.occurrenceOrdinals same ((Laws.State.orders_kept s).2.1 request role sourceType)
          begins.activations
      · exact held.lower (fun _ => Nat.le_of_eq (by rw [begins.scopeOrdinals]))
          (fun _ => Nat.le_of_eq (by rw [begins.occurrenceOrdinals]))
          (fun _ => by rw [erased]; exact Laws.State.getD_erase_le _ _ _)
          (Nat.le_of_eq ((Laws.State.orders_kept s).2.1 request role sourceType))
          (fun _ => Nat.le_of_eq (by simp only [Laws.State.activationCount_def, begins.activations]))
    cancel := fun le _ id _ held => Laws.State.cancelOccurrence_countersFrom held id
    journal := fun _ _ _ _ held _ _ _ => held.same rfl rfl rfl
    queueBatch := fun _ _ _ _ _ held => by rw [Laws.State.queueBatch_grouped_eq]; exact held.same rfl rfl rfl }

/-- The completion pipeline keeps `WellFormed` and `CountersFrom start` beside it: starting a reservation and closing
what waited for it move no counter, removing an occurrence prunes them and journalling an end moves none. -/
theorem countersFrom_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ Laws.State.CountersFrom start s where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have started : Laws.State.CountersFrom start (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        exact holds.2.same starts.scopeOrdinals starts.occurrenceOrdinals starts.itemMap.2
          ((Laws.State.orders_kept s).2.2.1 occurrence sourceType) starts.activations
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started.same rfl rfl rfl
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, Laws.State.removeOccurrence_countersFrom holds.2 occurrence.id⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2.same rfl rfl rfl⟩

end Counters

/-! ## The transitions and the issuer a body starts from (DC12)

A micro-step's body and the hooks its conclusion runs keep the transitions and the issuer of the state the body started
from (`Laws.Step.Framed`), beside `WellFormed`: no hook journals a transition or replaces the issuer, and a removal keeps
both (`Laws.State.IssuerKept`). One record per writer group, which `Kernel.Proofs.Cancellation.Registered` assembles into
`Laws.Step.Framing`. -/

section Framed

variable (b : State) (program : Program)

/-- The transitions and the issuer of `b`. -/
abbrev IssuerOf (s : State) : Prop := s.transitions = b.transitions ∧ s.issuing = b.issuing

variable {b} in
theorem IssuerOf.kept {s t : State} (held : IssuerOf b s) (kept : Laws.State.IssuerKept s t) : IssuerOf b t :=
  ⟨kept.transitions.trans held.1, kept.issuing.trans held.2⟩

theorem issuerOf_frame : FrameAlongside program (IssuerOf b) where
  frame _ _ moved held := ⟨moved.transitions.trans held.1, moved.issuing.trans held.2⟩
  emit _ _ _ _ _ _ held := by rw [Laws.State.emit_eq]; exact held
  complete _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  park _ _ _ _ held := by rw [Laws.State.park_eq]; exact held
  arm _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  armGateway _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  raise _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  signalBegin _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  takeCompletion _ held := by rw [Laws.State.takeCompletion_eq]; exact held
  enterScope _ _ _ _ _ _ _ _ held := by rw [Laws.State.enterScope_eq]; exact held
  reserve s element scope _ _ _ _ held :=
    have reserves := Laws.State.reserve_reserves s element scope
    held.kept ⟨reserves.transitions, reserves.issuing⟩
  leaveScope le s scope _ _ _ held := held.kept (Laws.State.leaveScope_issuerKept s scope)
  clearInside le s scope keep _ _ _ held := held.kept (Laws.State.clearInside_issuerKept s scope keep)
  disarm s host _ held := held.kept (Laws.State.disarm_issuerKept s host)
  setVariable s target name value _ held :=
    have same := Laws.State.setVariable_same s target name value
    held.kept ⟨same.transitions, same.issuing⟩
  removeVariable s target name _ held :=
    have same := Laws.State.removeVariable_same s target name
    held.kept ⟨same.transitions, same.issuing⟩

theorem issuerOf_stores : StoresAlongside program (IssuerOf b) :=
  { issuerOf_frame b program with storeRuns := fun _ _ _ _ _ _ held _ _ => held }

theorem issuerOf_alongside : Alongside program (IssuerOf b) :=
  { issuerOf_frame b program with
    instanceBegin := fun _ _ _ _ held => by rw [Laws.State.signal_eq]; exact held
    defer := fun _ _ _ _ held => by rw [Laws.State.deferBegins_eq]; exact held
    leaveInstance := fun le _ _ scope _ _ _ _ held => held.kept (Laws.State.leaveScope_issuerKept _ scope)
    runs := fun _ _ _ _ _ held => held }

theorem issuerOf_occurs : OccursAlongside program (IssuerOf b) where
  reserve s element scope _ _ _ _ held :=
    have reserves := Laws.State.reserve_reserves s element scope
    held.kept ⟨reserves.transitions, reserves.issuing⟩
  reserveJob s element scope _ _ _ _ held :=
    have reserves := Laws.State.reserve_reserves s element scope .job
    held.kept ⟨reserves.transitions, reserves.issuing⟩
  occur _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  enterCalled _ _ _ _ _ formed _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact held

theorem issuerOf_body : BodyAlongside program (IssuerOf b) :=
  { issuerOf_frame b program with
    dequeue := fun _ _ _ _ held => held
    unqueue := fun _ _ _ held => held
    untoken := fun s unit _ _ held => by rw [Laws.State.takeToken_eq]; exact held
    begin := fun s request role sourceType formed _ _ _ _ held =>
      have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
      held.kept ⟨begins.transitions, begins.issuing⟩
    cancel := fun _ s id _ held => held.kept (Laws.State.cancelOccurrence_issuerKept s id) }

/-- The completion pipeline keeps `WellFormed` and the transitions and the issuer of `b` beside it. -/
theorem issuerOf_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ IssuerOf b s where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have started : IssuerOf b (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        exact holds.2.kept ⟨starts.transitions, starts.issuing⟩
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, holds.2.kept (Laws.State.removeOccurrence_issuerKept s occurrence.id)⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2⟩

/-! ### The queued tokens a body starts from (DC21)

A body and the hooks its conclusion runs queue no token under a key the state the body started from does not
(`Laws.State.QueuedFrom`): they queue tokens only into the running batch, which `State.queueBatch` keys under the unit,
and a removal or a take only drops keys. -/

open Kernel.Laws.State (QueuedFrom)

variable {b} in
theorem queuedFrom_cancel {s : State} (le : Issue → Issue → Bool) (formed : WellFormed program s) (held : QueuedFrom b s)
    (id : OccurrenceId) (side : FrameAlongside program (QueuedFrom b)) : QueuedFrom b (s.cancelOccurrence le id) :=
  side.cancelOccurrence le (fun t id _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept)
    (fun _ _ _ kept => kept) formed held

theorem queuedFrom_frame : FrameAlongside program (QueuedFrom b) where
  frame _ _ moved held := held.same moved.queuedTokens moved.queuedSignals moved.outboxes
  emit _ _ _ _ _ _ held := by rw [Laws.State.emit_eq]; exact held
  complete _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  park _ _ _ _ held := by rw [Laws.State.park_eq]; exact held
  arm _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  armGateway _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  raise _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  signalBegin _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  takeCompletion _ held := by rw [Laws.State.takeCompletion_eq]; exact held
  enterScope _ _ _ _ _ _ _ _ held := by rw [Laws.State.enterScope_eq]; exact held
  reserve s element scope _ _ _ _ held := held.kept (Laws.State.reserve_reserves s element scope).queues (Laws.State.reserve_reserves s element scope).outboxes
  leaveScope le _ _ formed present _ held := held.kept (Laws.State.leaveScope_left formed present).queues (Laws.State.leaveScope_left formed present).outboxes
  clearInside le _ _ keep formed present _ held := held.kept (Laws.State.clearInside_cleared formed present keep).queues (Laws.State.clearInside_cleared formed present keep).outboxes
  disarm s host _ held := by rw [Laws.State.disarm_def]; exact held
  setVariable s target name value _ held := held.kept (Laws.State.setVariable_same s target name value).queues (Laws.State.setVariable_same s target name value).outboxes
  removeVariable s target name _ held := held.kept (Laws.State.removeVariable_same s target name).queues (Laws.State.removeVariable_same s target name).outboxes

theorem queuedFrom_stores : StoresAlongside program (QueuedFrom b) :=
  { queuedFrom_frame b program with storeRuns := fun _ _ _ _ _ _ held _ _ => held }

theorem queuedFrom_alongside : Alongside program (QueuedFrom b) :=
  { queuedFrom_frame b program with
    instanceBegin := fun _ _ _ _ held => by rw [Laws.State.signal_eq]; exact held
    defer := fun _ _ _ _ held => by rw [Laws.State.deferBegins_eq]; exact held
    leaveInstance := fun le _ _ _ formed _ _ present held => held.kept (Laws.State.leaveScope_left formed present).queues (Laws.State.leaveScope_left formed present).outboxes
    runs := fun _ _ _ _ _ held => held }

theorem queuedFrom_occurs : OccursAlongside program (QueuedFrom b) where
  reserve s element scope _ _ _ _ held := held.kept (Laws.State.reserve_reserves s element scope).queues (Laws.State.reserve_reserves s element scope).outboxes
  reserveJob s element scope _ _ _ _ held :=
    held.kept (Laws.State.reserve_reserves s element scope .job).queues (Laws.State.reserve_reserves s element scope .job).outboxes
  occur _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  enterCalled _ _ _ _ _ formed _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact held

theorem queuedFrom_body : BodyAlongside program (QueuedFrom b) :=
  { queuedFrom_frame b program with
    dequeue := fun _ _ _ _ held => held
    unqueue := fun _ _ _ held => ⟨held.1, fun key inside => held.2.1 key (Std.ExtTreeMap.mem_of_mem_erase inside), held.2.2⟩
    untoken := fun s unit _ _ held => by
      rw [Laws.State.takeToken_eq]
      exact ⟨fun key inside => held.1 key (Std.ExtTreeMap.mem_of_mem_erase inside), held.2.1, held.2.2⟩
    begin := fun s request role sourceType formed _ _ _ _ held =>
      have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
      held.kept begins.queues begins.outboxes
    cancel := fun le s id formed held => queuedFrom_cancel program le formed held id (queuedFrom_frame b program) }

/-- The completion pipeline keeps `WellFormed` and the queued tokens of `b` beside it. -/
theorem queuedFrom_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ QueuedFrom b s where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have started : QueuedFrom b (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · exact holds.2.kept (Laws.State.startReserved_starts s sourceType begun).queues
          (Laws.State.startReserved_starts s sourceType begun).outboxes
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (queuedFrom_frame b _).removeOccurrence le
      (fun t id _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2⟩

/-! ### The idle scope occurrences a body starts from (DC21, DC29)

A body and the hooks its conclusion runs hold idle no scope occurrence other than the root that the state the body
started from did not, entry for entry, unless they report it under the issuer (`Laws.State.IdleReported`): every
writer of the busy index reports what it unmarks, and an entered scope occurrence is reported as it enters. -/

open Kernel.Laws.State (IdleReported IdleStep)

/-- A begin keeps the scope occurrences and the issuer, and reports what it unmarks (`IdleStep`). -/
theorem beginOccurrence_idle (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (state.beginOccurrence request role sourceType).1.scopes = state.scopes ∧
      (state.beginOccurrence request role sourceType).1.issuing = state.issuing ∧
      IdleStep state (state.beginOccurrence request role sourceType).1 := by
  obtain ⟨base, issued, placed⟩ := Laws.State.beginOccurrence_placed state request role sourceType
  obtain ⟨issueNext, draft, based, made⟩ := placed
  rw [made]
  rcases based with rfl | ⟨id, rfl⟩
  · exact ⟨rfl, rfl, .unmark (Laws.State.busyPut_def _ _) (Laws.State.idlePut_def _ _) fun _ inside => inside⟩
  · exact ⟨rfl, rfl, (Laws.State.IdleStep.unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside).trans
      (.unmark (Laws.State.busyPut_def _ _) (Laws.State.idlePut_def _ _) fun _ inside => inside) rfl⟩

/-- A start of a reservation keeps the scope occurrences and the issuer, and reports what it unmarks. -/
theorem startReserved_idle (state : State) (occurrence : Occurrence) (sourceType : String) :
    (state.startReserved occurrence sourceType).1.scopes = state.scopes ∧
      (state.startReserved occurrence sourceType).1.issuing = state.issuing ∧
      IdleStep state (state.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨draft, made⟩ := Laws.State.startReserved_placed state occurrence sourceType begun
    rw [made]
    exact ⟨rfl, rfl, .unmark (Laws.State.busyPut_def _ _) (Laws.State.idlePut_def _ _) fun _ inside => inside⟩
  · rw [Laws.State.startReserved_begun state sourceType begun]
    exact ⟨rfl, rfl, .same rfl rfl⟩

/-- `State.queueBatch` reports under the issuer every token it replaces. -/
theorem idleReported_queueBatch {b s : State} {unit : UnitKey} {grouped : Nat → Option UnitKey}
    (held : Laws.State.IdleReported b s) : Laws.State.IdleReported b (s.queueBatch unit grouped) := by
  rw [Laws.State.queueBatch_grouped_eq]
  exact held.kept rfl rfl (.unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)

variable {b} in
theorem idleReported_clear {s : State} (le : Issue → Issue → Bool) (held : IdleReported b s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : IdleReported b (s.clearInside le scope keep) :=
  held.step (Laws.State.clearInside_issuing s scope keep)
    (.unmark (marked := []) (by obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s scope keep; rw [made, Laws.State.busyMark_nil] <;> rfl)
      (by obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s scope keep; rw [made]) fun _ inside => inside)
    fun entry member _ => .inl ((Laws.State.clearInside_shrinks s scope keep).1.subset member)

variable {b} in
theorem idleReported_leave {s : State} (le : Issue → Issue → Bool) (held : IdleReported b s) (scope : ScopeOccurrenceId) :
    IdleReported b (s.leaveScope le scope) :=
  (idleReported_clear le held scope []).step
    (by rw [Laws.State.leaveScope_issuing, Laws.State.clearInside_issuing])
    (.unmark (marked := []) (by rw [(Laws.State.leaveScope_eq (le := le) s scope).1, Laws.State.busyMark_nil] <;> rfl)
      (by rw [(Laws.State.leaveScope_eq (le := le) s scope).1]) fun _ inside => inside)
    fun entry member _ => .inl ((Laws.State.leaveScope_scopes_sublist s scope).subset member)

variable {b} in
theorem idleReported_withoutRecord {t : State} (id : OccurrenceId) (held : IdleReported b t) :
    IdleReported b (State.withoutRecord t id) := by
  rw [Laws.State.withoutRecord_eq]
  exact held.kept rfl rfl (.unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)

variable {b} in
theorem idleReported_entered {s t : State} {id : ScopeOccurrenceId} {entry : ScopeOccurrence} (held : IdleReported b s)
    {marked unmarked : List ScopeOccurrenceId} (scopes : t.scopeMap = s.scopeMap.insert id entry)
    (issuing : t.issuing = s.issuing) (count : t.busyCount = busyUnmark (busyMark s.busyCount marked) unmarked)
    (idled : t.idled = idleReport s.idled s.issuing (entry.id :: unmarked)) : IdleReported b t :=
  held.step issuing (.unmark count (by rw [idled, issuing]) fun _ inside => List.mem_cons_of_mem _ inside)
    fun other member root => by
      rw [Laws.State.scopes_eq, scopes] at member
      rcases Laws.State.mem_scopeList_insert_sub member with rfl | old
      · exact .inr (by rw [idled, Laws.State.mem_idleReport, issuing]; exact .inr ⟨rfl, List.mem_cons_self .., root⟩)
      · exact .inl (by rw [Laws.State.scopes_eq]; exact old)

theorem idleReported_frame : FrameAlongside program (IdleReported b) where
  frame _ _ moved held := held.kept moved.scopes moved.issuing moved.idle
  emit _ _ _ _ _ _ held := by
    rw [Laws.State.emit_eq]
    exact held.kept rfl rfl (.unmark (unmarked := []) (reported := []) (by rw [Laws.State.busyUnmark_nil] <;> rfl)
      (by rw [Laws.State.idleReport_nil] <;> rfl) fun _ none => none)
  complete _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  park _ _ _ _ held := by
    rw [Laws.State.park_eq]
    exact held.kept rfl rfl (.unmark rfl rfl fun _ inside => inside)
  arm _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  armGateway _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  raise _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  signalBegin _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  takeCompletion _ held := by rw [Laws.State.takeCompletion_eq]; exact held.kept rfl rfl (.same rfl rfl)
  enterScope s element parent locals owner _ _ _ held := by
    rw [Laws.State.enterScope_eq]
    dsimp only
    exact idleReported_entered held rfl rfl rfl rfl
  reserve s element scope _ _ _ _ held :=
    have kept := Laws.State.reserve_reserves s element scope
    held.kept kept.scopes kept.issuing (.same kept.busyCount kept.idled)
  leaveScope le _ scope _ _ _ held := idleReported_leave le held scope
  clearInside le _ scope keep _ _ _ held := idleReported_clear le held scope keep
  disarm s host _ held := by
    rw [Laws.State.disarm_def]
    exact held.kept rfl rfl (.unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
  setVariable s target name value _ held :=
    have same := Laws.State.setVariable_same s target name value
    held.kept same.scopes same.issuing (.same same.busyCount same.idled)
  removeVariable s target name _ held :=
    have same := Laws.State.removeVariable_same s target name
    held.kept same.scopes same.issuing (.same same.busyCount same.idled)

theorem idleReported_stores : StoresAlongside program (IdleReported b) :=
  { idleReported_frame b program with storeRuns := fun _ _ _ _ _ _ held _ _ => held.kept rfl rfl (.same rfl rfl) }

theorem idleReported_alongside : Alongside program (IdleReported b) :=
  { idleReported_frame b program with
    instanceBegin := fun _ _ _ _ held => by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
    defer := fun _ _ _ _ held => by
      rw [Laws.State.deferBegins_eq]
      exact held.kept rfl rfl (.unmark (unmarked := []) (reported := []) (by rw [Laws.State.busyUnmark_nil] <;> rfl)
      (by rw [Laws.State.idleReport_nil] <;> rfl) fun _ none => none)
    leaveInstance := fun le _ _ scope _ _ _ _ held => idleReported_leave le held scope
    runs := fun _ _ _ _ _ held => held.kept rfl rfl (.same rfl rfl) }

theorem idleReported_occurs : OccursAlongside program (IdleReported b) where
  reserve s element scope _ _ _ _ held :=
    have kept := Laws.State.reserve_reserves s element scope
    held.kept kept.scopes kept.issuing (.same kept.busyCount kept.idled)
  reserveJob s element scope _ _ _ _ held :=
    have kept := Laws.State.reserve_reserves s element scope .job
    held.kept kept.scopes kept.issuing (.same kept.busyCount kept.idled)
  occur _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl rfl (.same rfl rfl)
  enterCalled _ _ _ _ _ _ _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]
    dsimp only
    exact idleReported_entered held rfl rfl rfl rfl

theorem idleReported_body : BodyAlongside program (IdleReported b) :=
  { idleReported_frame b program with
    dequeue := fun _ _ _ _ held => held.kept rfl rfl (.same rfl rfl)
    unqueue := fun _ _ _ held => held.kept rfl rfl (.same rfl rfl)
    untoken := fun s unit issuer _ held => by
      rw [Laws.State.takeToken_eq]
      exact held.kept rfl rfl (.unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) (by rw [issuer]) fun _ inside => inside)
    begin := fun s request role sourceType _ _ _ _ _ held =>
      have kept := beginOccurrence_idle s request role sourceType
      held.kept kept.1 kept.2.1 kept.2.2
    cancel := fun le s id formed held => (idleReported_frame b program).cancelOccurrence le
      (fun t id _ _ kept => idleReported_withoutRecord id kept)
      (fun _ _ _ kept => kept.kept rfl rfl (.same rfl rfl)) formed held }

/-- The completion pipeline keeps `WellFormed` and the idle scope occurrences of `b` beside it. -/
theorem idleReported_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ IdleReported b s where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have kept := startReserved_idle s occurrence sourceType
    have started := holds.2.kept kept.1 kept.2.1 kept.2.2
    rw [Laws.State.closeOwnItems_def]
    exact started.kept rfl rfl (.unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (idleReported_frame b _).removeOccurrence le
      (fun t id _ _ kept => idleReported_withoutRecord id kept) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2.kept rfl rfl (.same rfl rfl)⟩

/-! ### What a parked join slot's offer reads (DC21)

A body and the hooks its conclusion runs park or take off no arrival they do not report under the issuer
(`Laws.State.ParkedReported`), and change the reach entries or the parked occurrences' records of no scope occurrence
they do not report (`Laws.State.ReachReported`): parking, taking off and clearing report the arrivals they change,
every writer of the reach index or the records reports what it moves, and every other writer keeps both. -/

open Kernel.Laws.State (ParkedReported ParkedStep ReachStep Reported)

/-- A writer that keeps the slots keeps the parked arrivals and their reports. -/
theorem parkedStep_slots {s t : State} (slots : t.slots = s.slots) : ParkedStep s t :=
  .same (by rw [slots]) (by rw [slots])

/-- Parking reports the arrival it parks and the one it replaces. -/
theorem park_parkedStep (s : State) (waiting : Parked) : ParkedStep s (s.park waiting) := by
  rw [Laws.State.park_eq]
  refine .report (listed := waiting :: (s.slots.parkedMap[waiting.occurrence]?).toList.map fun flow =>
    { occurrence := waiting.occurrence, flow }) rfl fun w => ?_
  by_cases same : w.occurrence = waiting.occurrence
  · by_cases flow : w.flow = waiting.flow
    · exact .inr (by cases w; cases waiting; simp_all)
    · cases old : s.slots.parkedMap[waiting.occurrence]? with
      | none =>
        refine .inl ⟨fun member => ?_, fun member => ?_⟩
        · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert] at member
          rcases member with rfl | ⟨_, apart⟩
          · exact absurd rfl flow
          · exact absurd same apart
        · rw [FeatureSlots.parked, Laws.State.mem_parkedList, same, old] at member
          cases member
      | some replaced =>
        by_cases was : w.flow = replaced
        · exact .inr (List.mem_cons_of_mem _ (by cases w; simp_all))
        · refine .inl ⟨fun member => ?_, fun member => ?_⟩
          · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert] at member
            rcases member with rfl | ⟨_, apart⟩
            · exact absurd rfl flow
            · exact absurd same apart
          · rw [FeatureSlots.parked, Laws.State.mem_parkedList, same, old] at member
            exact absurd (Option.some.inj member) (Ne.symm was)
  · refine .inl ⟨fun member => ?_, fun member => ?_⟩
    · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert] at member
      rcases member with rfl | ⟨old, _⟩
      · exact absurd rfl same
      · exact old
    · rw [FeatureSlots.parked, Laws.State.mem_parkedList_insert]
      exact .inr ⟨member, same⟩

/-- Taking arrivals off reports the arrivals it takes. -/
theorem unpark_parkedStep (s : State) (consumed : List Parked) : ParkedStep s (s.unpark consumed) := by
  rw [Laws.State.unpark_eq]
  refine .report rfl fun w => ?_
  by_cases taken : w ∈ s.slots.parked ∧ consumed.contains w = true
  · exact .inr (Laws.State.mem_unparkedOf.mpr taken)
  · refine .inl ⟨fun member => ?_, fun member => ?_⟩
    · simp only [FeatureSlots.parked, Laws.State.parkedList_filter_consumed, List.mem_filter] at member
      exact member.1
    · simp only [FeatureSlots.parked, Laws.State.parkedList_filter_consumed, List.mem_filter]
      exact ⟨member, by simpa using fun inside => taken ⟨member, inside⟩⟩

/-- Clearing reports the arrivals it releases. -/
theorem clear_parkedStep (le : Issue → Issue → Bool) (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    ParkedStep s (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s scope keep
  rw [made]
  refine .report rfl fun w => ?_
  rw [Laws.State.parkedWithin_subtree]
  by_cases released : w ∈ s.slots.parked ∧ (s.subtree le scope).contains w.occurrence.scope = true
  · exact .inr (List.mem_filter.mpr released)
  · refine .inl ⟨fun member => ?_, fun member => ?_⟩
    · simp only [FeatureSlots.parked, Laws.State.parkedList_filter_outside, List.mem_filter] at member
      exact member.1
    · simp only [FeatureSlots.parked, Laws.State.parkedList_filter_outside, List.mem_filter]
      exact ⟨member, by simpa using fun inside => released ⟨member, inside⟩⟩

/-- A begin keeps the parked arrivals, their reports and the issuer. -/
theorem beginOccurrence_parked (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (state.beginOccurrence request role sourceType).1.issuing = state.issuing ∧
      ParkedStep state (state.beginOccurrence request role sourceType).1 := by
  obtain ⟨base, issued, placed⟩ := Laws.State.beginOccurrence_placed state request role sourceType
  obtain ⟨issueNext, draft, based, made⟩ := placed
  rw [made]
  rcases based with rfl | ⟨id, rfl⟩ <;> exact ⟨rfl, .same rfl rfl⟩

/-- A start of a reservation keeps the parked arrivals, their reports and the issuer. -/
theorem startReserved_parked (state : State) (occurrence : Occurrence) (sourceType : String) :
    (state.startReserved occurrence sourceType).1.issuing = state.issuing ∧
      ParkedStep state (state.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨draft, made⟩ := Laws.State.startReserved_placed state occurrence sourceType begun
    rw [made]
    exact ⟨rfl, .same rfl rfl⟩
  · rw [Laws.State.startReserved_begun state sourceType begun]
    exact ⟨rfl, .same rfl rfl⟩

/-- A begin reports the records it erases and inserts. -/
theorem beginOccurrence_reachStep (state : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    ReachStep state (state.beginOccurrence request role sourceType).1 := by
  obtain ⟨base, issued, placed⟩ := Laws.State.beginOccurrence_placed state request role sourceType
  obtain ⟨issueNext, draft, based, made⟩ := placed
  have begun : ReachStep base (state.beginOccurrence request role sourceType).1 := by
    rw [made]; exact .records rfl (fun _ outside => Laws.State.insert_getElem?_other _ _ outside) rfl
  rcases based with rfl | ⟨id, erased⟩
  · exact begun
  · have first : ReachStep state base := by
      rw [erased]; exact .record rfl (fun _ apart => Laws.State.foldl_erase_getElem? _ [id] (by simpa using apart)) rfl
    exact first.trans begun (by rw [erased])

/-- A start of a reservation reports the record it rewrites. -/
theorem startReserved_reachStep (state : State) (occurrence : Occurrence) (sourceType : String) :
    ReachStep state (state.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨draft, made⟩ := Laws.State.startReserved_placed state occurrence sourceType begun
    rw [made]
    exact .records rfl (fun _ outside => Laws.State.insert_getElem?_other _ _ outside) rfl
  · rw [Laws.State.startReserved_begun state sourceType begun]
    exact .same rfl rfl rfl

/-- A reservation reports the record it inserts. -/
theorem reserve_reachStep (s : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole := .element) :
    ReachStep s (s.reserve element scope role).1 :=
  have kept := Laws.State.reserve_reserves s element scope role
  .records kept.reachIndex (fun _ outside => by rw [kept.occurrenceMap]; exact Laws.State.insertIfNew_getElem?_other _ _ outside)
    kept.reporting (congrArg (·.compensation.resumes) kept.slots)

/-- Clearing reports the reach entries it unmarks and the records it removes. -/
theorem clear_reachStep (le : Issue → Issue → Bool) (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    ReachStep s (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s scope keep
  rw [made]
  exact .moveOff [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) (fun _ outside => Laws.State.filter_cleared_getElem? _ _ outside) rfl
    (fun _ member => List.mem_append_left _ (List.mem_map_of_mem member))
    fun x out => Laws.State.dropScopes_resumes_off _ _ x fun member => out (List.mem_append_right _ member)

/-- `State.queueBatch` parks and reports nothing. -/
theorem parkedReported_queueBatch {b s : State} {unit : UnitKey} {grouped : Nat → Option UnitKey}
    (held : ParkedReported b s) : ParkedReported b (s.queueBatch unit grouped) := by
  rw [Laws.State.queueBatch_grouped_eq]
  exact held.kept rfl (.same rfl rfl)

/-- `State.queueBatch` parks nothing and reports the reach entries it unmarks. -/
theorem reported_queueBatch {b s : State} {unit : UnitKey} {grouped : Nat → Option UnitKey}
    (held : Reported b s) : Reported b (s.queueBatch unit grouped) := by
  rw [Laws.State.queueBatch_grouped_eq]
  exact held.kept rfl (.same rfl rfl) (.shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)

variable {b} in
theorem reported_clear {s : State} (le : Issue → Issue → Bool) (held : Reported b s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : Reported b (s.clearInside le scope keep) :=
  held.kept (Laws.State.clearInside_issuing s scope keep) (clear_parkedStep le s scope keep) (clear_reachStep le s scope keep)

variable {b} in
theorem reported_leave {s : State} (le : Issue → Issue → Bool) (held : Reported b s) (scope : ScopeOccurrenceId) :
    Reported b (s.leaveScope le scope) :=
  (reported_clear le held scope []).kept
    (by rw [Laws.State.leaveScope_issuing, Laws.State.clearInside_issuing])
    (.same (by rw [Laws.State.leaveScope_slots_eq]) (by rw [Laws.State.leaveScope_slots_eq]))
    (by rw [(Laws.State.leaveScope_eq (le := le) s scope).1]; exact .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)

variable {b} in
theorem reported_withoutRecord {t : State} (id : OccurrenceId) (held : Reported b t) :
    Reported b (State.withoutRecord t id) := by
  rw [Laws.State.withoutRecord_eq]
  exact held.kept rfl (.same rfl rfl) (.record rfl (fun _ apart => Laws.State.foldl_erase_getElem? _ [id] (by simpa using apart)) rfl)

theorem reported_frame : FrameAlongside program (Reported b) where
  frame _ _ moved held := held.kept moved.issuing moved.parkedStep moved.reachStep
  emit _ _ _ _ _ _ held := by
    rw [Laws.State.emit_eq]
    exact held.kept rfl (.same rfl rfl) (.move _ [] (by simp only [Laws.State.reachUnmark_nil] <;> rfl) (fun _ _ => rfl) rfl fun _ member =>
      List.mem_map_of_mem (by simpa using member))
  complete _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  park s waiting _ _ held := held.kept (by rw [Laws.State.park_eq]) (park_parkedStep s waiting)
    (by rw [Laws.State.park_eq]; exact .shift _ _ rfl rfl rfl)
  arm _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  armGateway _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  raise _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  signalBegin _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  takeCompletion _ held := by
    rw [Laws.State.takeCompletion_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  enterScope s element parent locals owner _ _ _ held := by
    rw [Laws.State.enterScope_eq]
    exact held.kept rfl (.same rfl rfl) (.shift _ _ rfl rfl rfl)
  reserve s element scope _ _ _ _ held :=
    have kept := Laws.State.reserve_reserves s element scope
    held.kept kept.issuing (parkedStep_slots kept.slots) (reserve_reachStep s element scope)
  leaveScope le _ scope _ _ _ held := reported_leave le held scope
  clearInside le _ scope keep _ _ _ held := reported_clear le held scope keep
  disarm s host _ held := by
    rw [Laws.State.disarm_def]
    exact held.kept rfl (.same rfl rfl) (.move [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) (fun _ outside => Laws.State.foldl_erase_getElem? _ _ outside) rfl
      fun _ member => List.mem_map_of_mem member)
  setVariable s target name value _ held :=
    have same := Laws.State.setVariable_same s target name value
    held.kept same.issuing (parkedStep_slots same.slots) (.same same.reachIn same.occurrenceMap same.reporting
      (congrArg (·.compensation.resumes) same.slots))
  removeVariable s target name _ held :=
    have same := Laws.State.removeVariable_same s target name
    held.kept same.issuing (parkedStep_slots same.slots) (.same same.reachIn same.occurrenceMap same.reporting
      (congrArg (·.compensation.resumes) same.slots))

theorem reported_stores : StoresAlongside program (Reported b) :=
  { reported_frame b program with
    storeRuns := fun _ _ _ _ _ _ held _ reported => held.kept rfl (.same rfl rfl) reported.reachStep }

theorem reported_alongside : Alongside program (Reported b) :=
  { reported_frame b program with
    instanceBegin := fun _ _ _ _ held => by
      rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
    defer := fun _ _ _ _ held => by
      rw [Laws.State.deferBegins_eq]
      exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
    leaveInstance := fun le _ _ scope _ _ _ _ held => reported_leave le held scope
    runs := fun _ _ _ _ _ held => held.kept rfl (.same rfl rfl) (.same rfl rfl rfl) }

theorem reported_occurs : OccursAlongside program (Reported b) where
  reserve s element scope _ _ _ _ held :=
    have kept := Laws.State.reserve_reserves s element scope
    held.kept kept.issuing (parkedStep_slots kept.slots) (reserve_reachStep s element scope)
  reserveJob s element scope _ _ _ _ held :=
    have kept := Laws.State.reserve_reserves s element scope .job
    held.kept kept.issuing (parkedStep_slots kept.slots) (reserve_reachStep s element scope .job)
  occur _ _ _ _ _ _ _ _ _ held := by
    rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by
    rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by
    rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
  enterCalled _ _ _ _ _ _ _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]
    exact held.kept rfl (.same rfl rfl) (.shift _ _ rfl rfl rfl)

theorem reported_body : BodyAlongside program (Reported b) :=
  { reported_frame b program with
    dequeue := fun _ _ _ _ held => held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
    unqueue := fun _ _ _ held => held.kept rfl (.same rfl rfl) (.same rfl rfl rfl)
    untoken := fun s unit issuer _ held => by
      rw [Laws.State.takeToken_eq]
      exact held.kept rfl (.same rfl rfl) (.shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)
    begin := fun s request role sourceType _ _ _ _ _ held =>
      have kept := beginOccurrence_parked s request role sourceType
      held.kept kept.1 kept.2 (beginOccurrence_reachStep s request role sourceType)
    cancel := fun le s id formed held => (reported_frame b program).cancelOccurrence le
      (fun t id _ _ kept => reported_withoutRecord id kept)
      (fun _ _ _ kept => kept.kept rfl (.same rfl rfl) (.same rfl rfl rfl)) formed held }

/-- The completion pipeline keeps `WellFormed` and the reports of `b` beside it. -/
theorem reported_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ Reported b s where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have kept := startReserved_parked s occurrence sourceType
    have started := holds.2.kept kept.1 kept.2 (startReserved_reachStep s occurrence sourceType)
    rw [Laws.State.closeOwnItems_def]
    exact started.kept rfl (.same rfl rfl) (.shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (reported_frame b _).removeOccurrence le
      (fun t id _ _ kept => reported_withoutRecord id kept) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2.kept rfl (.same rfl rfl) (.same rfl rfl rfl)⟩

/-- What `Laws.Step.Framed` keeps beside the base invariant from the state a body started from: its issuer
(`IssuerOf`), the keys it may queue tokens under (`QueuedFrom`), the idle scope occurrences it reports
(`IdleReported`) and what a parked join slot's offer reads that it changes (`Reported`). -/
abbrev FramedBy (s : State) : Prop := IssuerOf b s ∧ QueuedFrom b s ∧ IdleReported b s ∧ Reported b s

theorem framedBy_alongside : Alongside program (FramedBy b) :=
  alongside_both (issuerOf_alongside b program) (alongside_both (queuedFrom_alongside b program)
    (alongside_both (idleReported_alongside b program) (reported_alongside b program)))

theorem framedBy_stores : StoresAlongside program (FramedBy b) :=
  storesAlongside_both (issuerOf_stores b program) (storesAlongside_both (queuedFrom_stores b program)
    (storesAlongside_both (idleReported_stores b program) (reported_stores b program)))

theorem framedBy_occurs : OccursAlongside program (FramedBy b) :=
  occursAlongside_both (issuerOf_occurs b program) (occursAlongside_both (queuedFrom_occurs b program)
    (occursAlongside_both (idleReported_occurs b program) (reported_occurs b program)))

theorem framedBy_body : BodyAlongside program (FramedBy b) :=
  bodyAlongside_both (issuerOf_body b program) (bodyAlongside_both (queuedFrom_body b program)
    (bodyAlongside_both (idleReported_body b program) (reported_body b program)))

theorem framedBy_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ FramedBy b s :=
  pipelinePhases_both (issuerOf_pipelinePhases b pipeline)
    (pipelinePhases_both (queuedFrom_pipelinePhases b pipeline)
      (pipelinePhases_both (idleReported_pipelinePhases b pipeline) (reported_pipelinePhases b pipeline)))

end Framed

end Kernel.Proofs.Frame
