module

public import Kernel.Proofs.Frame.Alongside
public import Kernel.Laws.State.RemovalIssuer

/-! # Proofs: two properties carried beside `WellFormed` together

The records of `Kernel.Proofs.Frame.Alongside` for two properties give them for both at once (`frameAlongside_both` and
its siblings): each operation keeps each half, and a premise read off states that kept both is one read off states
that kept either. The walk's start-relative property (`Proofs.State.KeysAux`) carries the closure's counters
(`Laws.State.CountersFrom`) and the occurrence keys (`Keyed`) this way. Nothing executable imports this module.
-/

@[expose] public section

/-! ## Proofs: occurrences are keyed in their scope occurrences beside `WellFormed`

`Keyed`: every occurrence's key leads with the scope occurrence it stands in, DC26's occurrence clause, which the
commit's renaming reads (`Laws.Step.Phases.runOrder`'s `keys`). Every writer of `State.occurrences` keeps it: a
reservation is keyed in the scope occurrence it is made in (`Laws.State.Reserves.keyed`), a begun occurrence in the one
it begins in, a reservation begun elsewhere being re-keyed there (`Laws.State.Begins.keyed`), and the other
writers keep or drop records.
-/

namespace Kernel.Proofs.Frame

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed)

/-- Every occurrence's key leads with its scope occurrence. -/
def Keyed (s : State) : Prop := ∀ o ∈ s.occurrences, o.id.scope = o.scope

/-- Fewer occurrences stay keyed. -/
theorem Keyed.sublist {s t : State} (fewer : t.occurrences.Sublist s.occurrences) (held : Keyed s) :
    Keyed t := fun occurrence member => held occurrence (fewer.subset member)

/-- The same occurrences stay keyed. -/
theorem Keyed.same {s t : State} (same : t.occurrences = s.occurrences) (held : Keyed s) : Keyed t :=
  fun occurrence member => held occurrence (same ▸ member)

/-- A reservation is keyed in the scope occurrence it is made in. -/
theorem keyed_reserve {s : State} (held : Keyed s) (element : ElementId) (scope : ScopeOccurrenceId)
    (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) : Keyed (s.reserve element scope role continuation released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  intro occurrence member
  rcases reserves.mem_occurrences member with old | made
  · exact held occurrence old
  · rw [made, reserves.keyed, reserves.placed]

/-- A begin keeps the occurrences keyed: the begun occurrence is keyed in the request's scope occurrence, which it
begins in. -/
theorem keyed_begin {s : State} (held : Keyed s) (keyed : Laws.State.OccurrencesKeyed s.occurrenceMap)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    Keyed (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => keyed) role sourceType
  intro occurrence member
  rcases begins.mem_occurrences member with old | made
  · exact held occurrence old
  · rw [made, begins.keyed, begins.scope]

section Records

variable (program : Program)

theorem keyed_frame : FrameAlongside program Keyed where
  frame _ _ moved held := held.same moved.occurrences
  emit _ _ _ _ _ _ _ _ held := by rw [Laws.State.emit_eq]; exact held
  complete _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  park _ _ _ _ held := by rw [Laws.State.park_eq]; exact held
  raise _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  signalBegin _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  enterScope _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.enterScope_eq]; exact held
  reserve _ element scope _ _ _ _ held := keyed_reserve held element scope
  leaveScope le s scope _ _ _ held := held.sublist (Laws.State.leaveScope_occurrences s scope)
  clearInside le _ scope keep formed present _ held :=
    held.sublist (Laws.State.clearInside_cleared formed present keep).occurrencesSublist
  disarm s host _ held := held.sublist (Laws.State.disarm_occurrences s host)
  setVariable s target name value _ held := held.same (Laws.State.setVariable_same s target name value).occurrences
  removeVariable s target name _ held := held.same (Laws.State.removeVariable_same s target name).occurrences

theorem keyed_stores : StoresAlongside program Keyed :=
  { keyed_frame program with storeRuns := fun _ _ _ _ _ held _ _ => held }

theorem keyed_alongside : Alongside program Keyed :=
  { keyed_frame program with
    instanceBegin := fun _ _ _ _ _ held => by rw [Laws.State.signal_eq]; exact held
    defer := fun _ _ _ _ _ held => by rw [Laws.State.deferBegins_eq]; exact held
    leaveInstance := fun le s _ scope _ _ _ _ held => held.sublist (Laws.State.leaveScope_occurrences s scope)
    runs := fun _ _ _ _ _ held => held }

theorem keyed_occurs : OccursAlongside program Keyed where
  reserve _ element scope role continuation released _ _ _ _ held := keyed_reserve held element scope role continuation released
  occur _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  errorCompensate _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  enterCalled _ _ _ _ _ formed _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact held

/-- Dropping an occurrence's record keeps the occurrences keyed. -/
theorem keyed_withoutRecord (t : State) (id : OccurrenceId) (held : Keyed t) :
    Keyed (State.withoutRecord t id) :=
  held.sublist (Laws.State.withoutRecord_occurrences_sublist t id)

/-- Cancelling an occurrence withdraws its items, drops its record and journals its end. -/
theorem keyed_cancel {s : State} (formed : WellFormed program s) (held : Keyed s) (id : OccurrenceId) :
    Keyed (s.cancelOccurrence le id) :=
  (keyed_frame program).cancelOccurrence le (fun t id _ _ kept => keyed_withoutRecord t id kept)
    (fun _ _ _ kept => kept) formed held

/-- `Step`'s own phases keep the occurrences keyed: every begin does (`keyed_begin`), and taking work off the queues,
cancelling, journalling and moving the batches touch no occurrence's key or scope occurrence. -/
theorem keyed_closure : ClosureAlongside program Keyed :=
  { keyed_frame program with
    dequeue := fun _ _ _ _ held => held
    unqueue := fun _ _ _ held => held
    untoken := fun s unit _ _ held => by rw [Laws.State.takeToken_eq]; exact held
    begin := fun _ request role sourceType formed _ _ _ _ held =>
      keyed_begin held formed.distinct.occurrencesKeyed request role sourceType
    cancel := fun le _ id formed held => keyed_cancel program formed held id
    journal := fun _ _ _ _ held _ _ _ => held
    queueBatch := fun _ _ _ _ _ held => by rw [Laws.State.queueBatch_grouped_eq]; exact held }

/-- The completion pipeline keeps `WellFormed` and the occurrences keyed: starting a reservation changes no key or scope
occurrence, and removing an occurrence drops records. -/
theorem keyed_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ Keyed s where
  startReserved _ s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : Keyed (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        intro other inside
        rcases starts.mem_occurrences inside with old | rfl
        · exact holds.2 other old
        · exact holds.2 occurrence member
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (keyed_frame _).removeOccurrence le (fun t id _ _ kept => keyed_withoutRecord t id kept) holds.1 holds.2⟩,
      removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2⟩

end Records

end Kernel.Proofs.Frame

namespace Kernel.Proofs.Frame

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed)

section Weaken

variable {inv weaker : State → Prop} (implies : ∀ s, inv s → weaker s)
include implies

private theorem popped_mono {signal : Signal} {state : State} (popped : Laws.State.Popped inv signal state) :
    Laws.State.Popped weaker signal state :=
  let ⟨queue, unit, held, ⟨found, same⟩⟩ := popped
  ⟨queue, unit, implies queue held, found, same⟩

private theorem rollsBack_mono {trigger : OccurrenceName} {state : State} (back : Laws.State.RollsBack inv trigger state) :
    Laws.State.RollsBack weaker trigger state :=
  let ⟨base, raised, origin, ⟨searched, popped, rest⟩⟩ := back
  ⟨base, raised, origin, searched, popped_mono implies popped, rest⟩

private theorem begunFrom_mono {state : State} {occurrence : Occurrence} (begun : Laws.State.BegunFrom inv state occurrence) :
    Laws.State.BegunFrom weaker state occurrence :=
  begun.imp implies

private theorem raisesFrom_mono {occurrence : Occurrence} {state : State} (raises : Laws.State.RaisesFrom inv occurrence state) :
    Laws.State.RaisesFrom weaker occurrence state :=
  let ⟨base, begun, rest⟩ := raises
  ⟨base, begunFrom_mono implies begun, rest⟩

private theorem pendingIn_mono {element : ElementId} (pending : Laws.Step.PendingIn inv element) :
    Laws.Step.PendingIn weaker element :=
  let ⟨held, holds, queued⟩ := pending
  ⟨held, implies held holds, queued⟩

private theorem resumeQueued_mono {state : State} {resume : Resume}
    (queued : Laws.Compensation.ResumeQueued inv state resume) : Laws.Compensation.ResumeQueued weaker state resume :=
  let ⟨queue, holds, rest⟩ := queued
  ⟨queue, implies queue holds, rest⟩

private theorem resumesPending_mono {s : State} {compensation : Compensations} (pending : ResumesPending inv s compensation) :
    ResumesPending weaker s compensation :=
  fun run member element at_ leave resumes => (pending run member element at_ leave resumes).imp_right (pendingIn_mono implies)

end Weaken

section Both

variable {program : Program} {A B : State → Prop}

private theorem left : ∀ s, (WellFormed program s ∧ (A s ∧ B s)) → WellFormed program s ∧ A s := fun _ held => ⟨held.1, held.2.1⟩

private theorem right : ∀ s, (WellFormed program s ∧ (A s ∧ B s)) → WellFormed program s ∧ B s := fun _ held => ⟨held.1, held.2.2⟩

/-- The state operations of `FrameAlongside` keep two properties together that they keep each. -/
theorem frameAlongside_both (a : FrameAlongside program A) (b : FrameAlongside program B) :
    FrameAlongside program fun s => A s ∧ B s where
  frame s t moved held := ⟨a.frame s t moved held.1, b.frame s t moved held.2⟩
  emit s o flows source formed scope' flowing leaves held :=
    ⟨a.emit s o flows source formed scope' flowing (leaves.mono left) held.1,
      b.emit s o flows source formed scope' flowing (leaves.mono right) held.2⟩
  complete s id leave writes rule source held :=
    ⟨a.complete s id leave writes rule (source.mono fun _ both => both.1) held.1,
      b.complete s id leave writes rule (source.mono fun _ both => both.2) held.2⟩
  park s waiting formed found held := ⟨a.park s waiting formed found held.1, b.park s waiting formed found held.2⟩
  raise s raised origin formed uncancel found held :=
    ⟨a.raise s raised origin formed uncancel (found.mono left) held.1,
      b.raise s raised origin formed uncancel (found.mono right) held.2⟩
  signalBegin s request formed fits anchored held :=
    ⟨a.signalBegin s request formed fits (anchored.mono left) held.1,
      b.signalBegin s request formed fits (anchored.mono right) held.2⟩
  enterScope s element parent locals owner formed stands anchored source unscoped held :=
    ⟨a.enterScope s element parent locals owner formed stands (anchored.mono left) source unscoped held.1,
      b.enterScope s element parent locals owner formed stands (anchored.mono right) source unscoped held.2⟩
  reserve s element scope formed stands pending popped held :=
    ⟨a.reserve s element scope formed stands (pendingIn_mono (fun _ both => both.1) pending)
        (popped.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => popped_mono left) held.1,
      b.reserve s element scope formed stands (pendingIn_mono (fun _ both => both.2) pending)
        (popped.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => popped_mono right) held.2⟩
  leaveScope le s scope formed stands owned held :=
    ⟨a.leaveScope le s scope formed stands owned held.1, b.leaveScope le s scope formed stands owned held.2⟩
  clearInside le s scope keep formed stands outside held :=
    ⟨a.clearInside le s scope keep formed stands outside held.1, b.clearInside le s scope keep formed stands outside held.2⟩
  disarm s host formed held := ⟨a.disarm s host formed held.1, b.disarm s host formed held.2⟩
  setVariable s target name value formed held :=
    ⟨a.setVariable s target name value formed held.1, b.setVariable s target name value formed held.2⟩
  removeVariable s target name formed held :=
    ⟨a.removeVariable s target name formed held.1, b.removeVariable s target name formed held.2⟩

/-- `StoresAlongside` of two properties together. -/
theorem storesAlongside_both (a : StoresAlongside program A) (b : StoresAlongside program B) :
    StoresAlongside program fun s => A s ∧ B s :=
  { frameAlongside_both a.toFrameAlongside b.toFrameAlongside with
    storeRuns := fun s compensation formed pending stored held reporting reported =>
      ⟨a.storeRuns s compensation formed (resumesPending_mono (fun _ both => both.1) pending)
          (stored.mono fun _ => resumeQueued_mono left) held.1 reporting reported,
        b.storeRuns s compensation formed (resumesPending_mono (fun _ both => both.2) pending)
          (stored.mono fun _ => resumeQueued_mono right) held.2 reporting reported⟩ }

/-- `Alongside` of two properties together. -/
theorem alongside_both (a : Alongside program A) (b : Alongside program B) : Alongside program fun s => A s ∧ B s :=
  { frameAlongside_both a.toFrameAlongside b.toFrameAlongside with
    instanceBegin := fun s request formed unheld anchored held =>
      ⟨a.instanceBegin s request formed unheld (anchored.mono left) held.1,
        b.instanceBegin s request formed unheld (anchored.mono right) held.2⟩
    defer := fun s requests formed unheld anchored held =>
      ⟨a.defer s requests formed unheld (fun request member => (anchored request member).mono left) held.1,
        b.defer s requests formed unheld (fun request member => (anchored request member).mono right) held.2⟩
    leaveInstance := fun le s run scope formed member active stands held =>
      ⟨a.leaveInstance le s run scope formed member active stands held.1,
        b.leaveInstance le s run scope formed member active stands held.2⟩
    runs := fun s runs marks formed anchored held =>
      ⟨a.runs s runs marks formed (fun run member => (anchored run member).mono left) held.1,
        b.runs s runs marks formed (fun run member => (anchored run member).mono right) held.2⟩ }

/-- `OccursAlongside` of two properties together. -/
theorem occursAlongside_both (a : OccursAlongside program A) (b : OccursAlongside program B) :
    OccursAlongside program fun s => A s ∧ B s where
  reserve s element scope role continuation released formed stands on anchored held :=
    ⟨a.reserve s element scope role continuation released formed stands on (anchored.mono left) held.1,
      b.reserve s element scope role continuation released formed stands on (anchored.mono right) held.2⟩
  occur s element scope leave writes rule offers formed origin anchored held :=
    ⟨a.occur s element scope leave writes rule offers formed (origin.imp_right (pendingIn_mono fun _ both => both.1))
        (anchored.mono left) held.1,
      b.occur s element scope leave writes rule offers formed (origin.imp_right (pendingIn_mono fun _ both => both.2))
        (anchored.mono right) held.2⟩
  compensate s scope activity trigger leave element at_ resumed origin rolled anchored held :=
    ⟨a.compensate s scope activity trigger leave element at_ resumed
        (origin.imp_right (pendingIn_mono fun _ both => both.1))
        (rolled.imp fun _ => .imp fun _ ⟨same, formed, back⟩ => ⟨same, formed, back.imp_right (rollsBack_mono left)⟩)
        (anchored.mono left) held.1,
      b.compensate s scope activity trigger leave element at_ resumed
        (origin.imp_right (pendingIn_mono fun _ both => both.2))
        (rolled.imp fun _ => .imp fun _ ⟨same, formed, back⟩ => ⟨same, formed, back.imp_right (rollsBack_mono right)⟩)
        (anchored.mono right) held.2⟩
  throwCompensate s occurrence scope activity trigger leave formed begun same unnamed held :=
    ⟨a.throwCompensate s occurrence scope activity trigger leave formed (begun.imp_left (begunFrom_mono left)) same unnamed held.1,
      b.throwCompensate s occurrence scope activity trigger leave formed (begun.imp_left (begunFrom_mono right)) same unnamed held.2⟩
  errorCompensate s level trigger code message decided formed exited held :=
    ⟨a.errorCompensate s level trigger code message decided formed (exited.imp_left (·.mono left)) held.1,
      b.errorCompensate s level trigger code message decided formed (exited.imp_left (·.mono right)) held.2⟩
  raise s raised occurrence formed raises held :=
    ⟨a.raise s raised occurrence formed (raises.imp_left (raisesFrom_mono left)) held.1,
      b.raise s raised occurrence formed (raises.imp_left (raisesFrom_mono right)) held.2⟩
  enterCalled s call variables definition businessKey formed member begun roled activity unowned held :=
    ⟨a.enterCalled s call variables definition businessKey formed member begun roled activity unowned held.1,
      b.enterCalled s call variables definition businessKey formed member begun roled activity unowned held.2⟩

/-- `BodyAlongside` of two properties together. -/
theorem bodyAlongside_both (a : BodyAlongside program A) (b : BodyAlongside program B) :
    BodyAlongside program fun s => A s ∧ B s :=
  { frameAlongside_both a.toFrameAlongside b.toFrameAlongside with
    dequeue := fun s signals formed fewer held =>
      ⟨a.dequeue s signals formed fewer held.1, b.dequeue s signals formed fewer held.2⟩
    unqueue := fun s unit formed held => ⟨a.unqueue s unit formed held.1, b.unqueue s unit formed held.2⟩
    untoken := fun s unit issuer formed held => ⟨a.untoken s unit issuer formed held.1, b.untoken s unit issuer formed held.2⟩
    begin := fun s request role sourceType formed stands admitted roled origin held =>
      ⟨a.begin s request role sourceType formed stands admitted roled (origin.mono fun _ both => ⟨both.1, both.2.1⟩) held.1,
        b.begin s request role sourceType formed stands admitted roled (origin.mono fun _ both => ⟨both.1, both.2.2⟩) held.2⟩
    cancel := fun le s id formed held => ⟨a.cancel le s id formed held.1, b.cancel le s id formed held.2⟩ }

/-- `ClosureAlongside` of two properties together. -/
theorem closureAlongside_both (a : ClosureAlongside program A) (b : ClosureAlongside program B) :
    ClosureAlongside program fun s => A s ∧ B s :=
  { frameAlongside_both a.toFrameAlongside b.toFrameAlongside with
    dequeue := fun s signals formed fewer held =>
      ⟨a.dequeue s signals formed fewer held.1, b.dequeue s signals formed fewer held.2⟩
    unqueue := fun s unit formed held => ⟨a.unqueue s unit formed held.1, b.unqueue s unit formed held.2⟩
    untoken := fun s unit issuer formed held => ⟨a.untoken s unit issuer formed held.1, b.untoken s unit issuer formed held.2⟩
    begin := fun s request role sourceType formed stands admitted roled origin held =>
      ⟨a.begin s request role sourceType formed stands admitted roled (origin.mono fun _ both => ⟨both.1, both.2.1⟩) held.1,
        b.begin s request role sourceType formed stands admitted roled (origin.mono fun _ both => ⟨both.1, both.2.2⟩) held.2⟩
    cancel := fun le s id formed held => ⟨a.cancel le s id formed held.1, b.cancel le s id formed held.2⟩
    journal := fun s unit transition formed held unjournalled started ended =>
      ⟨a.journal s unit transition formed held.1 unjournalled started ended,
        b.journal s unit transition formed held.2 unjournalled started ended⟩
    queueBatch := fun s unit grouped groups formed held =>
      ⟨a.queueBatch s unit grouped groups formed held.1, b.queueBatch s unit grouped groups formed held.2⟩
    unreport := fun s held => ⟨a.unreport s held.1, b.unreport s held.2⟩ }

end Both

/-- The completion pipeline's phases keep two properties beside `WellFormed` together that they keep beside it each. -/
theorem pipelinePhases_both {A B : Program → State → Prop}
    (a : Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ A program s)
    (b : Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ B program s) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ (A program s ∧ B program s) where
  startReserved program s occurrence sourceType holds member unnamed origin :=
    have one := a.startReserved program s occurrence sourceType ⟨holds.1, holds.2.1⟩ member unnamed (origin.mono fun _ held => ⟨held.1, held.2.1⟩)
    have two := b.startReserved program s occurrence sourceType ⟨holds.1, holds.2.2⟩ member unnamed (origin.mono fun _ held => ⟨held.1, held.2.2⟩)
    ⟨one.1, one.2, two.2⟩
  removeOccurrence program le s occurrence holds member free :=
    have one := a.removeOccurrence program le s occurrence ⟨holds.1, holds.2.1⟩ member free
    have two := b.removeOccurrence program le s occurrence ⟨holds.1, holds.2.2⟩ member free
    ⟨⟨one.1.1, one.1.2, two.1.2⟩, one.2⟩
  recordEnd program s key terminal holds :=
    have one := a.recordEnd program s key terminal ⟨holds.1, holds.2.1⟩
    have two := b.recordEnd program s key terminal ⟨holds.1, holds.2.2⟩
    ⟨one.1, one.2, two.2⟩

/-- Moving the issuer keeps a closure's counters relative to its start and the occurrence keys. -/
theorem countersKeyed_reissue {start : State} (_program : Program) (s : State) (unit : UnitKey)
    (held : Laws.State.CountersFrom start s ∧ Keyed s) :
    Laws.State.CountersFrom start { s with issuing := unit, issueNext := 0 } ∧ Keyed { s with issuing := unit, issueNext := 0 } :=
  ⟨held.1.same rfl rfl rfl, held.2⟩

end Kernel.Proofs.Frame
