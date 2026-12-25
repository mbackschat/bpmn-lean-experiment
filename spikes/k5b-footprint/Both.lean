module

public import Kernel.Proofs.Compensation.Registered
public import Kernel.Proofs.Concurrency.Schedules

/-! Scratch (K5b, checkpoint, second part): two properties carried beside `WellFormed` are carried as one. A hook's premise may need several of them at
once, as a throw's does: whose records it takes, that it sees them, and what the runs already own. -/

@[expose] public section

namespace K5bBoth

open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed)

variable {program : Program} {one two : State → Prop}

def Both (one two : State → Prop) (s : State) : Prop := one s ∧ two s

theorem fst {s : State} (held : WellFormed program s ∧ Both one two s) : WellFormed program s ∧ one s := ⟨held.1, held.2.1⟩
theorem snd {s : State} (held : WellFormed program s ∧ Both one two s) : WellFormed program s ∧ two s := ⟨held.1, held.2.2⟩

theorem pending_mono {inv weaker : State → Prop} {element : ElementId} (pending : Laws.Step.PendingIn inv element) (implies : ∀ t, inv t → weaker t) :
    Laws.Step.PendingIn weaker element :=
  have ⟨held, holds, waits⟩ := pending
  ⟨held, implies _ holds, waits⟩

theorem FrameAlongside.both (a : FrameAlongside program one) (b : FrameAlongside program two) : FrameAlongside program (Both one two) where
  frame s t moved held := ⟨a.frame s t moved held.1, b.frame s t moved held.2⟩
  emit s o flows source formed stands continues leaves held :=
    ⟨a.emit s o flows source formed stands continues (leaves.mono fun _ => fst) held.1, b.emit s o flows source formed stands continues (leaves.mono fun _ => snd) held.2⟩
  complete s id leave writes rule source held :=
    ⟨a.complete s id leave writes rule (source.mono fun _ h => h.1) held.1, b.complete s id leave writes rule (source.mono fun _ h => h.2) held.2⟩
  park s waiting formed arrives held := ⟨a.park s waiting formed arrives held.1, b.park s waiting formed arrives held.2⟩
  raise s raised origin formed calm placed held :=
    ⟨a.raise s raised origin formed calm (placed.mono fun _ => fst) held.1, b.raise s raised origin formed calm (placed.mono fun _ => snd) held.2⟩
  signalBegin s request formed fits anchored held :=
    ⟨a.signalBegin s request formed fits (anchored.mono fun _ => fst) held.1, b.signalBegin s request formed fits (anchored.mono fun _ => snd) held.2⟩
  enterScope s element parent locals owner formed stands anchored source framed held :=
    ⟨a.enterScope s element parent locals owner formed stands (anchored.mono fun _ => fst) source framed held.1,
      b.enterScope s element parent locals owner formed stands (anchored.mono fun _ => snd) source framed held.2⟩
  reserve s element scope formed stands pending popped held :=
    ⟨a.reserve s element scope formed stands (pending_mono pending fun _ h => h.1)
        (have ⟨l, w, r, o, p⟩ := popped; ⟨l, w, r, o, p.imp fun _ => fst⟩) held.1,
      b.reserve s element scope formed stands (pending_mono pending fun _ h => h.2)
        (have ⟨l, w, r, o, p⟩ := popped; ⟨l, w, r, o, p.imp fun _ => snd⟩) held.2⟩
  leaveScope le s scope formed stands owned held := ⟨a.leaveScope le s scope formed stands owned held.1, b.leaveScope le s scope formed stands owned held.2⟩
  clearInside le s scope keep formed stands apart held :=
    ⟨a.clearInside le s scope keep formed stands apart held.1, b.clearInside le s scope keep formed stands apart held.2⟩
  disarm s host formed held := ⟨a.disarm s host formed held.1, b.disarm s host formed held.2⟩
  setVariable s target name value formed held := ⟨a.setVariable s target name value formed held.1, b.setVariable s target name value formed held.2⟩
  removeVariable s target name formed held := ⟨a.removeVariable s target name formed held.1, b.removeVariable s target name formed held.2⟩

theorem Alongside.both (a : Alongside program one) (b : Alongside program two) : Alongside program (Both one two) :=
  { FrameAlongside.both a.toFrameAlongside b.toFrameAlongside with
    instanceBegin := fun s request formed begins anchored held =>
      ⟨a.instanceBegin s request formed begins (anchored.mono fun _ => fst) held.1, b.instanceBegin s request formed begins (anchored.mono fun _ => snd) held.2⟩
    defer := fun s requests formed begins anchored held =>
      ⟨a.defer s requests formed begins (fun r inside => (anchored r inside).mono fun _ => fst) held.1,
        b.defer s requests formed begins (fun r inside => (anchored r inside).mono fun _ => snd) held.2⟩
    leaveInstance := fun le s run scope formed member active stands held =>
      ⟨a.leaveInstance le s run scope formed member active stands held.1, b.leaveInstance le s run scope formed member active stands held.2⟩
    runs := fun s runs marks formed anchored held =>
      ⟨a.runs s runs marks formed (fun r inside => (anchored r inside).mono fun _ => fst) held.1,
        b.runs s runs marks formed (fun r inside => (anchored r inside).mono fun _ => snd) held.2⟩ }

theorem OccursAlongside.both (a : OccursAlongside program one) (b : OccursAlongside program two) : OccursAlongside program (Both one two) where
  reserve s element scope role continuation released formed stands admitted anchored held :=
    ⟨a.reserve s element scope role continuation released formed stands admitted (anchored.mono fun _ => fst) held.1,
      b.reserve s element scope role continuation released formed stands admitted (anchored.mono fun _ => snd) held.2⟩
  occur s element scope leave writes rule offers formed source anchored held :=
    ⟨a.occur s element scope leave writes rule offers formed (source.imp_right (pending_mono · fun _ h => h.1)) (anchored.mono fun _ => fst) held.1,
      b.occur s element scope leave writes rule offers formed (source.imp_right (pending_mono · fun _ h => h.2)) (anchored.mono fun _ => snd) held.2⟩
  compensate s scope activity trigger leave element at_ resumed source cleared anchored held :=
    ⟨a.compensate s scope activity trigger leave element at_ resumed (source.imp_right (pending_mono · fun _ h => h.1))
        (have ⟨t, le, same, formed, stands, back⟩ := cleared; ⟨t, le, same, formed, stands, back.imp fun _ => fst⟩) (anchored.mono fun _ => fst) held.1,
      b.compensate s scope activity trigger leave element at_ resumed (source.imp_right (pending_mono · fun _ h => h.2))
        (have ⟨t, le, same, formed, stands, back⟩ := cleared; ⟨t, le, same, formed, stands, back.imp fun _ => snd⟩) (anchored.mono fun _ => snd) held.2⟩
  throwCompensate s o scope activity trigger leave formed begun named flows held :=
    ⟨a.throwCompensate s o scope activity trigger leave formed ⟨Laws.State.BegunFrom.imp (fun _ => fst) begun.1, begun.2⟩ named flows held.1,
      b.throwCompensate s o scope activity trigger leave formed ⟨Laws.State.BegunFrom.imp (fun _ => snd) begun.1, begun.2⟩ named flows held.2⟩
  errorCompensate s level trigger code message decided formed exits held :=
    ⟨a.errorCompensate s level trigger code message decided formed ⟨exits.1.mono fun _ => fst, exits.2⟩ held.1,
      b.errorCompensate s level trigger code message decided formed ⟨exits.1.mono fun _ => snd, exits.2⟩ held.2⟩
  raise s raised o formed from_ held :=
    ⟨a.raise s raised o formed ⟨Laws.State.RaisesFrom.imp (fun _ => fst) from_.1, from_.2⟩ held.1, b.raise s raised o formed ⟨Laws.State.RaisesFrom.imp (fun _ => snd) from_.1, from_.2⟩ held.2⟩
  enterCalled s call variables definition key formed member begun role binds owns held :=
    ⟨a.enterCalled s call variables definition key formed member begun role binds owns held.1,
      b.enterCalled s call variables definition key formed member begun role binds owns held.2⟩

theorem StepAlongside.both (a : StepAlongside program one) (b : StepAlongside program two) : StepAlongside program (Both one two) :=
  { FrameAlongside.both a.toFrameAlongside b.toFrameAlongside with
    dequeue := fun s signals formed sub held => ⟨a.dequeue s signals formed sub held.1, b.dequeue s signals formed sub held.2⟩
    unqueue := fun s unit formed held => ⟨a.unqueue s unit formed held.1, b.unqueue s unit formed held.2⟩
    untoken := fun s unit issues formed held => ⟨a.untoken s unit issues formed held.1, b.untoken s unit issues formed held.2⟩
    begin := fun s request role type formed stands admitted named origin held =>
      ⟨a.begin s request role type formed stands admitted named (origin.mono fun _ => fst) held.1,
        b.begin s request role type formed stands admitted named (origin.mono fun _ => snd) held.2⟩
    cancel := fun le s id formed held => ⟨a.cancel le s id formed held.1, b.cancel le s id formed held.2⟩
    journal := fun s unit transition formed held free started ended =>
      ⟨a.journal s unit transition formed held.1 free started ended, b.journal s unit transition formed held.2 free started ended⟩
    queueBatch := fun s unit grouped roots formed held => ⟨a.queueBatch s unit grouped roots formed held.1, b.queueBatch s unit grouped roots formed held.2⟩
    unreport := fun s held => ⟨a.unreport s held.1, b.unreport s held.2⟩
    runOrder := fun start s log formed held counted batches keys after made =>
      ⟨a.runOrder start s log formed held.1 counted batches keys after made, b.runOrder start s log formed held.2 counted batches keys after made⟩ }

end K5bBoth
