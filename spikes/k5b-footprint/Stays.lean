module

public import Mixed
import all Mixed
import all Lineage
import all Kernel.State
import all Kernel.State.Wait
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Busy
import all Kernel.State.Variables
import all Kernel.State.Occurrence
import all Kernel.State.Removal
import all Kernel.State.Issue
import all Kernel.State.Key
import all Kernel.Laws.Step
import all Kernel.Laws.Step.Keeps
public import Kernel.Proofs.Cancellation.Registered

/-! # Spike (K5b, repricing): a queued signal stays queued beside any unit

A removal drops queued tokens, never a queued signal: the one writer that takes a signal off the queue is the unit that runs it. So whatever
a unit of one stretch removes, the other stretch's pending signals are still queued after it, under their keys and with what they carry. -/

@[expose] public section

namespace K5bMixed

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency Kernel.Proofs.Frame K5bDue

/-- While `u` runs, every signal of `v` but `u`'s own is queued as it was. A state another unit issues in promises nothing, so the witness a
token's arrival reads may have none. -/
def Stays (u : UnitKey) (v : TreeMap UnitKey Signal compare) (s : State) : Prop :=
  s.issuing = u → ∀ (key : UnitKey) sig, key ≠ u → v[key]? = some sig → s.queuedSignals[key]? = some sig

variable {u : UnitKey} {v : TreeMap UnitKey Signal compare}

theorem Stays.same {s t : State} (held : Stays u v s) (issuing : t.issuing = s.issuing) (signals : t.queuedSignals = s.queuedSignals) : Stays u v t := by
  unfold Stays at held ⊢; rw [issuing, signals]; exact held

variable (u v) (program : Program)

theorem stays_transfers : Transfers [.issuing, .queuedSignals] (Stays u v) := fun _ _ agree held =>
  held.same (agree .issuing (by decide +kernel)) (agree .queuedSignals (by decide +kernel))

theorem leaveScope_signals (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).issuing = s.issuing ∧ (s.leaveScope le scope).queuedSignals = s.queuedSignals :=
  ⟨(leaveScope_issuerKept _ scope).issuing, by unfold State.leaveScope State.clearInside State.recordCancelled; rfl⟩

theorem clearInside_signals (s : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).issuing = s.issuing ∧ (s.clearInside le scope keep).queuedSignals = s.queuedSignals := by
  unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl⟩

theorem reserve_signals (s : State) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole) (continuation : Continuation) (released : Option FlowSource) :
    (s.reserve element scope role continuation released).1.issuing = s.issuing ∧
      (s.reserve element scope role continuation released).1.queuedSignals = s.queuedSignals := by
  simp [State.reserve, State.issueOccurrence, State.issue, State.activate]

theorem begin_signals (s : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (s.beginOccurrence request role sourceType).1.issuing = s.issuing ∧
      (s.beginOccurrence request role sourceType).1.queuedSignals = s.queuedSignals := by
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]

theorem stays_frame : FrameAlongside program (Stays u v) :=
  .derive [.issuing, .queuedSignals] (stays_transfers u v)
    (removeVariable := .given fun s target name _ held =>
      held.same (by simp [State.removeVariable]) (by simp [State.removeVariable]))

theorem stays_stores : StoresAlongside program (Stays u v) :=
  { stays_frame u v program with storeRuns := fun _ _ _ _ _ held _ _ => held }

theorem stays_alongside : Alongside program (Stays u v) :=
  { stays_frame u v program with
    instanceBegin := fun _ _ _ _ _ held => by rw [signal_eq]; exact held
    defer := fun _ _ _ _ _ held => by rw [deferBegins_eq]; exact held
    leaveInstance := fun le s _ scope _ _ _ _ held => held.same (leaveScope_signals s le scope).1 (leaveScope_signals s le scope).2
    runs := fun _ _ _ _ _ held => held }

theorem stays_occurs : OccursAlongside program (Stays u v) where
  reserve s element scope role continuation released _ _ _ _ held :=
    held.same (reserve_signals s element scope role continuation released).1 (reserve_signals s element scope role continuation released).2
  occur _ _ _ _ _ _ _ _ _ _ held := by rw [signal_eq]; exact held
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [signal_eq]; exact held
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [signal_eq]; exact held
  errorCompensate _ _ _ _ _ _ _ _ held := by rw [signal_eq]; exact held
  raise _ _ _ _ _ held := by rw [signal_eq]; exact held
  enterCalled _ _ _ _ _ formed _ _ _ _ _ held := by rw [enterCalled_eq _ _ _ _ _]; exact held

/-- `WellFormed` with it. -/
def StaysHeld (program : Program) (s : State) : Prop := WellFormed program s ∧ Stays u v s

theorem stays_contract : HookContract Registry.hooks Proofs.Step.registeredWrites (StaysHeld u v) :=
  Proofs.Step.registered_contract (Proofs.Cancellation.registeredOps_alongside Proofs.Step.registeredOps_wellFormed (stays_alongside u v)
    (stays_stores u v) (stays_occurs u v)) Proofs.State.stateFacts

theorem Stays.signal {s : State} (held : Stays u v s) (next : Signal) : Stays u v (s.signal next) := by rw [signal_eq]; exact held

theorem stays_cancel {s : State} (formed : WellFormed program s) (held : Stays u v s) (le : Issue → Issue → Bool) (id : OccurrenceId) :
    Stays u v (s.cancelOccurrence le id) :=
  (stays_frame u v program).cancelOccurrence le (fun _ _ _ _ kept => by rw [withoutRecord_eq]; exact kept) (fun _ _ _ kept => kept) formed held

theorem stays_phases : BodyPhases (StaysHeld u v) :=
  have phases := Proofs.Step.bodyPhases
  { clock := fun _ _ atMs holds => ⟨phases.clock _ _ atMs holds.1, holds.2⟩
    offered := fun _ _ count holds => ⟨phases.offered _ _ count holds.1, holds.2⟩
    dequeue := fun _ _ signals holds fewer => ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2⟩
    unqueue := fun _ _ unit issuer holds => ⟨phases.unqueue _ _ unit issuer holds.1, fun same key sig other found => by
      have kept := holds.2 same key sig other found
      show (Std.ExtTreeMap.erase _ unit)[key]? = some sig
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · next equal => exact absurd ((Std.LawfulEqOrd.eq_of_compare equal).symm.trans (issuer.symm.trans same)) other
      · exact kept⟩
    untoken := fun _ _ unit issuer holds => ⟨phases.untoken _ _ unit issuer holds.1, by rw [takeToken_eq]; exact holds.2⟩
    queueWrite := fun _ _ scope writes writer holds => ⟨phases.queueWrite _ _ scope writes writer holds.1, holds.2.signal u v _⟩
    queueRemove := fun _ _ scope names source holds => ⟨phases.queueRemove _ _ scope names source holds.1, holds.2.signal u v _⟩
    queueRelease := fun _ _ occurrence holds => ⟨phases.queueRelease _ _ occurrence holds.1, holds.2.signal u v _⟩
    takeHeld := fun _ _ id holds => ⟨phases.takeHeld _ _ id holds.1, by rw [takeHeld_def, dropHeld_eq]; exact holds.2⟩
    holdWrites := fun _ _ id writes holds => ⟨phases.holdWrites _ _ id writes holds.1, by rw [holdWrites_eq]; exact holds.2⟩
    recordActivation := fun _ _ occurrence holds => ⟨phases.recordActivation _ _ occurrence holds.1, by rw [recordActivation_eq]; exact holds.2⟩
    fireUntimed := fun _ _ key fired holds => phases.fireUntimed _ _ key fired holds.1
    ownsListed := fun _ _ id holds => phases.ownsListed _ _ id holds.1
    endRecorded := fun _ _ status failure holds => phases.endRecorded _ _ status failure holds.1
    admittedSignal := fun _ _ unit request holds => phases.admittedSignal _ _ unit request holds.1
    admittedToken := fun _ _ request popped holds => phases.admittedToken _ _ request popped holds.1
    completeQueued := fun _ _ id leave writes rule holds => phases.completeQueued _ _ id leave writes rule holds.1
    resumable := fun _ _ scope activity trigger leave resume unit holds => phases.resumable _ _ scope activity trigger leave resume unit holds.1
    raisable := fun _ _ raised origin unit holds => phases.raisable _ _ raised origin unit holds.1
    housed := fun _ _ occurrence holds => phases.housed _ _ occurrence holds.1
    issued := fun _ _ occurrence holds => phases.issued _ _ occurrence holds.1
    keyed := fun _ _ holds => phases.keyed _ _ holds.1
    issuer := fun _ _ holds => phases.issuer _ _ holds.1
    bodied := fun _ _ occurrence holds => phases.bodied _ _ occurrence holds.1
    newest := fun _ _ request role sourceType holds => phases.newest _ _ request role sourceType holds.1
    unrun := fun _ _ request role sourceType holds => phases.unrun _ _ request role sourceType holds.1
    unowned := fun _ _ request role sourceType holds => phases.unowned _ _ request role sourceType holds.1
    parkedBegun := fun _ _ waiting occurrence holds => phases.parkedBegun _ _ waiting occurrence holds.1
    endInstance := fun _ le s status failure holds recorded => ⟨phases.endInstance _ le _ status failure holds.1 recorded, by
      rw [endInstance_eq]
      exact holds.2.same (clearInside_signals s le State.root []).1 (clearInside_signals s le State.root []).2⟩
    begin := fun _ s request role sourceType holds stands admitted roled bodied assigned origin =>
      have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned (origin.mono fun _ held => held.1)
      ⟨⟨begun.1, holds.2.same (begin_signals s request role sourceType).1 (begin_signals s request role sourceType).2⟩, begun.2⟩
    reserve := fun _ s element scope holds stands pending popped =>
      have reserved := phases.reserve _ _ element scope holds.1 stands (pending.imp fun _ => And.imp_left And.left)
        (popped.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ queued => queued.imp fun _ held => held.1)
      ⟨⟨reserved.1, holds.2.same (reserve_signals s element scope _ _ _).1 (reserve_signals s element scope _ _ _).2⟩, reserved.2⟩
    cancel := fun program le _ id holds popped =>
      ⟨phases.cancel _ le _ id holds.1 (popped.imp fun _ held => held.1), stays_cancel u v program holds.1 holds.2 le id⟩ }

theorem stays_pipelinePhases (pipeline : PipelinePhases WellFormed) : PipelinePhases (StaysHeld u v) where
  startReserved _ s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : Stays u v (s.startReserved occurrence sourceType).1 := by
      refine holds.2.same ?_ ?_ <;> (simp only [State.startReserved, State.recordStart]; split <;> simp)
    rw [closeOwnItems_def]
    exact started
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (stays_frame u v _).removeOccurrence le (fun _ _ _ _ kept => by rw [withoutRecord_eq]; exact kept) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by rw [recordEnd_eq]; exact holds.2⟩

theorem stays_complete : PipelineKeeps Registry.hooks (StaysHeld u v) :=
  complete_keeps (stays_contract u v) (stays_phases u v) (stays_pipelinePhases u v Proofs.Step.pipelinePhases) Proofs.State.stateFacts

/-! ## The unit's end -/

theorem foldl_insert_other {β : Type} (key : Nat → UnitKey) {other : UnitKey} : ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare),
    (∀ entry ∈ batch, other ≠ key entry.2) → (batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m)[other]? = m[other]?
  | [], _, _ => rfl
  | (entry, index) :: rest, m, apart => by
    rw [List.foldl_cons, foldl_insert_other key rest _ fun e inside => apart e (List.mem_cons_of_mem _ inside), Std.ExtTreeMap.getElem?_insert]
    split
    · next equal => exact absurd (Std.LawfulEqOrd.eq_of_compare equal).symm (apart _ (List.mem_cons_self ..))
    · rfl

variable {u v program}

/-- **A queued signal stays queued**, with what it carries, beside any unit: `key` hangs below no unit about to run (`Mixed.rooted`), and a
group root's key is no queued one (`GroupsFresh`). -/
theorem Mixed.keeps {ctx : Ctx} {unit : UnitKey} {s t : State} (mixed : Mixed ctx s) (step : MixedStep Registry.hooks ctx unit s t)
    {key : UnitKey} {sig : Signal} (other : key ≠ unit) (queued : s.queuedSignals[key]? = some sig) : t.queuedSignals[key]? = some sig := by
  obtain ⟨unrun, unseeded⟩ := mixedStep_fresh step
  have framing := Proofs.Step.registered_framing
  have facts := Proofs.State.stateFacts
  have formed := framing.phases.enterUnit _ _ _ mixed.placed.1 unrun unseeded mixed.between
  have framed : Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program { s with issuing := unit, issueNext := 0 } :=
    ⟨formed, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  have entered : StaysHeld unit s.queuedSignals ctx.program { s with issuing := unit, issueNext := 0 } := ⟨formed, fun _ _ _ _ found => found⟩
  obtain ⟨mid, cause, element, owner, ⟨held, framedMid⟩, concluded⟩ :
      ∃ mid cause element owner, (StaysHeld unit s.queuedSignals ctx.program mid ∧ Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program mid) ∧
        conclude Registry.hooks ctx unit cause element owner mid = .ok t := by
    cases step with
    | fired step => exact fireStep_concludes (stays_contract _ _) (stays_phases _ _) (stays_complete _ _) (framing.contract _) (framing.body _) (framing.pipeline _) facts entered framed step
    | token queued ran =>
      exact token_concludes (p := calm s) (q := calm { s with issuing := unit, issueNext := 0 }) (stays_contract _ _) (stays_phases _ _) (stays_complete _ _) (framing.contract _) (framing.body _) (framing.pipeline _) facts entered framed
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
        ⟨calmed (P := WellFormed ctx.program) (fun _ unit held => unqueue_wellFormed held unit) _ mixed.placed.1,
          fun same => absurd (same.symm.trans mixed.between.seeded) unseeded⟩
        ⟨calmed (P := WellFormed ctx.program) (fun _ unit held => unqueue_wellFormed held unit) _ formed, ⟨rfl, rfl⟩,
          ⟨fun _ _ => id, fun _ _ found => by simp at found, fun _ => id⟩, (IdleReported.refl _).of_base rfl rfl rfl rfl, .refl _⟩ queued ran
  obtain ⟨folded, written, grouped, ⟨fold, writing, ⟨_, grouping⟩, rfl⟩⟩ := conclude_ok concluded
  have foldKept := notified_keeps (fun _ _ _ kept ran => (stays_contract unit s.queuedSignals).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((stays_contract unit s.queuedSignals).processListen _ _ _ _ _ kept ran).1) held fold
  obtain ⟨based, ⟨transitions, issuer⟩, -⟩ := notified_keeps (P := Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program)
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have fresh : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  have journalled := framing.phases.journal _ folded unit (folded.draft.transition cause element owner) based (getElem?_of_contains fresh) (by simp) (by simp)
  have kept := writing.keeps (P := StaysHeld unit s.queuedSignals ctx.program) (fun _ wrote => (stays_contract unit s.queuedSignals).written _ _ _ _ ⟨journalled, foldKept.2⟩ wrote)
    fun _ _ kept => (stays_phases unit s.queuedSignals).queueRelease _ _ _ kept
  have issuing : written.issuing = unit := (framing.written journalled writing).2.1.2.trans issuer
  have there := kept.2 issuing key sig other queued
  show (written.queueBatch unit grouped).queuedSignals[key]? = some sig
  rw [queueBatch_grouped_eq]
  refine (foldl_insert_other (batchKey unit grouped) _ _ fun entry _ same => ?_).trans there
  have inside : key ∈ written.queuedSignals := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl)
  cases found : grouped entry.2 with
  | none =>
    rw [batchKey_none found] at same
    have ran := mixed.rooted.signals key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [queued]; rfl)) unit _ same
    exact ran.elim (fun inside => by rw [unrun] at inside; cases inside) unseeded
  | some root =>
    rw [batchKey_some found] at same
    exact grouping.fresh.1 _ _ found (same ▸ inside)

end K5bMixed
