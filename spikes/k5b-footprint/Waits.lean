module

public import Kernel.Proofs.Compensation.Registered
public import Kernel.Proofs.Concurrency.Absence

/-! # Spike (K5b, stage two): a handler waits for the ones it depends on, under every schedule

The reverse wait of one Compensation run. `Waits`: no handler a run has begun depends on a record the run still holds, pending or running. It
holds of every state the closure relation reaches, whichever enabled unit runs at each step, and beside `RegisteredFormed`. -/

@[expose] public section

namespace K5bWaits

open Kernel Kernel.Proofs.Frame Kernel.Proofs.Compensation
open Kernel.Laws.State (WellFormed)
open Kernel.Laws.Compensation (BeginsEach FirstOf Keyed withStarted claimed)

/-- No handler `run` has begun depends on a record `run` still holds. -/
def InOrder (precedes : Compensable → Compensable → Prop) (run : CompensationRun) : Prop :=
  ∀ record ∈ run.running.values, ∀ other ∈ claimed run, ¬ precedes record other

/-- So does every run of `s`. -/
def Waits (precedes : Compensable → Compensable → Prop) (s : State) : Prop := ∀ run ∈ s.slots.compensation.runs, InOrder precedes run

variable {precedes : Compensable → Compensable → Prop}

theorem InOrder.fewer {run next : CompensationRun} (held : InOrder precedes run) (pending : ∀ r ∈ next.pending.values, r ∈ run.pending.values)
    (running : ∀ r ∈ next.running.values, r ∈ run.running.values) : InOrder precedes next := fun record begun other holds =>
  held record (running record begun) other (by
    rcases List.mem_append.mp holds with waits | runs
    · exact List.mem_append_left _ (pending other waits)
    · exact List.mem_append_right _ (running other runs))

theorem Waits.sub {s t : State} (held : Waits precedes s) (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) :
    Waits precedes t := fun run inside => held run (runs run inside)

theorem Waits.same {s t : State} (held : Waits precedes s) (runs : t.slots.compensation.runs = s.slots.compensation.runs) :
    Waits precedes t := held.sub fun _ inside => runs ▸ inside

theorem Waits.signal {s : State} (held : Waits precedes s) (signal : Signal) : Waits precedes (s.signal signal) := by
  rw [Laws.State.signal_eq]; exact held.same rfl

theorem Waits.store {s : State} (held : Waits precedes s) {run : CompensationRun} (own : InOrder precedes run) : Waits precedes (s.storeRun run) :=
  fun other inside => by
    rw [Laws.State.storeRun_eq] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact held other old
    · exact own

theorem Waits.start {s : State} (held : Waits precedes s) {run : CompensationRun} (own : InOrder precedes run) : Waits precedes (s.startRun run) :=
  fun other inside => by
    rw [Laws.State.startRun_eq] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact held other old
    · exact own

theorem inOrder_unbegun {run : CompensationRun} (none_ : run.running = ∅) : InOrder precedes run := fun record begun => by
  rw [none_, Laws.State.Keyed.empty_values] at begun; cases begun

theorem Waits.erase {s : State} (held : Waits precedes s) (key : RunKey) : Waits precedes (s.eraseRun key) := by
  rw [Laws.State.eraseRun_eq]
  refine held.sub fun run inside => ?_
  rw [Laws.State.runs_eq, Laws.State.removeRun_runMap] at inside
  exact (Laws.State.mem_runList_erase.mp inside).1

theorem Waits.unhold {s : State} (held : Waits precedes s) (owner : CompensationRun) (context : ScopeOccurrenceId) :
    Waits precedes (s.unholdRun owner.key context) := by
  rw [unholdRun_stored, unhold_mapped]
  intro run inside
  rw [mapped_runs s (unhold_trims owner context)] at inside
  obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
  refine (held source member).fewer (fun r waits => by rw [(unhold_trims owner context).samePending source] at waits; exact waits) fun r runs => ?_
  obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp runs
  exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, (unhold_trims owner context).shrinks source k r found⟩

theorem Waits.left {s : State} (held : Waits precedes s) (le : Issue → Issue → Bool) (context : ScopeOccurrenceId) :
    Waits precedes (s.leaveScope le context) := held.sub fun _ inside => (left_runs s context).subset inside

theorem withStarted_values : ∀ {started : List (ScopeOccurrenceId × Compensable)} {running : TreeMap ScopeOccurrenceId Compensable compare}
    {record : Compensable}, record ∈ (withStarted running started).values → record ∈ running.values ∨ record ∈ started.map (·.2)
  | [], _, _, inside => .inl inside
  | entry :: rest, running, record, inside => by
    rcases withStarted_values (started := rest) (running := running.insert entry.1 entry.2) inside with old | later
    · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp old
      rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; exact .inr (by simp)
      · exact .inl (Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩)
    · exact .inr (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ later)

/-! ## The hooks that begin handlers -/

theorem beginsEach_waits {begin : State → Compensable → Except Failure (State × ScopeOccurrenceId)}
    (keeps : ∀ s r t c, Waits precedes s → begin s r = .ok (t, c) → Waits precedes t) {s t : State}
    {started : List (ScopeOccurrenceId × Compensable)} (chain : BeginsEach begin s started t) (held : Waits precedes s) : Waits precedes t := by
  induction chain with
  | nil => exact held
  | cons ran _ later => exact later (keeps _ _ _ _ held ran)

theorem runs_wait {ctx : Ctx} (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other) : ∀ fuel,
    (∀ scope trigger s t, Waits precedes s → Feature.Compensation.advance ctx scope trigger s fuel = .ok t → Waits precedes t) ∧
    (∀ context owner s t, Waits precedes s → Feature.Compensation.release ctx context owner s fuel = .ok t → Waits precedes t) ∧
    (∀ trigger scope s record t context, Waits precedes s → Feature.Compensation.beginHandler ctx trigger scope s record fuel = .ok (t, context) →
      Waits precedes t)
  | 0 => ⟨fun _ _ _ _ _ ran => (by obtain ⟨_, _, none_, _⟩ := Laws.Compensation.advance_spec ran; cases none_),
      fun _ _ _ _ _ ran => (by obtain ⟨_, none_, _⟩ := Laws.Compensation.release_spec ran; cases none_),
      fun _ _ _ _ _ _ _ ran => (by obtain ⟨_, _, _, _, none_, _⟩ := Laws.Compensation.beginHandler_spec ran; cases none_)⟩
  | fuel + 1 => by
    obtain ⟨advances, releases, begins⟩ := runs_wait orders fuel
    refine ⟨fun scope trigger s t held ran => ?_, fun context owner s t held ran => ?_, fun trigger scope s record t context held ran => ?_⟩
    · obtain ⟨less, run, same, first, rest⟩ := Laws.Compensation.advance_spec ran
      cases same
      rcases rest with ⟨-, -, dropped, ended, rfl, rfl, plain, complete, occur, group, raise⟩ | ⟨started, begun, -, perm, -, -, chain, rfl⟩
      · have over : Waits precedes (run.leave.elim (s.eraseRun { scope, trigger }) fun occurrence => (s.eraseRun { scope, trigger }).signal (.cancel occurrence)) := by
          cases run.leave with
          | none => exact held.erase _
          | some _ => exact (held.erase _).signal _
        rcases onEnd : run.onEnd with (_ | (⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | ⟨code, message, decided⟩)) | _
        · rw [plain onEnd]; exact over
        · rw [complete _ _ onEnd]; exact over.signal _
        · rw [occur _ _ _ onEnd]; exact over.signal _
        · obtain ⟨_, _, rfl⟩ := raise _ _ _ onEnd; exact over.signal _
        · obtain ⟨owner, _, released⟩ := group onEnd
          exact releases _ _ _ _ over released
      · have open_ := beginsEach_waits (fun _ _ _ _ held ran => begins _ _ _ _ _ _ held ran) chain held
        rw [Laws.Compensation.marked_eq] at perm ⊢
        have own := held run first.mem
        have signals : ∀ (marks : List Issue) (f : Issue → Signal) (u : State), Waits precedes u →
            Waits precedes (marks.foldl (fun current completion => current.signal (f completion)) u) := by
          intro marks f
          induction marks with
          | nil => exact fun _ held => held
          | cons mark rest ih => exact fun u held => ih _ (held.signal _)
        refine signals _ _ _ (open_.store fun record running other holds => ?_)
        have claimedIn : other ∈ run.pending.values ++ run.running.values := by
          rcases List.mem_append.mp holds with waits | runs
          · rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_filter_val, ← Laws.State.Keyed.values_eq, List.mem_filter] at waits
            exact List.mem_append_left _ waits.1
          · rcases withStarted_values runs with old | now
            · exact List.mem_append_right _ old
            · exact List.mem_append_left _ (List.mem_filter.mp (perm.mem_iff.mp now)).1
        rcases withStarted_values running with old | now
        · exact own record old other claimedIn
        · have startable := (List.mem_filter.mp (perm.mem_iff.mp now)).2
          unfold Laws.Compensation.startable at startable
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', List.any_eq_false] at startable
          exact fun depends => startable.2 other claimedIn ((orders record other).mpr depends)
    · obtain ⟨less, same, ⟨-, rfl⟩ | advanced⟩ := Laws.Compensation.release_spec ran
      · rw [Laws.Compensation.holdEnd_eq]; exact (held.left _ _).signal _
      · cases same
        exact advances _ _ _ _ ((held.left _ _).unhold _ _) advanced
    · obtain ⟨less, entered, began, facts, same, rfl, rest⟩ := Laws.Compensation.beginHandler_spec ran
      cases same
      have written : ∀ (u : State), Waits precedes u → Waits precedes (u.recordWrites facts) := fun u held => by
        rw [Laws.State.recordWrites_eq]; exact held.same rfl
      refine written _ ?_
      rcases rest with ⟨-, enters, advanced⟩ | ⟨handler, element, priority, -, -, -, enters, rfl⟩
      · have in_ : Waits precedes entered := by
          rw [Laws.State.enterScope_eq] at enters; cases enters; exact held.same rfl
        exact advances _ _ _ _ (in_.store (inOrder_unbegun rfl)) advanced
      · have in_ : Waits precedes entered := by
          rw [Laws.State.enterScope_eq] at enters; cases enters; exact held.same rfl
        have retained : Waits precedes (entered.retain [] (Feature.Compensation.begunChildren record context)) := by
          rw [Laws.State.retain_eq]; exact in_.same rfl
        split
        · exact retained.same (by rw [(Laws.State.openHandlerJob_shape _ _ _ _ _).2])
        · exact retained.signal _

/-! ## Beside `WellFormed`, through every phase of a step -/

/-- The dependency the kernel reads, of `program`. -/
abbrev depends (program : Program) : Compensable → Compensable → Prop := DependsIn Registry.hooks footprintReads footprintWrites program

/-- The property carried beside `WellFormed`. -/
abbrev Ordered (program : Program) (s : State) : Prop := Waits (depends program) s

variable {program : Program}

theorem ordered_transfers : Transfers [.compensation] (Ordered program) := fun _ _ agree kept =>
  kept.same (congrArg (·.runs) (agree .compensation (by decide +kernel)))

theorem ordered_frame (program : Program) : FrameAlongside program (Ordered program) :=
  .derive [.compensation] ordered_transfers
    (raise := .given fun _ _ _ _ _ _ kept => kept.signal _)
    (leaveScope := .given fun le s scope _ _ _ kept => kept.left le scope)
    (clearInside := .given fun le s scope keep _ _ _ kept => kept.sub fun _ inside => by
      rw [Laws.State.clearInside_runs] at inside; exact (List.mem_filter.mp inside).1)

theorem ordered_alongside (program : Program) : Alongside program (Ordered program) :=
  { ordered_frame program with
    instanceBegin := fun _ _ _ _ _ kept => kept.signal _
    defer := fun _ _ _ _ _ kept => by rw [Laws.State.deferBegins_eq]; exact kept.same rfl
    leaveInstance := fun le s _ scope _ _ _ _ kept => kept.left le scope
    runs := fun _ _ _ _ _ kept => kept.same rfl }

theorem ordered_occurs (program : Program) : OccursAlongside program (Ordered program) where
  reserve s element scope role continuation released _ _ _ _ kept :=
    kept.same (by rw [(Laws.State.reserve_reserves s element scope role continuation released).slots])
  occur _ _ _ _ _ _ _ _ _ _ kept := kept.signal _
  compensate _ _ _ _ _ _ _ _ _ _ _ kept := kept.signal _
  throwCompensate _ _ _ _ _ _ _ _ _ _ kept := kept.signal _
  errorCompensate _ _ _ _ _ _ _ _ kept := kept.signal _
  raise _ _ _ _ _ kept := kept.signal _
  enterCalled _ _ _ _ _ _ _ _ _ _ _ kept := by rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact kept.same rfl

/-- A commit's renaming moves no dependency: it reads subjects, closures, ranks and names, which a renaming keeps. -/
theorem depends_blind (r : Issue → Issue) (record other : Compensable) :
    depends program record other ↔ depends program (renameCompensable r record) (renameCompensable r other) := by
  unfold depends DependsIn Depends Laws.Compensation.Precedes Laws.Compensation.CompletedBefore
  simp only [Laws.State.renameCompensable_eq]

theorem InOrder.renamed (r : Issue → Issue) {run : CompensationRun} (own : InOrder (depends program) run) :
    InOrder (depends program) (Laws.State.renamedRun r run) := by
  intro record begun other holds
  obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp begun
  obtain ⟨_, x, xFound, -, rfl⟩ := Laws.State.renamedRun_running found
  have named : ∃ y ∈ claimed run, renameCompensable r y = other := by
    rcases List.mem_append.mp holds with waits | runs
    · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp waits
      obtain ⟨_, y, yFound, -, same⟩ := Laws.State.renamedRun_pending found
      exact ⟨y, List.mem_append_left _ (Laws.State.Keyed.mem_values_iff.mpr ⟨_, yFound⟩), same⟩
    · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp runs
      obtain ⟨_, y, yFound, -, same⟩ := Laws.State.renamedRun_running found
      exact ⟨y, List.mem_append_right _ (Laws.State.Keyed.mem_values_iff.mpr ⟨_, yFound⟩), same⟩
  obtain ⟨y, yIn, rfl⟩ := named
  exact fun held => own x (Laws.State.Keyed.mem_values_iff.mpr ⟨_, xFound⟩) y yIn ((depends_blind r x y).mpr held)

theorem ordered_step (program : Program) : StepAlongside program (Ordered program) where
  toFrameAlongside := ordered_frame program
  journal _ _ _ _ kept _ _ _ := kept.same rfl
  unreport _ kept := kept.same rfl
  queueBatch s unit grouped _ _ kept := kept.same (by rw [Laws.State.queueBatch_grouped_eq])
  dequeue _ _ _ _ kept := kept.same rfl
  unqueue _ _ _ kept := kept.same rfl
  untoken _ _ _ _ kept := by rw [Laws.State.takeToken_eq]; exact kept.same rfl
  begin s request role sourceType formed _ _ _ _ kept :=
    kept.same (by rw [(Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType).slots])
  cancel le _ _ formed kept := (ordered_frame program).cancelOccurrence le
    (fun _ _ _ _ kept => kept.same (by rw [Laws.State.withoutRecord_eq])) (fun _ _ _ kept => kept.same rfl) formed kept
  runOrder start s log formed kept counted batches _ after made := by
    have ran := Laws.Step.orderJournal_spec formed counted batches made
    intro run inside
    obtain ⟨old, was, rfl⟩ := Laws.Step.compact_runs_of ran (Laws.Step.ordered_moved formed counted batches) inside
    exact InOrder.renamed _ (kept old was)

/-- `WellFormed` with the order beside it. -/
def Held (program : Program) (s : State) : Prop := WellFormed program s ∧ Ordered program s

theorem ordered_compensationKeeps (wf : Proofs.Step.CompensationKeeps WellFormed) : Proofs.Step.CompensationKeeps Held :=
  have orders := fun ctx => precedes_dependsIn Registry.hooks ctx
  have released : ∀ ctx occurrence state after, Held ctx.program state →
      Feature.Compensation.handlerCompleted ctx occurrence state = .ok after → Ordered ctx.program after := fun ctx occurrence state after holds ran => by
    obtain ⟨_, _, ran⟩ := Laws.Compensation.handlerCompleted_spec ran
    exact (runs_wait (orders ctx) _).2.1 _ _ _ _ holds.2 ran
  { completed := fun ctx occurrence state after holds member ran => by
      obtain ⟨kept, frame⟩ := wf.completed ctx occurrence state after holds.1 member ran
      refine ⟨⟨kept, ?_⟩, frame⟩
      have keeps : ∀ (u : State) (inner : List Issue) (added : List Compensable), Ordered ctx.program u → Ordered ctx.program (u.retain inner added) :=
        fun u inner added held => by rw [Laws.State.retain_eq]; exact held.same rfl
      rcases Laws.Compensation.completed_spec holds.1.retainedIn ran with
        ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩⟩⟩
      · exact holds.2
      · exact keeps _ _ _ holds.2
      · exact keeps _ _ _ (by rw [Laws.State.issuePosition_eq]; exact holds.2.same rfl)
    dropWithin := fun ctx scope state holds => by
      obtain ⟨kept, steady⟩ := wf.dropWithin ctx scope state holds.1
      refine ⟨⟨kept, ?_⟩, steady⟩
      rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq, Laws.State.dropScopes_eq]
      exact holds.2.sub fun _ inside =>
        (Laws.State.mem_filter_scope (p := fun at_ => !(state.inside scope).contains at_).mp inside).1
    compensate := fun ctx scope activity trigger leave resume state after holds stands resumable pending exits popped ran =>
      ⟨wf.compensate ctx scope activity trigger leave resume state after holds.1 stands resumable
        (fun element at_ resumed named => (pending element at_ resumed named).imp fun _ held => ⟨held.1.1, held.2⟩) exits
        (have ⟨queue, unit, queueHolds, rest⟩ := popped; ⟨queue, unit, queueHolds.1, rest⟩) ran, by
        obtain ⟨_, _, advanced⟩ := Laws.Compensation.compensate_spec holds.1.retainedIn ran
        exact (runs_wait (orders ctx) _).1 _ _ _ _ (holds.2.start (inOrder_unbegun rfl)) advanced⟩
    handlerCompleted := fun ctx occurrence state after holds stands ran =>
      ⟨wf.handlerCompleted ctx occurrence state after holds.1 stands ran, released _ _ _ _ holds ran⟩
    ready := fun ctx scope trigger ordinal state after holds stands popped ran => by
      obtain ⟨queue, unit, queueHolds, rest⟩ := popped
      refine ⟨wf.ready ctx scope trigger ordinal state after holds.1 stands ⟨queue, unit, queueHolds.1, rest⟩ ran, ?_⟩
      rcases Laws.Compensation.ready_spec ran with ⟨owner, _, _, _, _, _, advanced⟩ | ⟨owner, completion, record, join, began, context, begins, rfl⟩
      · rw [Laws.Compensation.unhold_eq] at advanced
        exact (runs_wait (orders ctx) _).1 _ _ _ _ (holds.2.unhold _ _) advanced
      · have open_ := (runs_wait (orders ctx) _).2.2 _ _ _ _ _ _ holds.2 begins
        have own := holds.2 owner (List.mem_of_find?_eq_some join.found)
        have waits : ∀ r ∈ (owner.pending.erase completion).values, r ∈ owner.pending.values := fun r inside => by
          obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
          rw [Std.ExtTreeMap.getElem?_erase] at found
          split at found
          · cases found
          · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩
        have runs : ∀ r ∈ (owner.running.insert context record).values, r ∈ owner.running.values ∨ r = record := fun r inside => by
          rcases withStarted_values (started := [(context, record)]) (running := owner.running) inside with old | now
          · exact .inl old
          · exact .inr (by simpa using now)
        have held : record ∈ claimed owner := List.mem_append_left _ (Laws.State.Keyed.mem_values_iff.mpr ⟨_, join.pending⟩)
        refine open_.store fun r begun other holds => ?_
        have claimedIn : other ∈ claimed owner := by
          rcases List.mem_append.mp holds with inside | inside
          · exact List.mem_append_left _ (waits other inside)
          · rcases runs other inside with old | rfl
            · exact List.mem_append_right _ old
            · exact held
        rcases runs r begun with old | rfl
        · exact own r old other claimedIn
        · exact fun depends_ => List.any_eq_false.mp join.unblocked other claimedIn ((orders ctx r other).mpr depends_)
    handlerEnded := fun ctx occurrence state after holds stands ran =>
      ⟨wf.handlerEnded ctx occurrence state after holds.1 stands ran, by
        rcases Laws.Compensation.handlerEnded_spec ran with ⟨_, completed⟩ | ⟨_, rfl⟩
        · exact released _ _ _ _ holds completed
        · exact holds.2⟩ }

theorem ordered_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Held :=
  Proofs.Step.registered_contract_of
    (Proofs.Cancellation.featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps ordered_frame ordered_occurs)
    (Proofs.Step.multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (ordered_alongside program) (ordered_occurs program).instances (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    (ordered_compensationKeeps (Proofs.Step.compensationKeeps_of Proofs.Step.registeredOps_wellFormed.compensation
      Proofs.Step.registeredOps_wellFormed.runs))
    Proofs.State.stateFacts

theorem ordered_phases : Laws.Step.Phases Held :=
  phases_alongside Proofs.Step.phases ordered_step fun _ _ _ kept => kept.same rfl

theorem ordered_pipeline (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Held where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : Ordered program (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · exact holds.2.same (by rw [(Laws.State.startReserved_starts s sourceType begun).slots])
      · rw [Laws.State.startReserved_begun s sourceType begun]; exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started.same rfl
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (ordered_frame _).removeOccurrence le (fun _ _ _ _ kept => kept.same (by rw [Laws.State.withoutRecord_eq])) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]; exact holds.2.same rfl⟩

theorem ordered_complete : Laws.Step.PipelineKeeps Registry.hooks Held :=
  Laws.Step.complete_keeps ordered_contract ordered_phases.toBodyPhases (ordered_pipeline Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem ordered_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Ordered program (State.initial instanceId variables businessKey) := by
  rw [Laws.State.initial_eq]; intro run inside; simp at inside

/-- **A committed start or input keeps the order**, from a state that has it. -/
theorem step_ordered {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Held program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Held program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps ordered_contract ordered_phases ordered_complete Proofs.Step.registered_framing
    Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.same rfl⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      ordered_initial instanceId variables businessKey⟩)
    entry ran

/-- **So does every state the closure relation reaches**, whichever enabled unit runs at each step. -/
theorem reaches_ordered {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Held ctx.program state)
    (between : Laws.Step.Between state) : Held ctx.program after ∧ Laws.Step.Between after :=
  Proofs.Concurrency.reaches_carries ordered_contract ordered_phases.toClosurePhases Proofs.State.stateFacts ordered_complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

end K5bWaits
