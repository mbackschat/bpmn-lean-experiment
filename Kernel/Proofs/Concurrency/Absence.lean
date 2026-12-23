module

public import Kernel.Proofs.Step
public import Kernel.Proofs.Compensation.Registered

/-! # Proofs: a program that begins no compensation never holds one

A program whose elements compensate nothing and whose profile compensates no Error exit (`Plain`) reaches, under every
schedule, only states with no compensation run and no queued compensation or Cancel raise (`Free`): K5b's stage one
speaks of those programs (`Laws.AdmissionRegistry.StageOne`). -/

@[expose] public section
namespace Kernel.Proofs.Concurrency.Absence
open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed allSignals)
open Kernel.Laws.Step (triggersOf)

variable {program : Program}

/-- `program` begins no compensation: no Event throws a compensation or a Cancel, and no Error exit compensates. -/
structure Plain (program : Program) : Prop where
  compensation : ∀ id record, ¬ Laws.IL.ThrowsAt program id (.compensation record)
  cancel : ∀ id, ¬ Laws.IL.ThrowsAt program id .cancel
  exits : program.options.errorExitCompensation ≠ .compensatesContained

/-- The premise of K5b's first stage gives it: no element of the program compensates (`Laws.Flow.Compensates`), and the
profile compensates no Error exit, which every admitted `orderInvariant` profile says. -/
theorem plain_of (none_ : ∀ element ∈ program.elements, ¬ Laws.Flow.Compensates program element)
    (exits : program.options.errorExitCompensation ≠ .compensatesContained) : Plain program := by
  have thrown : ∀ id thrown, Laws.IL.ThrowsAt program id thrown → ∃ element ∈ program.elements, Laws.Flow.Thrown element thrown := by
    intro id thrown throws
    obtain ⟨element, header, payload, found, event⟩ := throws.event
    exact ⟨element, Laws.IL.element?_mem found, header, payload, event⟩
  refine ⟨fun id record throws => ?_, fun id throws => ?_, exits⟩
  · obtain ⟨element, member, throws⟩ := thrown id _ throws
    exact none_ element member (.inl ⟨_, throws, .inl ⟨record, rfl⟩⟩)
  · obtain ⟨element, member, throws⟩ := thrown id _ throws
    exact none_ element member (.inl ⟨_, throws, .inr rfl⟩)

/-- No compensation runs, and none and no Cancel raise is queued. -/
structure Free (s : State) : Prop where
  runs : s.slots.compensation.runs = []
  queued : triggersOf (allSignals s) = []

/-- The property carried beside `WellFormed`. -/
def Absent (program : Program) (s : State) : Prop := Plain program → Free s

theorem Free.same {s t : State} (free : Free s) (runs : t.slots.compensation.runs = s.slots.compensation.runs)
    (queued : triggersOf (allSignals t) = triggersOf (allSignals s)) : Free t :=
  ⟨runs.trans free.runs, queued.trans free.queued⟩

theorem Free.fewer {s t : State} (free : Free s) (runs : t.slots.compensation.runs = s.slots.compensation.runs)
    (queued : ∀ signal ∈ allSignals t, signal ∈ allSignals s) : Free t :=
  ⟨runs.trans free.runs, List.eq_nil_iff_forall_not_mem.mpr fun trigger inside => by
    have := Laws.Step.triggersOf_subset queued trigger inside
    rw [free.queued] at this; cases this⟩

/-- Queuing a signal that carries no trigger. -/
theorem Free.signal {s : State} (free : Free s) (signal : Signal) (quiet : triggersOf [signal] = []) :
    Free (s.signal signal) := by
  rw [Laws.State.signal_eq]
  exact free.same rfl (by rw [Laws.State.allSignals_append, Laws.Step.triggersOf_append, quiet, List.append_nil])

theorem absent_transfers : Transfers [.compensation, .triggers] (Absent program) := fun _ _ agree kept plain =>
  (kept plain).same (congrArg (·.runs) (agree .compensation (by decide +kernel))) (agree .triggers (by decide +kernel))

theorem absent_frame (program : Program) : FrameAlongside program (Absent program) :=
  .derive [.compensation, .triggers] absent_transfers
    (raise := .given fun _ raised origin _ uncancelled _ kept plain =>
      (kept plain).signal _ (by rw [Laws.Step.triggersOf_raise, uncancelled]; rfl))
    (leaveScope := .given fun le s scope formed _ _ kept plain =>
      ⟨by rw [(Laws.State.leaveScope_compensation (le := le) formed.distinct.scopesKeyed scope).1, (kept plain).runs]; rfl,
        by rw [Laws.State.allSignals_leaveScope]; exact (kept plain).queued⟩)
    (clearInside := .given fun le s scope keep _ _ _ kept plain =>
      ⟨by rw [Laws.State.clearInside_runs, (kept plain).runs]; rfl,
        by rw [Laws.State.allSignals_clearInside]; exact (kept plain).queued⟩)

theorem absent_alongside (program : Program) : Alongside program (Absent program) :=
  { absent_frame program with
    instanceBegin := fun _ request _ _ _ kept plain => (kept plain).signal _ rfl
    defer := fun _ _ _ _ _ kept => by rw [Laws.State.deferBegins_eq]; exact fun plain => (kept plain).same rfl rfl
    leaveInstance := fun le s _ scope formed _ _ _ kept plain =>
      ⟨by rw [(Laws.State.leaveScope_compensation (le := le) formed.distinct.scopesKeyed scope).1, (kept plain).runs]; rfl,
        by rw [Laws.State.allSignals_leaveScope]; exact (kept plain).queued⟩
    runs := fun _ _ _ _ _ kept plain => (kept plain).same rfl rfl }

/-- A caught Cancel's trigger comes from a queued Cancel raise. -/
theorem no_rollBack {trigger : OccurrenceName} {s : State} (plain : Plain program)
    (rolls : Laws.State.RollsBack (fun t => WellFormed program t ∧ Absent program t) trigger s) : False := by
  obtain ⟨_, raised, origin, _, ⟨queue, _, kept, found, _⟩, _, cancels, _⟩ := rolls
  have inside : (.inr origin) ∈ triggersOf (allSignals queue) :=
    Laws.Step.triggersOf_subset (signals := [.raise raised origin])
      (fun _ member => by rw [List.mem_singleton.mp member]; exact Laws.State.mem_allSignals_of found) _
      (by rw [Laws.Step.triggersOf_raise, cancels]; simp)
  rw [(kept.2 plain).queued] at inside; cases inside

theorem absent_occurs (program : Program) : OccursAlongside program (Absent program) where
  reserve s element scope role continuation released _ _ _ _ kept plain := by
    have reserved := Laws.State.reserve_reserves s element scope role continuation released
    exact (kept plain).same (by rw [reserved.slots]) (by rw [reserved.signals])
  occur _ _ _ _ _ _ _ _ _ _ kept plain := (kept plain).signal _ rfl
  compensate _ _ _ _ _ _ _ _ _ rolled _ _ plain :=
    let ⟨_, _, _, _, _, rolls⟩ := rolled; (no_rollBack plain rolls).elim
  throwCompensate _ _ _ _ _ _ _ from_ _ _ _ plain := let ⟨_, throws⟩ := from_.2; (plain.compensation _ _ throws).elim
  errorCompensate _ _ _ _ _ _ _ exited _ plain := (plain.exits exited.2).elim
  raise _ raised _ _ raises kept plain := (kept plain).signal _ (by
    rw [Laws.Step.triggersOf_raise]
    split
    · rename_i cancels; exact (plain.cancel _ (raises.2 cancels)).elim
    · rfl)
  enterCalled _ _ _ _ _ _ _ _ _ _ _ kept plain := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact (kept plain).same rfl rfl

theorem absent_step (program : Program) : StepAlongside program (Absent program) where
  toFrameAlongside := absent_frame program
  journal _ _ _ _ kept _ _ _ plain := (kept plain).same rfl rfl
  unreport _ kept plain := (kept plain).same rfl rfl
  queueBatch s unit grouped _ _ kept plain := by
    have fewer := Laws.State.allSignals_queueBatch s unit grouped
    exact (kept plain).fewer (by rw [Laws.State.queueBatch_grouped_eq]) fun _ inside => fewer.subset inside
  dequeue _ _ _ fewer kept plain := (kept plain).fewer rfl (Laws.State.allSignals_batch fewer)
  unqueue _ _ _ kept plain := (kept plain).fewer rfl Laws.State.allSignals_unqueue
  untoken _ _ _ _ kept plain := by rw [Laws.State.takeToken_eq]; exact (kept plain).same rfl rfl
  begin s request role sourceType formed _ _ _ _ kept plain := by
    have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
    exact (kept plain).same (by rw [begins.slots]) (by rw [begins.signals])
  cancel le _ _ formed kept := (absent_frame program).cancelOccurrence le
    (fun _ _ _ _ kept plain => (kept plain).same (by rw [Laws.State.withoutRecord_eq]) (by rw [Laws.State.withoutRecord_eq]; rfl))
    (fun _ _ _ kept plain => (kept plain).same rfl rfl) formed kept
  runOrder start s log formed kept counted batches _ after made plain := by
    have ran := Laws.Step.orderJournal_spec formed counted batches made
    have facts := Laws.Step.ordered_facts log formed counted batches
    have quiet := Laws.Step.compact_quiet ran ⟨facts.quietSignals, facts.quietTokens⟩
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun run inside => ?_, by rw [quiet.1]; rfl⟩
    obtain ⟨old, was, _⟩ := Laws.Step.compact_runs_of ran (Laws.Step.ordered_moved formed counted batches) inside
    have none_ : (Laws.Step.ordered log s).slots.compensation.runs = [] := (kept plain).runs
    rw [none_] at was; cases was

/-- `WellFormed` with the absence beside it. -/
def Held (program : Program) (s : State) : Prop := WellFormed program s ∧ Absent program s

/-- No run holds a context. -/
theorem no_holder {s : State} (formed : WellFormed program s) (free : Free s) (context : ScopeOccurrenceId) :
    s.slots.compensation.holder? context = none := by
  rw [Laws.State.holder?_find formed.holders, free.runs]; rfl

theorem no_run {s : State} (free : Free s) (key : RunKey) : s.slots.compensation.runMap[key]? = none := by
  cases found : s.slots.compensation.runMap[key]? with
  | none => rfl
  | some record =>
    have none_ := free.runs
    rw [Laws.State.runs_eq, Laws.State.runList_eq, List.map_eq_nil_iff] at none_
    have inside := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    rw [none_] at inside; cases inside

/-- A compensation to start was never queued. -/
theorem uncompensated {state : State} {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName}
    {leave : Option OccurrenceId} {resume : Option Resume} (plain : Plain program)
    (popped : Laws.State.Popped (Held program) (.compensate scope activity trigger leave resume) state) : False := by
  obtain ⟨queue, unit, queueHolds, found, -⟩ := popped
  have inside : (.inl trigger) ∈ triggersOf (allSignals queue) :=
    Laws.Step.triggersOf_subset (signals := [.compensate scope activity trigger leave resume])
      (fun _ member => by rw [List.mem_singleton.mp member]; exact Laws.State.mem_allSignals_of found) _
      (by rw [Laws.Step.triggersOf_compensate]; simp)
  rw [(queueHolds.2 plain).queued] at inside; cases inside

/-- No handler completes: no run holds its context. -/
theorem unhandled {ctx : Ctx} {occurrence : Occurrence} {state after : State} (plain : Plain ctx.program) (holds : Held ctx.program state)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) : False := by
  obtain ⟨_, held, _⟩ := Laws.Compensation.handlerCompleted_spec ran
  rw [no_holder holds.1 (holds.2 plain)] at held; cases held

/-- No run readies. -/
theorem unreadied {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state after : State}
    (plain : Plain ctx.program) (holds : Held ctx.program state)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) : False := by
  rcases Laws.Compensation.ready_spec ran with ⟨_, found, _⟩ | ⟨_, _, _, joined, _⟩
  · rw [(holds.2 plain).runs] at found; cases found
  · have found := joined.found
    rw [(holds.2 plain).runs] at found; cases found

/-- A handler's end changes nothing: no run holds its context. -/
theorem unended {ctx : Ctx} {occurrence : Occurrence} {state after : State} (plain : Plain ctx.program) (holds : Held ctx.program state)
    (ran : Feature.Compensation.handlerEnded ctx occurrence state = .ok after) : state = after := by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨held, _⟩ | ⟨_, rfl⟩
  · rw [Laws.State.held_any holds.1.holders, (holds.2 plain).runs] at held; cases held
  · rfl

/-- **The compensation hooks close by contradiction**: a run to go on with is missing, a compensation to start was never
queued; a completion only retains, and an interruption only drops. -/
theorem absent_compensationKeeps (wf : Proofs.Step.CompensationKeeps WellFormed) : Proofs.Step.CompensationKeeps Held where
  completed ctx occurrence state after holds member ran := by
    obtain ⟨kept, frame⟩ := wf.completed ctx occurrence state after holds.1 member ran
    refine ⟨⟨kept, fun plain => ?_⟩, frame⟩
    have free := holds.2 plain
    have keeps : ∀ (u : State) (inner : List Issue) (added : List Compensable), Free u → Free (u.retain inner added) :=
      fun u inner added free => by rw [Laws.State.retain_eq]; exact free.same rfl rfl
    rcases Laws.Compensation.completed_spec holds.1.retainedIn ran with
      ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, ⟨_, rfl⟩⟩⟩⟩⟩
    · exact free
    · exact keeps _ _ _ free
    · exact keeps _ _ _ (by rw [Laws.State.issuePosition_eq]; exact free.same rfl rfl)
  dropWithin ctx scope state holds := by
    obtain ⟨kept, steady⟩ := wf.dropWithin ctx scope state holds.1
    refine ⟨⟨kept, fun plain => ?_⟩, steady⟩
    have free := holds.2 plain
    rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq, Laws.State.dropScopes_eq]
    refine ⟨?_, free.queued⟩
    show runList (state.slots.compensation.runMap.filter fun key _ => !(state.inside scope).contains key.scope) = []
    rw [Laws.State.runList_filter, show runList state.slots.compensation.runMap = [] from free.runs]; rfl
  compensate ctx scope activity trigger leave resume state after holds stands resumable pending exits popped ran :=
    ⟨wf.compensate ctx scope activity trigger leave resume state after holds.1 stands resumable
      (fun element at_ resumed named => (pending element at_ resumed named).imp fun _ held => ⟨held.1.1, held.2⟩) exits
      (have ⟨queue, unit, queueHolds, rest⟩ := popped; ⟨queue, unit, queueHolds.1, rest⟩) ran, fun plain => (uncompensated plain popped).elim⟩
  handlerCompleted ctx occurrence state after holds stands ran :=
    ⟨wf.handlerCompleted ctx occurrence state after holds.1 stands ran, fun plain => (unhandled plain holds ran).elim⟩
  ready ctx scope trigger ordinal state after holds stands popped ran := by
    obtain ⟨queue, unit, queueHolds, rest⟩ := popped
    exact ⟨wf.ready ctx scope trigger ordinal state after holds.1 stands ⟨queue, unit, queueHolds.1, rest⟩ ran,
      fun plain => (unreadied plain holds ran).elim⟩
  handlerEnded ctx occurrence state after holds stands ran :=
    ⟨wf.handlerEnded ctx occurrence state after holds.1 stands ran, fun plain => unended plain holds ran ▸ holds.2 plain⟩

theorem absent_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Held :=
  Proofs.Step.registered_contract_of
    (Proofs.Cancellation.featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps absent_frame absent_occurs)
    (Proofs.Step.multiInstanceKeeps_of fun program => Proofs.Cancellation.multiInstanceOps_alongside
      (absent_alongside program) (absent_occurs program).instances (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    (absent_compensationKeeps (Proofs.Step.compensationKeeps_of Proofs.Step.registeredOps_wellFormed.compensation
      Proofs.Step.registeredOps_wellFormed.runs))
    Proofs.State.stateFacts

theorem absent_phases : Laws.Step.Phases Held :=
  phases_alongside Proofs.Step.phases absent_step fun _ _ _ kept plain => (kept plain).same rfl rfl

theorem absent_pipeline (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases Held where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), fun plain => ?_⟩
    have free := holds.2 plain
    have started : Free (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        exact free.same (by rw [starts.slots]) (by rw [starts.signals])
      · rw [Laws.State.startReserved_begun s sourceType begun]; exact free
    rw [Laws.State.closeOwnItems_def]
    exact started.same rfl rfl
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (absent_frame _).removeOccurrence le (fun _ _ _ _ kept plain =>
      (kept plain).same (by rw [Laws.State.withoutRecord_eq]) (by rw [Laws.State.withoutRecord_eq]; rfl)) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]; exact fun plain => (holds.2 plain).same rfl rfl⟩

theorem absent_complete : Laws.Step.PipelineKeeps Registry.hooks Held :=
  Laws.Step.complete_keeps absent_contract absent_phases.toBodyPhases (absent_pipeline Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem free_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Free (State.initial instanceId variables businessKey) := by
  rw [Laws.State.initial_eq]
  constructor <;> simp [allSignals, Laws.Step.triggersOf_nil]

/-- **A committed start or input leaves the absence**, from a state that has it. -/
theorem step_absent {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Held program state ∧ Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    Held program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps absent_contract absent_phases absent_complete Proofs.Step.registered_framing
    Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, fun plain => (holds.2 plain).same rfl rfl⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      fun _ => free_initial instanceId variables businessKey⟩)
    entry ran

/-- **Every state the closure relation reaches has it too**, whichever enabled unit runs at each step. -/
theorem reaches_absent {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log state d' log' after) (holds : Held ctx.program state)
    (between : Laws.Step.Between state) : Held ctx.program after ∧ Laws.Step.Between after :=
  Proofs.Concurrency.reaches_carries absent_contract absent_phases.toClosurePhases Proofs.State.stateFacts absent_complete
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

end Kernel.Proofs.Concurrency.Absence
