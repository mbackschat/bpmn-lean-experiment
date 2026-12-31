module

public import Kernel.Laws.Step
import all Kernel.Step.Inputs

/-! # Laws of the step function: what a committed input is made of

The bodies of `Kernel.Step.Inputs`, which this module alone opens (`command_eq`, `deliverEffectResult_eq`, the clock's,
the issuer's and the occurrence lookup's facts), and the consequences of `Kernel.Laws.Step`'s input equations
(`step_eq`, `onRunning_eq`): which phases a committed input ran, what a committed command or effect result ran, and the
rejection of an input no lookup addresses. It opens no body of `Kernel.Step`; it rewrites by those equations and
composes `Kernel.Laws.Step`'s lemmas. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-! ## The bodies of `Kernel.Step.Inputs`

The equations and lookups of the input bodies this module alone opens. -/

/-- `Step.command` restated, with `Step.atActivity` unfolded. -/
theorem command_eq {hooks : Hooks} {ctx : Ctx} {data : CommandInput} {state : State} :
    command hooks ctx data state =
      let atOccurrence (act : OccurrenceRef → Outcome) : Outcome :=
        match data.subject with
        | .occurrence ref => act ref
        | .processInstance _ => .error (.rejected "command-subject-instance")
      let incident (resolve : OpenItem → Nat → Bool → Outcome) : Outcome := atOccurrence fun ref =>
        match itemDetail? ctx state ref (·.openIncident?) with
        | none => .error (.rejected "unknown-incident")
        | some (item, (current, cancellable)) => resolve item current cancellable
      let stale : Outcome := .error (.rejected "incident-generation-stale")
      let userTask (act : OpenItem → Outcome) : Outcome := atOccurrence fun ref =>
        match item? ctx state ref (·.userTask) with
        | none => .error (.rejected "unknown-user-task")
        | some item => act item
      let variables (isLocal : Bool) (names : List String) (act : ScopeOccurrenceId → Signal) : Outcome :=
        match data.subject with
        | .processInstance id =>
          match namedInstanceRoot? state id with
          | none => .error (.rejected "unknown-process-instance")
          | some scope => .ok (state.signal (act scope))
        | .occurrence ref =>
          match occurrenceOf? ctx state ref with
          | none => .error (.rejected "unknown-occurrence")
          | some occurrence =>
            if isLocal then
              if (state.localScope? occurrence.id).isSome then .error (.unsupported "variable-local")
              else .error (.unsupported "variable-local-without-scope")
            else if names.any (reachesLoopCounter ctx state (state.ownScope occurrence.id occurrence.scope)) then
              .error (.unsupported "variable-loop-counter")
            else .ok (state.signal (act (state.ownScope occurrence.id occurrence.scope)))
      let suspension : Outcome :=
        match data.subject with
        | .processInstance _ => .error (.unsupported "suspension-instance")
        | .occurrence ref =>
          match item? ctx state ref (·.jobSuspension?) with
          | none => .error (.rejected "unknown-job")
          | some _ => .error (.unsupported "suspension-job")
      let job (act : OpenItem → Outcome) : Outcome := atOccurrence fun ref =>
        match item? ctx state ref (·.jobSuspension?) with
        | none => .error (.rejected "unknown-job")
        | some item => act item
      match data.action with
      | .completeUserTask values => userTask fun item =>
        match (ctx.program.element? item.element).bind (·.activity?) with
        | some (header, payload) => hooks.completeUserTask ctx header payload item values state
        | none => .error (.semanticFailure .invariant "activity-item-without-activity")
      | .updateUserTask update => atOccurrence fun ref =>
        match itemDetail? ctx state ref (·.userTask) with
        | none => .error (.rejected "unknown-user-task")
        | some (item, task) => hooks.updateUserTask ctx item task update state
      | .retryIncident generation retries dueMs => incident fun item current _ =>
        if retries != 1 then .error (.rejected "incident-retry-count")
        else if dueMs.isSome then .error (.rejected "incident-retry-due")
        else if generation != current then stale
        else match item.kind.view.incident, item.kind.view.job, item.kind.view.timer with
          | some detail, _, _ => hooks.retryIncident ctx item detail state
          | none, some _, _ | none, none, some _ => hooks.setJobRetries ctx item retries none state
          | none, none, none => .error (.semanticFailure .invariant "incident-without-failure")
      | .cancelIncidentProcess generation => incident fun _ current cancellable =>
        if generation != current then stale
        else if cancellable then hooks.cancelIncidentProcess ctx state
        else .error (.rejected "incident-process-cancellation-unavailable")
      | .setVariables values isLocal =>
        admitValues ctx.program.options.bounds (values.map (·.2)) *> variables isLocal (values.map (·.1)) fun scope =>
          .write scope values { rule := .outward, source := .command }
      | .removeVariables names isLocal => variables isLocal names fun scope => .remove scope names .command
      | .raiseError .. => userTask fun _ => .error (.unsupported "user-task-raise-error")
      | .raiseEscalation .. => userTask fun _ => .error (.unsupported "user-task-raise-escalation")
      | .suspend | .activate => suspension
      | .modify _ skipCustomListeners skipIoMappings cancellationSourceExternal =>
        match data.subject with
        | .occurrence _ => .error (.rejected "command-subject-occurrence")
        | .processInstance _ =>
          if skipCustomListeners then .error (.unsupported "instance-modification-skip-custom-listeners")
          else if skipIoMappings then .error (.unsupported "instance-modification-skip-io-mappings")
          else if cancellationSourceExternal then .error (.unsupported "instance-modification-cancellation-source-external")
          else .error (.unsupported "instance-modification")
      | .setJobDuedate dueMs cascade => job fun item =>
        if dueMs.isNone then .error (.unsupported "job-due-null")
        else if item.kind.view.effect.isSome then .error (.unsupported "job-due-effect")
        else if !cascade && (item.kind.view.recurrence.bind Timer.periodMs?).isSome then .error (.unsupported "job-due-cascade")
        else .error (.unsupported "job-due-date")
      | .recalculateJobDuedate creationDateBased => job fun item =>
        if item.kind.view.timer.isNone then .error (.rejected "job-not-timer")
        else if creationDateBased then .error (.unsupported "job-due-creation")
        else .error (.unsupported "job-due-recalculate")
      | .deleteJob => job fun _ => .error (.unsupported "job-delete")
      | .createIncident .. =>
        match data.subject with
        | .processInstance _ => .error (.unsupported "incident-create-instance")
        | .occurrence ref =>
          match occurrenceOf? ctx state ref with
          | none => .error (.rejected "unknown-occurrence")
          | some _ => .error (.unsupported "incident-create")
      | .resolveIncident _ => incident fun _ _ _ => .error (.unsupported "incident-resolve")
      | .migrate _ =>
        match data.subject with
        | .occurrence _ => .error (.rejected "command-subject-occurrence")
        | .processInstance _ => .error (.unsupported "instance-migration") := by
  unfold command atActivity; rfl

/-- A User Task's item a command finds stands at an Activity (`Laws.State.Sited`), so `Step.atActivity` runs on it:
its `activity-item-without-activity` failure is unreachable from a well-formed state, though the code keeps the check. -/
theorem atActivity_found {ctx : Ctx} {state : State} {ref : OccurrenceRef} {item : OpenItem}
    (formed : Laws.State.WellFormed ctx.program state) (found : item? ctx state ref (·.userTask) = some item)
    (onActivity : Header → ActivityPayload → Outcome) :
    ∃ header payload, atActivity ctx item onActivity = onActivity header payload := by
  obtain ⟨⟨header, payload⟩, typed⟩ := Option.isSome_iff_exists.mp
    (((formed.sited item (Laws.Hooks.item?_mem found)).1.userTask (Laws.Hooks.item?_view found)))
  unfold atActivity
  rw [typed]
  exact ⟨header, payload, rfl⟩

theorem deliverEffectResult_eq {hooks : Hooks} {ctx : Ctx} {data : EffectInput} {state : State} :
    deliverEffectResult hooks ctx data state =
      match item? ctx state data.occurrence (·.effect) with
      | none => .error (.rejected "unknown-effect")
      | some item =>
        if ((item.kind.view.effect.bind (·.dueMs)).any (state.logicalTimeMs < ·)) then .error (.rejected "job-not-due")
        else if (state.occurrence? item.id.occurrence).any (·.continuation.body?.isSome) then
          hooks.effectResult ctx item data.outcome state
        else hooks.effectResult ctx item data.outcome state >>= offerBegun hooks ctx := by
  unfold deliverEffectResult; rfl

/-- An item one of a Timer firing's three lookups finds is open. -/
theorem item?_orElse3_mem {α β γ : Type} {ctx : Ctx} {state : State} {occurrence : OccurrenceRef}
    {first : WaitView → Option α} {second : WaitView → Option β} {third : WaitView → Option γ} {item : OpenItem}
    (found : ((item? ctx state occurrence first <|> item? ctx state occurrence second) <|>
      item? ctx state occurrence third) = some item) : item ∈ itemList state.openItems := by
  cases taken : (item? ctx state occurrence first <|> item? ctx state occurrence second) with
  | some _ =>
    rw [taken] at found
    cases found
    exact Laws.Hooks.item?_orElse_mem taken
  | none =>
    rw [taken] at found
    exact Laws.Hooks.item?_mem found

/-- The clock fails only by rejecting the input's time. -/
theorem advanceClock_error {at? : Option Nat} {state : State} {failure : Failure}
    (ran : advanceClock at? state = .error failure) : ∃ code, failure = .rejected code := by
  unfold advanceClock at ran
  split at ran <;> (try split at ran) <;> first | simp at ran; done | exact ⟨_, (Except.error.inj ran).symm⟩

/-- An input's issuing user fails only by being rejected. -/
theorem admitIssuer_error {bounds : Bounds} {tag : InputTag} {issuer : Option Issuer} {failure : Failure}
    (ran : admitIssuer bounds tag issuer = .error failure) : ∃ code, failure = .rejected code := by
  unfold admitIssuer at ran
  cases issuer with
  | none => cases ran
  | some issuer =>
    cases tag <;> dsimp only at ran <;> (repeat' split at ran) <;>
      first | (cases ran; done) | exact ⟨_, (Except.error.inj ran).symm⟩

/-- What an input states besides its payload, its issuing user and its ranking of competing Conditional items, fails
only by being rejected. -/
theorem admitHead_error {hooks : Hooks} {ctx : Ctx} {tag : InputTag} {transients : List TransientMark} {failure : Failure}
    (ran : admitHead hooks ctx tag transients = .error failure) : ∃ code, failure = .rejected code := by
  unfold admitHead at ran
  split at ran
  · exact ⟨_, (Except.error.inj ran).symm⟩
  simp only [bind, Except.bind] at ran
  split at ran
  · rename_i issued
    cases ran
    exact admitIssuer_error issued
  · split at ran <;> (try split at ran) <;> first | simp at ran; done | exact ⟨_, (Except.error.inj ran).symm⟩

/-- What `Step.occurrenceOf?` finds is an occurrence of the state with the reference's element, activation and
instance, numbered under its element's counter, and begun or waited for by an open item. -/
theorem occurrenceOf?_some {ctx : Ctx} {state : State} {ref : OccurrenceRef} {occurrence : Occurrence}
    (found : occurrenceOf? ctx state ref = some occurrence) : occurrence ∈ state.occurrences ∧
      (ctx.program.publicId occurrence.element = ref.element ∧ occurrence.activation = .committed ref.activation ∧
        (state.instanceOf occurrence.scope).text = ref.processInstanceId) ∧ occurrence.role = ref.role ∧
      (occurrence.begun = true ∨ ∃ item ∈ itemList state.openItems, item.id.occurrence = occurrence.id) := by
  unfold occurrenceOf? at found
  have holds := List.find?_some found
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at holds
  obtain ⟨_, read⟩ := Laws.Hooks.mem_refOccurrences (List.mem_of_find?_eq_some found)
  refine ⟨(Laws.State.occurrence?_some read).1, ⟨holds.1.2, holds.1.1.2, holds.2⟩, holds.1.1.1.2,
    holds.1.1.1.1.imp_right fun ⟨item, inside, same⟩ => ⟨item, Laws.Hooks.mem_ownItems inside, same⟩⟩

/-- The clock stays, or moves to the input's time. -/
theorem advanceClock_ok {at? : Option Nat} {state after : State} (ran : advanceClock at? state = .ok after) :
    after = state ∨ ∃ atMs, after = { state with logicalTimeMs := atMs } := by
  unfold advanceClock at ran
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  · split at ran
    · simp at ran
    · exact .inr ⟨_, (Except.ok.inj ran).symm⟩

/-- The state a root start begins or stands its job in, from `state` (`Step.openRootStart`): the trigger's values, their
write and the opening of the root's Event Sub-Process starts, in order. -/
@[expose] def RootOpened (hooks : Hooks) (ctx : Ctx) (payload : StartPayload) (trigger : StartTrigger) (state opened : State) : Prop :=
  ∃ started values written, hooks.startValues ctx payload trigger state = .ok (started, values) ∧
    hooks.writeOutputs ctx State.root values { rule := .outward, source := started.scopeSource State.root } started = .ok written ∧
    hooks.openRoot ctx written = .ok opened

/-- What a root start does before its start Event begins or stands ran in the root, which stood. -/
theorem openRootStart_ok {hooks : Hooks} {ctx : Ctx} {payload : StartPayload} {trigger : StartTrigger}
    {state opened : State} (ran : openRootStart hooks ctx payload trigger state = .ok opened) :
    ScopeStands state State.root ∧ RootOpened hooks ctx payload trigger state opened := by
  rw [openRootStart_eq] at ran
  obtain ⟨_, required, ran⟩ := bind_ok ran
  obtain ⟨⟨started, values⟩, valued, ran⟩ := bind_ok ran
  obtain ⟨written, wrote, opens⟩ := bind_ok ran
  exact ⟨requireScope_stands required, started, values, written, valued, wrote, opens⟩

/-- A start stood as a job ran in the root, which stood. -/
theorem standRoot_ok {hooks : Hooks} {ctx : Ctx} {start : ElementId} {payload : StartPayload} {trigger : StartTrigger}
    {state next : State} (ran : standRoot hooks ctx start payload trigger state = .ok next) :
    ScopeStands state State.root ∧ ∃ opened, RootOpened hooks ctx payload trigger state opened ∧
      hooks.standBefore ctx start none State.root (markOffered .ran opened opened) = .ok next := by
  rw [standRoot_eq] at ran
  obtain ⟨opened, opening, ran⟩ := bind_ok ran
  obtain ⟨stands, rooted⟩ := openRootStart_ok opening
  exact ⟨stands, opened, rooted, ran⟩

/-- A start input's work stands the start as a job, or, once the root is open, runs the process's start listeners,
evaluates the root's Conditional starts and begins the start unless a firing interrupted the root; either way the start
is one the root declares (`Program.rootStart?`). -/
theorem beginRoot_ok {hooks : Hooks} {ctx : Ctx} {start : ElementId} {trigger : StartTrigger} {state next : State}
    (ran : beginRoot hooks ctx start trigger state = .ok next) :
    (∃ payload, standRoot hooks ctx start payload trigger state = .ok next) ∨
      ∃ payload opened, ctx.program.rootStart? start = some payload ∧ ScopeStands state State.root ∧
        RootOpened hooks ctx payload trigger state opened ∧ ∃ heard evaluated interrupted,
        hooks.processListen ctx .start State.root opened = .ok heard ∧
        hooks.evaluateRoot ctx State.root heard = .ok (evaluated, interrupted) ∧
        (next = markOffered .ran heard evaluated ∨ begin hooks ctx { element := start, scope := State.root } evaluated = .ok next) := by
  rw [beginRoot_eq] at ran
  split at ran
  · cases ran
  · rename_i payload rooted
    split at ran
    · exact .inl ⟨_, ran⟩
    · obtain ⟨opened, opening, ran⟩ := bind_ok ran
      obtain ⟨stands, opened'⟩ := openRootStart_ok opening
      obtain ⟨⟨started, interrupted⟩, starting, ran⟩ := bind_ok ran
      rw [openInstance_eq] at starting
      obtain ⟨heard, listened, starting⟩ := bind_ok starting
      obtain ⟨⟨evaluated, interrupted'⟩, evaluation, starting⟩ := bind_ok starting
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj starting)
      refine .inr ⟨payload, opened, rooted, stands, opened', heard, evaluated, interrupted', listened, evaluation, ?_⟩
      dsimp only at ran
      cases interrupted'
      · exact .inr ran
      · exact .inl (Except.ok.inj ran).symm

/-- A committed input on a running instance ran its transition as one micro-step, from the instance's state with an
empty journal and intents and the clock advanced to the input's time; then the closure settled, and the journal was put
in run order. -/
theorem onRunning_ok {hooks : Hooks} {ctx : Ctx} {input : Input} {before : Option State}
    {transition : State → Outcome} {after : State} (ran : onRunning hooks ctx input before transition = .ok after) :
    ∃ state start moved settled, before = some state ∧ state.status = .running ∧
      advanceClock (inputHead input).2.1 { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder } = .ok start ∧
      microStep hooks ctx (.ofRoot .input) (.input (inputHead input).1) none State.root transition start = .ok moved ∧
      settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) (.ofRoot .input) start moved = .ok settled ∧
      orderJournal ctx.program.options.branchSchedule start (.ok settled) = .ok after := by
  rw [onRunning_eq] at ran
  split at ran
  · simp at ran
  · rename_i state
    split at ran
    · simp at ran
    · rename_i running
      split at ran
      rename_i tag at? choices head
      obtain ⟨start, clocked, ran⟩ := bind_ok ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      obtain ⟨moved, stepped, ran⟩ := bind_ok ran
      obtain ⟨final, settled, made⟩ := orderJournal_settled (checked_ok ran)
      exact ⟨state, start, moved, final, by simp, by simpa using running, by simpa [head] using clocked,
        by simpa [head] using stepped, settled, made⟩

/-- `Step.step` is a start's run, or a running input's transition and closure (`onRunning_ok`). -/
theorem step_ok {hooks : Hooks} {program : Program} {before : Option State} {input : Input} {after : State}
    (ran : step hooks program before input = .ok after) :
    (∃ payload, input = .start payload ∧ before = none ∧ StartRan hooks program payload after) ∨
      ∃ running transition, RunsTransition hooks (inputCtx hooks program before input) transition ∧
        onRunning hooks (inputCtx hooks program before input) running before transition = .ok after := by
  rw [step_eq] at ran
  split at ran
  · rename_i payload
    split at ran
    · simp at ran
    · left
      obtain ⟨fired, admitted, ran⟩ := bind_ok ran
      obtain ⟨start, chosen, ran⟩ := bind_ok ran
      obtain ⟨initial, clocked, ran⟩ := bind_ok ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      obtain ⟨moved, stepped, ran⟩ := bind_ok ran
      obtain ⟨final, settled, made⟩ := orderJournal_settled (checked_ok ran)
      exact ⟨payload, by simp, by simp, ⟨start, initial, moved, final, clocked, stepped, settled, made, fired, admitted,
        chosen⟩⟩
  · exact .inr ⟨_, _, .inl ⟨_, rfl⟩, ran⟩
  · refine .inr ⟨_, _, .inr (.inr (.inr (.inr fun state after transition => ?_))), ran⟩
    obtain ⟨⟨item, fired⟩, picked, fire⟩ := bind_ok transition
    exact ⟨item, fired, .inr ⟨_, picked⟩, fire⟩
  · rename_i data
    dsimp only at ran
    have fires : RunsTransition hooks (inputCtx hooks program before (.timerFire data)) fun state =>
        match timerItem? (inputCtx hooks program before (.timerFire data)) state data.occurrence with
        | none => .error (.rejected "unknown-timer")
        | some item => fireItem hooks (inputCtx hooks program before (.timerFire data)) item (.timer data.logicalTimeMs) state :=
      .inr (.inr (.inr (.inr fun state after transition => by
        dsimp only at transition
        split at transition
        · simp at transition
        · rename_i found
          rw [timerItem?_eq] at found
          exact ⟨_, _, .inl (item?_orElse3_mem found), transition⟩)))
    rcases jobRun_ok ran with ran | ⟨_, _, ran⟩
    · exact .inr ⟨_, _, fires, ran⟩
    · exact .inr ⟨_, _, .inr (.inr (.inl ⟨_, _, _, rfl⟩)), ran⟩
  · obtain ⟨reported, ran⟩ := effectContinuation_ok ran
    exact .inr ⟨_, _, .inr (.inl ⟨reported, rfl⟩), ran⟩
  · exact .inr ⟨_, _, .inr (.inr (.inr (.inl ⟨_, rfl⟩))), ran⟩

theorem onRunning_keys {hooks : Hooks} {ctx : Ctx} {input : Input} {before : Option State}
    {transition : State → Outcome} {after : State} (ran : onRunning hooks ctx input before transition = .ok after) :
    KeysUsable hooks ctx before after := by
  rw [onRunning_eq] at ran
  split at ran
  · simp at ran
  · split at ran
    · simp at ran
    · split at ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      exact (checked_keys ran).2

/-- **A committed step leaves no wait open without a usable key that it opened or changed**: every open keyed wait of the
state after it can be matched, or stood in the state before it and could not be matched there either. Whether a step is
refused for a key is thus a function of the state its closure settles in and the state it began from (`KeysUsable`), so
closures that settle alike are refused alike, whatever order their units ran in. -/
theorem step_keys {hooks : Hooks} {program : Program} {before : Option State} {input : Input} {after : State}
    (ran : step hooks program before input = .ok after) :
    KeysUsable hooks (inputCtx hooks program before input) before after := by
  rcases step_ok ran with ⟨payload, rfl, rfl, _⟩ | ⟨_, _, _, running⟩
  · rw [step_eq] at ran
    dsimp only at ran
    obtain ⟨_, _, ran⟩ := bind_ok ran
    obtain ⟨_, _, ran⟩ := bind_ok ran
    obtain ⟨_, _, ran⟩ := bind_ok ran
    obtain ⟨_, _, ran⟩ := bind_ok ran
    obtain ⟨_, _, ran⟩ := bind_ok ran
    exact (checked_keys ran).2
  · exact onRunning_keys running

/-- Queued work whose scope occurrence is gone fails its closure micro-step with `queued-work-scope-gone`, after a
transaction boundary too: the input's outcome is that invariant failure, never `unsupported` (#121, #148), for a unit
the closure has not run. The body reads the state under the micro-step's unit as issuer (DC12). -/
theorem microStep_scope_gone {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {signal : Signal} {state : State}
    (unrun : state.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (fresh : stale { state with issuing := unit, issueNext := 0 } (signalWork hooks ctx signal) = false)
    (absent : gone { state with issuing := unit, issueNext := 0 } (signalWork hooks ctx signal) =
      some "queued-work-scope-gone") :
    microStep hooks ctx unit (.signal (signalName signal)) none State.root (dispatchSignal hooks ctx signal) state =
      .error (.semanticFailure .invariant "queued-work-scope-gone") :=
  microStep_invariant unrun unseeded (dispatchSignal_eq ▸ perform_gone fresh absent)

/-! ### Inputs no lookup addresses

An addressed input whose occurrence reference no lookup finds is rejected (`step_unknown`). The lookups run on the
transition's start state, so the premise speaks of every state agreeing with the before-state on what they read. -/

/-- The fields an addressed lookup reads agree with `state`'s. -/
def Agrees (state s : State) : Prop :=
  s.occurrences = state.occurrences ∧ itemList s.openItems = itemList state.openItems ∧ s.scopeMap = state.scopeMap ∧
    s.instanceId = state.instanceId

theorem onRunning_rejects {hooks : Hooks} {ctx : Ctx} {input : Input} {state : State} {transition : State → Outcome}
    (rejects : ∀ s : State, Agrees state s → ∃ code, transition s = .error (.rejected code)) :
    ∃ code, onRunning hooks ctx input (some state) transition = .error (.rejected code) := by
  simp only [onRunning_eq]
  split
  · exact ⟨_, rfl⟩
  · cases clock : advanceClock (inputHead input).2.1 { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder } with
    | error failure =>
      obtain ⟨code, rfl⟩ := advanceClock_error clock
      exact ⟨code, by simp [bind, Except.bind]⟩
    | ok start =>
      have agrees : Agrees state start := by
        rcases advanceClock_ok clock with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, Laws.State.items_congr rfl, rfl, rfl⟩
      cases chose : admitHead hooks ctx (inputHead input).1 (inputHead input).2.2.2.2 with
      | error failure =>
        obtain ⟨code, rfl⟩ := admitHead_error chose
        exact ⟨code, by simp [bind, Except.bind]⟩
      | ok _ =>
        obtain ⟨code, rejected⟩ := rejects { start with issuing := .ofRoot .input, issueNext := 0 } agrees
        have empty : start.transitions = ∅ := by rcases advanceClock_ok clock with rfl | ⟨_, rfl⟩ <;> rfl
        exact ⟨code, by simp [bind, Except.bind, microStep_rejected (by simp [empty]) (by simp) rejected]⟩

/-- An addressed input whose occurrence reference neither `occurrenceOf?` nor `itemDetail?` finds, on any state that
agrees with the before-state on what they read, is rejected. -/
theorem step_unknown {hooks : Hooks} {program : Program} {state : State} {input : Input} {ref : OccurrenceRef}
    (addressed : (∃ data : CommandInput, input = .command data ∧ data.subject = .occurrence ref) ∨
      (∃ data : TimerInput, input = .timerFire data ∧ data.occurrence = ref) ∨
      ∃ data : EffectInput, input = .effectResult data ∧ data.occurrence = ref)
    (unknown : ∀ (ctx : Ctx) (s : State), ctx.program = program → s.occurrences = state.occurrences →
      itemList s.openItems = itemList state.openItems → s.scopeMap = state.scopeMap → s.instanceId = state.instanceId →
      occurrenceOf? ctx s ref = none ∧ ∀ {α : Type} (detail : WaitView → Option α), itemDetail? ctx s ref detail = none) :
    ∃ code, step hooks program (some state) input = .error (.rejected code) := by
  have lookups : ∀ s, Agrees state s → occurrenceOf? (inputCtx hooks program (some state) input) s ref = none ∧
      ∀ {α : Type} (detail : WaitView → Option α), itemDetail? (inputCtx hooks program (some state) input) s ref detail = none :=
    fun s ⟨o, i, sc, id⟩ => unknown _ s inputCtx_program o i sc id
  have itemNone : ∀ s, Agrees state s → ∀ {α : Type} (detail : WaitView → Option α),
      item? (inputCtx hooks program (some state) input) s ref detail = none := fun s agrees _ detail =>
    Laws.Hooks.item?_none ((lookups s agrees).2 detail)
  rcases addressed with ⟨data, rfl, subject⟩ | ⟨data, rfl, rfl⟩ | ⟨data, rfl, rfl⟩
  · rw [step_eq]
    refine onRunning_rejects fun s agrees => ?_
    rw [command_eq]
    have items : ∀ {α : Type} (detail : WaitView → Option α),
        item? (inputCtx hooks program (some state) (.command data)) s ref detail = none := itemNone s agrees
    have details : ∀ {α : Type} (detail : WaitView → Option α),
        itemDetail? (inputCtx hooks program (some state) (.command data)) s ref detail = none := (lookups s agrees).2
    have occurrences := (lookups s agrees).1
    simp only [inputCtx] at items details occurrences
    cases data.action with
    | completeUserTask values => simp [subject, items]
    | retryIncident generation retries dueMs => simp [subject, details]
    | cancelIncidentProcess generation => simp [subject, details]
    | setVariables values isLocal =>
      simp only [subject, occurrences, SeqRight.seqRight, Except.bind]
      split
      · rename_i failure failed
        exact ⟨"value-outside-domain", by rw [Laws.State.admitValues_error failed]⟩
      · simp
    | removeVariables names isLocal => simp [subject, occurrences]
    | raiseError code message variables => simp [subject, items]
    | raiseEscalation code variables => simp [subject, items]
    | suspend | modify _ _ _ _ | migrate _ => simp [subject, items]
    | activate => simp [subject, items]
    | setJobDuedate _ _ | recalculateJobDuedate _ | deleteJob => simp [subject, items]
    | createIncident _ _ _ => simp [subject, occurrences]
    | resolveIncident _ => simp [subject, details]
    | updateUserTask _ => simp [subject, details]
  · rw [step_eq]
    have fired : ∃ code, onRunning hooks (inputCtx hooks program (some state) (.timerFire data)) (.timerFire data) (some state)
        (fun now => match timerItem? (inputCtx hooks program (some state) (.timerFire data)) now data.occurrence with
          | none => .error (.rejected "unknown-timer")
          | some item => fireItem hooks (inputCtx hooks program (some state) (.timerFire data)) item (.timer data.logicalTimeMs) now) =
        .error (.rejected code) := by
      apply onRunning_rejects
      intro s agrees
      have items : ∀ {α : Type} (detail : WaitView → Option α),
          item? (inputCtx hooks program (some state) (.timerFire data)) s data.occurrence detail = none := itemNone s agrees
      simp [timerItem?_eq, items]
    exact rejected_jobRun fired
  · rw [step_eq]
    apply rejected_effectContinuation
    intro reported addressed
    apply onRunning_rejects
    intro s agrees
    have items : ∀ {α : Type} (detail : WaitView → Option α),
        item? (inputCtx hooks program (some state) (.effectResult data)) s data.occurrence detail = none := itemNone s agrees
    simp only [inputCtx] at items
    simp [deliverEffectResult_eq, addressed, items]

/-- An input submitting values `admitValues` refuses, a start's variables or a variable command's values, is rejected
whatever the hooks and the before-state: the values are admitted before any hook or lookup runs. -/
theorem step_refusesValues {hooks : Hooks} {program : Program} {before : Option State} {input : Input}
    {values : List (String × Value)} {failure : Failure}
    (submits : (∃ payload : StartInput, input = .start payload ∧ payload.variables = values) ∨
      ∃ payload : CommandInput, input = .command payload ∧ ∃ isLocal, payload.action = .setVariables values isLocal)
    (refused : admitValues program.options.bounds (values.map (·.2)) = .error failure) :
    ∃ code, step hooks program before input = .error (.rejected code) := by
  have rejected := Laws.State.admitValues_error refused
  subst rejected
  rcases submits with ⟨payload, rfl, rfl⟩ | ⟨payload, rfl, isLocal, action⟩
  · rw [step_eq]
    cases before with
    | some _ => exact ⟨_, rfl⟩
    | none => exact ⟨"value-outside-domain", by simp [admittedStartsFired_eq, issuerContext_program, refused,
        SeqRight.seqRight, bind, Except.bind]⟩
  · rw [step_eq]
    cases before with
    | none => exact ⟨_, by dsimp only; rw [onRunning_eq]⟩
    | some state =>
      refine onRunning_rejects fun s _ => ⟨"value-outside-domain", ?_⟩
      rw [command_eq]
      simp [action, withTakeOrder_program, issuerContext_program, refused, SeqRight.seqRight, Except.bind]

/-- A committed general cancellation ran the transition an incident's cancellation runs. -/
theorem cancelInstance_ok {hooks : Hooks} {ctx : Ctx} {data : CancelInstanceInput} {state after : State}
    (ran : cancelInstance hooks ctx data state = .ok after) : hooks.cancelIncidentProcess ctx state = .ok after := by
  unfold cancelInstance at ran
  repeat' split at ran
  all_goals first
    | (simp at ran; done)
    | exact ran

theorem command_ok {hooks : Hooks} {ctx : Ctx} {data : CommandInput} {state after : State}
    (ran : command hooks ctx data state = .ok after) : Commands hooks ctx state after := by
  rw [command_eq] at ran
  cases subject : data.subject with
  | processInstance id =>
    cases action : data.action with
    | setVariables values isLocal =>
      simp only [subject, action] at ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      split at ran
      · simp at ran
      · exact .write (Except.ok.inj ran).symm
    | removeVariables names isLocal =>
      simp only [subject, action] at ran
      split at ran
      · simp at ran
      · exact .remove (Except.ok.inj ran).symm
    | completeUserTask _ | retryIncident _ _ _ | cancelIncidentProcess _ | raiseError _ _ _
    | raiseEscalation _ _ | suspend | activate | setJobDuedate _ _ | recalculateJobDuedate _ | deleteJob
    | createIncident _ _ _ | resolveIncident _ | updateUserTask _ | migrate _ => simp [subject, action] at ran
    | modify _ _ _ _ =>
      simp only [subject, action] at ran
      (repeat' split at ran) <;> simp at ran
  | occurrence ref =>
    cases action : data.action with
    | completeUserTask values =>
      simp only [subject, action] at ran
      cases found : item? ctx state ref (·.userTask) with
      | none => simp [found] at ran
      | some item =>
        simp only [found] at ran
        split at ran
        · exact .completeUserTask (Laws.Hooks.item?_mem found) (Laws.Hooks.item?_view found) ‹_› ran
        · simp at ran
    | retryIncident generation retries dueMs =>
      simp only [subject, action] at ran
      split at ran
      · simp at ran
      · rename_i found
        have member := Laws.Hooks.itemDetail?_mem found
        repeat' split at ran
        all_goals first
          | (simp at ran; done)
          | exact .retryIncident member ‹_› ran
          | exact .retryJob member ran
    | cancelIncidentProcess generation =>
      simp only [subject, action] at ran
      split at ran
      · simp at ran
      · repeat' split at ran
        all_goals first
          | (simp at ran; done)
          | exact .cancelIncidentProcess ran
    | setVariables values isLocal =>
      simp only [subject, action] at ran
      obtain ⟨_, _, ran⟩ := bind_ok ran
      split at ran
      · simp at ran
      · split at ran
        · split at ran <;> simp at ran
        · split at ran
          · simp at ran
          · exact .write (Except.ok.inj ran).symm
    | removeVariables names isLocal =>
      simp only [subject, action] at ran
      split at ran
      · simp at ran
      · split at ran
        · split at ran <;> simp at ran
        · split at ran
          · simp at ran
          · exact .remove (Except.ok.inj ran).symm
    | raiseError code message variables =>
      simp only [subject, action] at ran
      split at ran <;> simp at ran
    | raiseEscalation code variables =>
      simp only [subject, action] at ran
      split at ran <;> simp at ran
    | modify instructions skipCustomListeners skipIoMappings cancellationSourceExternal =>
      simp only [subject, action] at ran
      (repeat' split at ran) <;> simp at ran
    | setJobDuedate _ _ | recalculateJobDuedate _ | deleteJob | createIncident _ _ _ | resolveIncident _ =>
      simp only [subject, action] at ran
      repeat' split at ran
      all_goals simp at ran
    | migrate plan => simp [subject, action] at ran
    | suspend | activate =>
      simp only [subject, action] at ran
      split at ran <;> simp at ran
    | updateUserTask update =>
      simp only [subject, action] at ran
      split at ran
      · simp at ran
      · rename_i found
        exact .updateUserTask (Laws.Hooks.itemDetail?_mem found) (Laws.Hooks.itemDetail?_view found) ran

theorem deliverEffectResult_ok {hooks : Hooks} {ctx : Ctx} {data : EffectInput} {state after : State}
    (ran : deliverEffectResult hooks ctx data state = .ok after) :
    ∃ item ∈ itemList state.openItems, item.kind.view.effect.isSome = true ∧ ∃ result,
      hooks.effectResult ctx item data.outcome state = .ok result ∧
        (after = result ∨ offerBegun hooks ctx result = .ok after) := by
  rw [deliverEffectResult_eq] at ran
  split at ran
  · simp at ran
  · split at ran
    · simp at ran
    · rename_i item found _
      split at ran
      · exact ⟨_, Laws.Hooks.item?_mem found, Laws.Hooks.item?_view found, after, ran, .inl rfl⟩
      cases resulted : hooks.effectResult ctx item data.outcome state with
      | error => simp [resulted, bind, Except.bind] at ran
      | ok result =>
        simp only [resulted, bind, Except.bind] at ran
        exact ⟨_, Laws.Hooks.item?_mem found, Laws.Hooks.item?_view found, result, resulted, .inr ran⟩

/-! ## Which hook a fired item goes to -/

/-- A fired item that holds no job and stands off an Activity goes to `Hooks.trigger`. -/
theorem fireItem_trigger {hooks : Hooks} {ctx : Ctx} {item : OpenItem} {fired : Fired} {state : State}
    (unjobbed : item.kind.view.job = none) (unactive : (ctx.program.element? item.element).bind (·.activity?) = none) :
    fireItem hooks ctx item fired state = hooks.trigger ctx item fired state := by
  rw [fireItem_eq, unjobbed, unactive]
  rfl

/-- One at an Activity goes to `Hooks.triggerActivity`. -/
theorem fireItem_activity {hooks : Hooks} {ctx : Ctx} {item : OpenItem} {fired : Fired} {state : State} {header : Header}
    {payload : ActivityPayload} (unjobbed : item.kind.view.job = none)
    (active : (ctx.program.element? item.element).bind (·.activity?) = some (header, payload)) :
    fireItem hooks ctx item fired state = hooks.triggerActivity ctx header payload item fired state := by
  rw [fireItem_eq, unjobbed, active]
  rfl

end Kernel.Laws.Step
