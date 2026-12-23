module

public import Kernel.Laws.Step.Inputs

/-! # Laws of the step: where an input's closure begins

`inputOpening` is what `Step.step` runs of an input before its closure settles, and `step_opening` that `Step.step` is that
prefix, the kernel's own settling and the commit. So a statement over the closures of attempted inputs speaks of the starts
the kernel reaches and of no other. Under `ContinuationFailure.rolledBack` an input is attempted once: no failed job or effect runs a second transition
(`Step.jobRun`, `Step.effectContinuation`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- The transition an input runs on a running instance, as `Step.step` hands it to `Step.onRunning`; none for a start,
which runs on a fresh instance, or a general cancellation, which the kernel refuses. -/
def transitionOf (hooks : Hooks) (ctx : Ctx) : Input → Option (State → Outcome)
  | .start _ | .cancelInstance _ => none
  | .command data => some (command hooks ctx data)
  | .deliver data => some fun state => do
      let (item, fired) ← hooks.delivered ctx data state
      fireItem hooks ctx item fired state
  | .timerFire data => some fun state =>
      match timerItem? ctx state data.occurrence with
      | none => .error (.rejected "unknown-timer")
      | some item => fireItem hooks ctx item (.timer data.logicalTimeMs) state
  | .effectResult data => some (deliverEffectResult hooks ctx data)

/-- A running instance as an input finds it: its per-input record emptied and its closure stamp taken, as
`Step.onRunning` does before it advances the clock. -/
def refreshed (state : State) : State :=
  { state with
      journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := []
      completionBase := state.nextOrder }

/-- What a running instance runs of `input`, whose transition is `transition`, before its closure settles. -/
def runningOpening (hooks : Hooks) (ctx : Ctx) (input : Input) (transition : State → Outcome) (state : State) :
    Except Failure (State × State) :=
  if !state.status.isRunning then .error (.rejected "instance-not-running")
  else do
    let start ← advanceClock (inputHead input).2.1 (refreshed state)
    admitHead hooks ctx (inputHead input).1 (inputHead input).2.2.2.2
    return (start, ← microStep hooks ctx (.ofRoot .input) (.input (inputHead input).1) none State.root transition start)

/-- What `Step.step` runs of `input` before its closure settles: the state the input's micro-step runs on, and the one it
leaves, where the closure begins. -/
def inputOpening (hooks : Hooks) (program : Program) (before : Option State) (input : Input) : Except Failure (State × State) :=
  let ctx := inputCtx hooks program before input
  match input with
  | .start payload =>
    match before with
    | some _ => .error (.rejected "instance-already-started")
    | none => do
      let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
      let initial ← advanceClock payload.atMs
        ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch (.ofRoot .seed))
      admitHead hooks ctx .start payload.transients
      return (initial, ← microStep hooks ctx (.ofRoot .input) (.input .start) (some start) State.root
        (beginRoot hooks ctx start payload.trigger) initial)
  | .cancelInstance data => (cancelInstance data).bind fun state => .ok (state, state)
  | input =>
    match before with
    | none => .error (.rejected "instance-not-started")
    | some state =>
      match transitionOf hooks ctx input with
      | none => .error (.rejected "instance-not-started")
      | some transition => runningOpening hooks ctx input transition state

/-- What `Step.step` makes of a settled closure: the commit, and the identities it may publish checked. -/
def closing (program : Program) (clocked : State) (settled : Except Failure (State × RunLog)) : Outcome :=
  boundIdentities program.options.bounds.instanceIdentityBytes =<< orderJournal program.options.branchSchedule clocked settled

/-- What the kernel's own order makes of the closure that begins at `start`. -/
def settling (hooks : Hooks) (ctx : Ctx) (clocked start : State) : Except Failure (State × RunLog) :=
  settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) (.ofRoot .input) clocked start

/-- A failed closure fails its input alike. -/
theorem closing_error {program : Program} {clocked : State} {failure : Failure} : closing program clocked (.error failure) = .error failure := by
  unfold closing; rw [orderJournal_error]; rfl

theorem onRunning_opening {hooks : Hooks} {ctx : Ctx} {input : Input} {before : Option State} {transition : State → Outcome} :
    onRunning hooks ctx input before transition =
      ((match before with
        | some state => runningOpening hooks ctx input transition state
        | none => .error (.rejected "instance-not-started") : Except Failure (State × State)).bind fun (clocked, start) =>
          closing ctx.program clocked (settling hooks ctx clocked start)) := by
  rw [onRunning_eq]
  cases before with
  | none => rfl
  | some state =>
    dsimp only
    unfold runningOpening
    split
    · rfl
    · simp only [bind, Except.bind, pure, Except.pure, closing, settling, refreshed]
      cases advanceClock (inputHead input).2.1 { state with
          journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := []
          completionBase := state.nextOrder } with
      | error => rfl
      | ok clocked =>
        dsimp only
        cases admitHead hooks ctx (inputHead input).1 (inputHead input).2.2.2.2 with
        | error => rfl
        | ok =>
          dsimp only
          cases microStep hooks ctx (.ofRoot .input) (.input (inputHead input).1) none State.root transition clocked <;> rfl

/-- A start's prefix, settling and commit, under any context of the program. -/
theorem start_opening {hooks : Hooks} {ctx : Ctx} {program : Program} {payload : StartInput} (named : ctx.program = program) :
    (do
      let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
      let initial ← advanceClock payload.atMs
        ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch (.ofRoot .seed))
      admitHead hooks ctx .start payload.transients
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule initial
        (settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) (.ofRoot .input) initial (← microStep hooks ctx (.ofRoot .input)
          (.input .start) (some start) State.root (beginRoot hooks ctx start payload.trigger) initial)) : Outcome) =
      (do
        let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
        let initial ← advanceClock payload.atMs
          ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch (.ofRoot .seed))
        admitHead hooks ctx .start payload.transients
        return (initial, ← microStep hooks ctx (.ofRoot .input) (.input .start) (some start) State.root
          (beginRoot hooks ctx start payload.trigger) initial) : Except Failure (State × State)).bind fun (clocked, start) =>
        closing program clocked (settling hooks ctx clocked start) := by
  subst named
  simp only [bind, Except.bind, pure, Except.pure, closing, settling]
  cases admittedStartsFired hooks ctx payload with
  | error => rfl
  | ok fired =>
    dsimp only
    cases chooseStart payload.startEvent fired with
    | error => rfl
    | ok element =>
      dsimp only
      cases advanceClock payload.atMs ((State.initial payload.instanceId (startVariables ctx.program payload)
          payload.businessKey).queueBatch (.ofRoot .seed)) with
      | error => rfl
      | ok clocked =>
        dsimp only
        cases admitHead hooks ctx .start payload.transients with
        | error => rfl
        | ok =>
          dsimp only
          cases microStep hooks ctx (.ofRoot .input) (.input .start) (some element)
            State.root (beginRoot hooks ctx element payload.trigger) clocked <;> rfl

/-- **`Step.step` is its opening, the kernel's settling and the commit**, where a failed job's or effect's run is rolled
back and not run again. -/
theorem step_opening {hooks : Hooks} {program : Program} {before : Option State} {input : Input}
    (rolled : program.options.continuationFailure = .rolledBack) :
    step hooks program before input = (inputOpening hooks program before input).bind fun (clocked, start) =>
      closing program clocked (settling hooks (inputCtx hooks program before input) clocked start) := by
  have named : ∀ input, (inputCtx hooks program before input).program = program := fun _ => inputCtx_program
  rw [step_eq]
  cases input with
  | start payload =>
    unfold inputOpening
    cases before with
    | some state => rfl
    | none =>
      exact start_opening (ctx := inputCtx hooks program none (.start payload)) inputCtx_program
  | cancelInstance data =>
    obtain ⟨failure, refused⟩ := cancelInstance_refused data
    unfold inputOpening
    simp only [refused, Except.bind]
  | command data =>
    refine (onRunning_opening (hooks := hooks) (ctx := inputCtx hooks program before (.command data))
      (input := .command data)).trans ?_
    rw [named]; unfold inputOpening transitionOf; cases before <;> rfl
  | deliver data =>
    refine (onRunning_opening (hooks := hooks) (ctx := inputCtx hooks program before (.deliver data))
      (input := .deliver data)).trans ?_
    rw [named]; unfold inputOpening transitionOf; cases before <;> rfl
  | timerFire data =>
    have once : (inputCtx hooks program before (.timerFire data)).program.options.continuationFailure = .rolledBack := by
      rw [named]; exact rolled
    show jobRun (inputCtx hooks program before (.timerFire data)).program.options.continuationFailure _ _ = _
    rw [once, jobRun_rolledBack]
    refine (onRunning_opening (hooks := hooks) (ctx := inputCtx hooks program before (.timerFire data))
      (input := .timerFire data)).trans ?_
    rw [named]; unfold inputOpening transitionOf; cases before <;> rfl
  | effectResult data =>
    have once : (inputCtx hooks program before (.effectResult data)).program.options.continuationFailure = .rolledBack := by
      rw [named]; exact rolled
    show effectContinuation (inputCtx hooks program before (.effectResult data)) data _ = _
    rw [effectContinuation_rolledBack once]
    refine (onRunning_opening (hooks := hooks) (ctx := inputCtx hooks program before (.effectResult data))
      (input := .effectResult data)).trans ?_
    rw [named]; unfold inputOpening transitionOf; cases before <;> rfl

/-- What a committed opening is made of: a start's begin on the fresh instance, or a running instance's transition. -/
inductive Opened (hooks : Hooks) (program : Program) : Option State → Input → State → State → Prop where
  | start {payload : StartInput} {fired : List ElementId} {element : ElementId} {clocked start : State} :
      admittedStartsFired hooks (inputCtx hooks program none (.start payload)) payload = .ok fired →
      chooseStart payload.startEvent fired = .ok element →
      advanceClock payload.atMs ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch
        (.ofRoot .seed)) = .ok clocked →
      microStep hooks (inputCtx hooks program none (.start payload)) (.ofRoot .input) (.input .start) (some element) State.root
        (beginRoot hooks (inputCtx hooks program none (.start payload)) element payload.trigger) clocked = .ok start →
      Opened hooks program none (.start payload) clocked start
  | running {before clocked start : State} {input : Input} {transition : State → Outcome} : before.status = .running →
      RunsTransition hooks (inputCtx hooks program (some before) input) transition →
      advanceClock (inputHead input).2.1 (refreshed before) = .ok clocked →
      microStep hooks (inputCtx hooks program (some before) input) (.ofRoot .input) (.input (inputHead input).1) none State.root
        transition clocked = .ok start →
      Opened hooks program (some before) input clocked start

/-- The transition of an input is one a committed input runs. -/
theorem transitionOf_runs {hooks : Hooks} {ctx : Ctx} {input : Input} {transition : State → Outcome}
    (named : transitionOf hooks ctx input = some transition) : RunsTransition hooks ctx transition := by
  unfold transitionOf at named
  cases input with
  | start | cancelInstance => cases named
  | command data => cases named; exact .inl ⟨data, rfl⟩
  | effectResult data => cases named; exact .inr (.inl ⟨data, rfl⟩)
  | deliver data =>
    cases named
    refine .inr (.inr (.inr fun state after ran => ?_))
    obtain ⟨⟨item, fired⟩, picked, ran⟩ := bind_ok ran
    exact ⟨item, fired, .inr ⟨data, picked⟩, ran⟩
  | timerFire data =>
    cases named
    refine .inr (.inr (.inr fun state after ran => ?_))
    dsimp only at ran
    split at ran
    · cases ran
    · rename_i item found
      rw [timerItem?_eq] at found
      exact ⟨item, _, .inl ⟨item?_orElse3_mem found, _, rfl⟩, ran⟩

theorem runningOpening_ok {hooks : Hooks} {ctx : Ctx} {input : Input} {transition : State → Outcome} {before clocked start : State}
    (opened : runningOpening hooks ctx input transition before = .ok (clocked, start)) : before.status = .running ∧
      advanceClock (inputHead input).2.1 (refreshed before) = .ok clocked ∧
      microStep hooks ctx (.ofRoot .input) (.input (inputHead input).1) none State.root transition clocked = .ok start := by
  unfold runningOpening at opened
  split at opened
  · cases opened
  · rename_i running
    obtain ⟨first, advanced, opened⟩ := bind_ok opened
    obtain ⟨_, _, opened⟩ := bind_ok opened
    obtain ⟨moved, stepped, opened⟩ := bind_ok opened
    cases opened
    exact ⟨by simpa using running, advanced, stepped⟩

theorem inputOpening_ok {hooks : Hooks} {program : Program} {before : Option State} {input : Input} {clocked start : State}
    (opened : inputOpening hooks program before input = .ok (clocked, start)) : Opened hooks program before input clocked start := by
  have run : ∀ {state transition}, transitionOf hooks (inputCtx hooks program (some state) input) input = some transition →
      runningOpening hooks (inputCtx hooks program (some state) input) input transition state = .ok (clocked, start) →
      Opened hooks program (some state) input clocked start := fun named opened => by
    obtain ⟨running, advanced, stepped⟩ := runningOpening_ok opened
    exact .running running (transitionOf_runs named) advanced stepped
  unfold inputOpening at opened
  cases input with
  | start payload =>
    cases before with
    | some => cases opened
    | none =>
      obtain ⟨fired, admitted, opened⟩ := bind_ok opened
      obtain ⟨element, chosen, opened⟩ := bind_ok opened
      obtain ⟨first, advanced, opened⟩ := bind_ok opened
      obtain ⟨_, _, opened⟩ := bind_ok opened
      obtain ⟨moved, stepped, opened⟩ := bind_ok opened
      cases opened
      exact .start admitted chosen advanced stepped
  | cancelInstance data =>
    obtain ⟨failure, refused⟩ := cancelInstance_refused data
    simp only [refused, Except.bind] at opened
    cases opened
  | command | deliver | timerFire | effectResult =>
    cases before with
    | none => cases opened
    | some => exact run rfl opened

end Kernel.Laws.Step
