module

public import Kernel.Laws.Step

/-! # Proofs of the step: `Step.step` with its settler a parameter

`stepWith settler` is `Step.step`'s text with `Step.settleFrom` at the closure's bounds replaced by `settler`, so a
statement over every schedule of a whole input reads one function, and `step_with` ties it to the kernel's own: a change
to `Step.step` or `Step.onRunning` that the copy misses breaks that theorem. It lives under an owner of `Input` (guard 1),
and the theorem rewrites with `Laws.Step.step_eq` and `Laws.Step.onRunning_eq`, reducing nothing of `Step` (guard 6):
after the rewrite, unfolding `stepWith` and `kernelSettler`, the two sides differ only in the match auxiliaries of the
Timer arm's `match timerItem? …`, `Laws.Step.step_eq.match_3` and `stepWith.match_3`, and are the same term once those
two are expanded (`Eq.refl` at reducible transparency). Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Step

open Kernel Kernel.Step

/-- What settles a closure: from the context, the closure's first unit, the state the input's micro-step began on and
the one it left. -/
abbrev Settler := Ctx → UnitKey → State → State → Except Failure (State × RunLog)

/-- `Step.onRunning` with its settler a parameter. -/
def onRunningWith (settler : Settler) (hooks : Hooks) (ctx : Ctx) (input : Input) (before : Option State)
    (transition : State → Outcome) : Outcome :=
  match before with
  | none => .error (.rejected "instance-not-started")
  | some state =>
    if !state.status.isRunning then .error (.rejected "instance-not-running")
    else do
      let (tag, at?, _) := inputHead input
      let start ← advanceClock at? { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
      admitHead hooks ctx tag
      let unit := UnitKey.ofRoot .input
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule start
        (settler ctx unit start (← microStep hooks ctx unit (.input tag) none State.root transition start))

/-- `Step.step` with its settler a parameter. -/
def stepWith (settler : Settler) (hooks : Hooks) (program : Program) (before : Option State) (input : Input) : Outcome :=
  let ctx := { issuerContext hooks program (inputHead input).2.2.2 (inputAnswers input) with
    conditionChoices := (inputHead input).2.2.1 }
  match input with
  | .start payload =>
    match before with
    | some _ => .error (.rejected "instance-already-started")
    | none => do
      let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
      let initial ← advanceClock payload.atMs
        ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch
          (.ofRoot .seed))
      admitHead hooks ctx .start
      let unit := UnitKey.ofRoot .input
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule initial
        (settler ctx unit initial (← microStep hooks ctx unit
        (.input .start) (some start) State.root (beginRoot hooks ctx start payload.trigger)
        initial))
  | .command data =>
    let ctx := withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
    onRunningWith settler hooks ctx input before (command hooks ctx data)
  | .deliver data =>
    let ctx := withTakeOrder ctx before .lastFirst (deliveredResumed? hooks ctx data)
    onRunningWith settler hooks ctx input before fun state => do
      let (item, fired) ← hooks.delivered ctx data state
      fireItem hooks ctx item fired state
  | .timerFire data =>
    let ctx := withTakeOrder ctx before .lastFirst fun state => (timerItem? ctx state data.occurrence).bind (firedResumed? ctx state)
    let fired := onRunningWith settler hooks ctx input before fun state =>
      match timerItem? ctx state data.occurrence with
      | none => .error (.rejected "unknown-timer")
      | some item => fireItem hooks ctx item (.timer data.logicalTimeMs) state
    jobRun ctx.program.options.continuationFailure fired fun _ => onRunningWith settler hooks ctx input before (jobFailure hooks ctx data)
  | .effectResult data =>
    let ctx := withTakeOrder ctx before .declared (effectResumed? ctx · data)
    effectContinuation ctx data fun data =>
      onRunningWith settler hooks ctx (.effectResult data) before (deliverEffectResult hooks ctx data)
  | .cancelInstance _ => .error (.unsupported "cancel-instance")

/-- The kernel's own settler: `Step.settleFrom` at the closure's bounds. -/
def kernelSettler (hooks : Hooks) : Settler := fun ctx => settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx)

theorem onRunning_with {hooks : Hooks} {ctx : Ctx} {input : Input} {before : Option State} {transition : State → Outcome} :
    Kernel.Step.onRunning hooks ctx input before transition = onRunningWith (kernelSettler hooks) hooks ctx input before transition := by
  rw [Laws.Step.onRunning_eq]
  simp only [onRunningWith, kernelSettler]
  split <;> simp only

/-- **The drift guard**: the kernel's step is `stepWith` its own settler. -/
theorem step_with {hooks : Hooks} {program : Program} {before : Option State} {input : Input} :
    Kernel.Step.step hooks program before input = stepWith (kernelSettler hooks) hooks program before input := by
  rw [Laws.Step.step_eq]
  unfold stepWith
  cases input <;> cases before <;> simp only [onRunning_with, kernelSettler]
  all_goals (delta Laws.Step.step_eq.match_3 stepWith.match_3; with_reducible exact Eq.refl _)

end Kernel.Proofs.Step
