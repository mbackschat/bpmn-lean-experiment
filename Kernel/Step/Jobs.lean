module

public import Kernel.Hooks

/-! # Step: job failures

How the failure of an input's closure becomes the input's outcome where CIB runs the work in a job rather than in
the command: past a transaction boundary (`deferred`), in a job's or a Timer's firing (`jobRun`) and in the
continuation an effect result reaches (`effectContinuation`); and the transition a failed job or Timer item commits
(`jobFailure`). `Kernel.Step` applies them; none matches a guarded type.
-/

public section

namespace Kernel.Step

/-- `outcome`, unless it rolls back or fails with a `model` cause after `state` crossed a transaction boundary: CIB
commits an input at the boundary and runs the rest in a job, which alone fails (`ExecutionEntity#performOperation`,
CIB-EXT-0027). Rolling the whole input back would be wrong and the kernel does not split it, so the outcome is
`unsupported`. An `invariant` failure is a kernel defect CIB has no counterpart for, never that limitation, so it passes
unchanged. The kernel's one reader of a `SemanticCause`. -/
def deferred (program : Program) (state : State) (outcome : Outcome) : Outcome :=
  match outcome with
  | .error (.rolledBack _) | .error (.semanticFailure .model _) =>
    -- dynamic-only(mechanism PLAN:J): whether a closure fails after it crossed a boundary depends on the run's data and order
    if crossed program state then .error (.unsupported "async-boundary-failure") else outcome
  -- A request is no outcome yet: the host answers it and runs the input again, whose outcome this then reads.
  | .error (.semanticFailure .invariant _) | .error (.rejected _ _) | .error (.unsupported _) | .error (.request _)
    | .ok _ => outcome

/-- `outcome` of a firing of an asynchronous continuation's job (PLAN:J design D) or of a Timer, which CIB fires in a
job too (`TimerEntity` is a `JobEntity`), which `fail` fails instead under `ContinuationFailure.incident` when the run
rolls back or fails with a `model` cause: CIB's job executor rolls the job's command back and lowers its retries in a
command of its own (`FailedJobListener`, `DefaultJobRetryCmd.java:82-91`). Under `.rolledBack` the firing is
`rolledBack`, the job or Timer still open at its due time, CIB's later retries outside the claim (PC-TIMER-03). -/
def jobRun (failure : ContinuationFailure) (outcome : Outcome) (fail : Unit → Outcome) : Outcome :=
  match outcome, failure with
  | .error (.rolledBack _), .incident | .error (.semanticFailure .model _), .incident => fail ()
  | .error (.rolledBack _), .rolledBack | .error (.semanticFailure .model _), .rolledBack
    | .error (.semanticFailure .invariant _), _ | .error (.rejected _ _), _ | .error (.unsupported _), _
    | .error (.request _), _ | .ok _, _ => outcome

/-- Whether CIB runs an effect result's continuation inside a job's run (`Ctx.inJob`): the effect waits for its own job,
an `asyncBefore` the kernel crossed into the effect's wait (`behind`), or it ran nested in another job's run
(`EffectDetail.inJob`), as CIB runs the delegate and what follows it in that run (`ExecuteJobHelper.java:56-64`). -/
def resultInJob (ctx : Ctx) (state : State) (occurrence : OccurrenceRef) : Bool :=
  match itemDetail? ctx state occurrence (·.effect) with
  | none => false
  | some (item, detail) =>
    detail.inJob || (state.occurrence? item.id.occurrence).any fun owner => behind ctx.program (state.keyOf owner)

/-- The transition that fails the job or Timer item a firing addresses (`Hooks.setJobRetries`): the retries and due
time its element's retry cycle gives a failed run (`failedRun`), without one a retry fewer, so its third failure opens
its incident (`JobDetail.incidentOpen`, `TimerDetail.incidentOpen`). -/
def jobFailure (hooks : Hooks) (ctx : Ctx) (data : TimerInput) (state : State) : Outcome :=
  let fail (item : OpenItem) (retries : Option Nat) : Outcome :=
    match failedRun ctx.program.options.defaultJobRetries (retryCycleOf ctx.program item.element) retries state.logicalTimeMs with
    -- dynamic-only(mechanism PLAN:J): the run's due time counts from the input's logical time
    | none => .error (.unsupported "job-retry-due")
    | some (left, dueMs) => hooks.setJobRetries ctx item left dueMs state
  match itemDetail? ctx state data.occurrence (·.job), itemDetail? ctx state data.occurrence (·.timer) with
  | some (item, job), _ => fail item job.retries
  | none, some (item, timer) => fail item timer.retries
  | none, none => .error (.rejected "unknown-job")

/-- A continuation an effect result reaches that cannot go on rolls back, or fails with a `model` cause; under a profile
selecting the job-failure reading (`ContinuationFailure.incident`, CIB-EXT-0026, the boundary of CIB-INT-0003) it
instead turns the effect into a technical failure, the path a real job's retry and incident follow, as `jobRun` does:
CIB's job executor fails the job for any exception of its command (`ExecuteJobHelper.java:56-64`). -/
def effectContinuation (ctx : Ctx) (data : EffectInput) (run : EffectInput → Outcome) : Outcome :=
  match run data, ctx.program.options.continuationFailure, data.outcome with
  | .error (.rolledBack _), .incident, .success _ | .error (.semanticFailure .model _), .incident, .success _ =>
    run { data with outcome := .technicalFailure none }
  | .error (.rolledBack _), .incident, .businessFailure _ _ _
    | .error (.semanticFailure .model _), .incident, .businessFailure _ _ _ =>
    run { data with outcome := .technicalFailure none }
  | result, _, _ => result

end Kernel.Step
