module

public import Kernel.Hooks

/-! # Step: job failures

How the failure of an input's closure becomes the input's outcome where CIB runs the work in a job rather than in
the command: past a transaction boundary (`deferred`), in a timer firing (`timerJob`) and in the continuation an
effect result reaches (`effectContinuation`); and the transition a failed job item commits (`jobFailure`).
`Kernel.Step` applies them; none matches a guarded type.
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

/-- `outcome` of a timer firing. CIB fires a timer in a job, whose failure lowers its retries and ends in an incident,
never the rollback of a command (EXPRESSION-SEMANTICS-SPEC, failure outcomes per stimulus). Under
`ContinuationFailure.rolledBack` the firing is `rolledBack` with the state before it, the Timer still open at its
deadline: CIB's later retries are outside the claim, as for an effect result (PC-TIMER-03). Under `.incident` no row
models a timer job's retries and incident, so the firing is `unsupported`: a cycle Timer's failed job would need a
failed-job item beside its continuing wait (`RepeatingFailedJobListener.java:57-72`), which J's current step does not
open (R7). -/
def timerJob (failure : ContinuationFailure) (outcome : Outcome) : Outcome :=
  match outcome, failure with
  | .error (.rolledBack _), .incident =>
    -- dynamic-only(mechanism PLAN:J): whether a firing's closure rolls back depends on the run's data
    .error (.unsupported "timer-job-failure")
  | .error (.rolledBack _), .rolledBack => outcome
  | .error (.rejected _ _), _ | .error (.semanticFailure _ _), _ | .error (.unsupported _), _ | .error (.request _), _
    | .ok _, _ => outcome

/-- `outcome` of a firing of an asynchronous continuation's job (PLAN:J design D), which `fail` fails instead under
`ContinuationFailure.incident` when the run rolls back or fails with a `model` cause: CIB's job executor rolls the
job's command back and lowers its retries in a command of its own (`FailedJobListener`, `DefaultJobRetryCmd.java:82-91`).
Under `.rolledBack` the firing is `rolledBack`, the job still open, as a Timer's firing is (`timerJob`). -/
def jobRun (failure : ContinuationFailure) (outcome : Outcome) (fail : Unit → Outcome) : Outcome :=
  match outcome, failure with
  | .error (.rolledBack _), .incident | .error (.semanticFailure .model _), .incident => fail ()
  | .error (.rolledBack _), .rolledBack | .error (.semanticFailure .model _), .rolledBack
    | .error (.semanticFailure .invariant _), _ | .error (.rejected _ _), _ | .error (.unsupported _), _
    | .error (.request _), _ | .ok _, _ => outcome

/-- The retries CIB gives a job it creates (`JobEntity.java:69`, `DEFAULT_RETRIES`), under the default failed-job
handling the profile environment pins (CIB-CFG-0008), which no retry cycle changes (`job.retryCycle`). -/
def defaultJobRetries : Nat := 3

/-- The transition that fails the job item a firing addresses (`Hooks.setJobRetries`): one retry fewer, counted from
`defaultJobRetries` before its first failure, so its third failure opens its incident (`JobDetail.incidentOpen`). -/
def jobFailure (hooks : Hooks) (ctx : Ctx) (data : TimerInput) (state : State) : Outcome :=
  match itemDetail? ctx state data.occurrence (·.job) with
  | none => .error (.rejected "unknown-job")
  | some (item, job) => hooks.setJobRetries ctx item job (job.retries.getD defaultJobRetries - 1) state

/-- A continuation an effect result reaches that cannot go on rolls back; under a profile selecting the job-failure
reading (`ContinuationFailure.incident`, CIB-EXT-0026, the boundary of CIB-INT-0003) it instead turns the
effect into a technical failure, the path a real job's retry and incident follow. -/
def effectContinuation (ctx : Ctx) (data : EffectInput) (run : EffectInput → Outcome) : Outcome :=
  match run data, ctx.program.options.continuationFailure, data.outcome with
  | .error (.rolledBack _), .incident, .success _ => run { data with outcome := .technicalFailure none }
  | .error (.rolledBack _), .incident, .businessFailure _ _ _ => run { data with outcome := .technicalFailure none }
  | result, _, _ => result

end Kernel.Step
