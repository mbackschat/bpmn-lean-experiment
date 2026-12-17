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

/-- The code of a stop that fails a job's run (`jobRun`, `effectContinuation`) and that a transaction boundary turns
unsupported (`deferred`): a rollback or a `model` failure, `none` for any other stop. An `invariant` failure is a kernel
defect CIB has no counterpart for; a request is no outcome yet, since the host answers it and runs the input again. The
kernel's one reader of a `SemanticCause`. -/
def jobFailure? : Halt → Option String
  | .rolledBack code | .semanticFailure .model code => some code
  | .semanticFailure .invariant _ | .rejected _ _ | .unsupported _ | .request _ => none

/-- `outcome`, unless it rolls back or fails with a `model` cause after `state` crossed a transaction boundary: CIB
commits an input at the boundary and runs the rest in a job, which alone fails (`ExecutionEntity#performOperation`,
CIB-EXT-0027). Rolling the whole input back would be wrong and the kernel does not split it, so the outcome is
`unsupported`; any other stop passes unchanged (`jobFailure?`). -/
def deferred (program : Program) (state : State) (outcome : Outcome) : Outcome :=
  match outcome with
  | .error halt =>
    -- dynamic-only(mechanism CIB-LIM-0139): whether a closure fails after it crossed a boundary depends on the run's data and order
    if (jobFailure? halt).isSome && crossed program state then .error (.unsupported "async-boundary-failure") else outcome
  | .ok _ => outcome

/-- `outcome` of a firing of an asynchronous continuation's job (PLAN:J design D) or of a Timer, which CIB fires in a
job too (`TimerEntity` is a `JobEntity`), which `fail` fails instead under `ContinuationFailure.incident` when the run
rolls back or fails with a `model` cause (`jobFailure?`): CIB's job executor rolls the job's command back and lowers its
retries in a command of its own (`FailedJobListener`, `DefaultJobRetryCmd.java:82-91`), keeping the failure, whose code
`fail` takes. Under `.rolledBack` the firing is `rolledBack`, the job or Timer still open at its due time, CIB's later
retries outside the claim (PC-TIMER-03). -/
def jobRun (failure : ContinuationFailure) (outcome : Outcome) (fail : String → Outcome) : Outcome :=
  match outcome, failure with
  | .error halt, .incident =>
    match jobFailure? halt with
    | some code => fail code
    | none => outcome
  | .error _, .rolledBack | .ok _, _ => outcome

/-- The transition that fails the job or Timer item a firing addresses (`Hooks.setJobRetries`): the retries and due
time its element's retry cycle gives a failed run (`failedRun`), without one a retry fewer, so its third failure opens
its incident (`JobDetail.incidentOpen`, `TimerDetail.incidentOpen`), and the failure `code` of the run at the input's
time. -/
def jobFailure (hooks : Hooks) (ctx : Ctx) (data : TimerInput) (code : String) (state : State) : Outcome :=
  let fail (item : OpenItem) (retries : Option Nat) : Outcome :=
    match failedRun ctx.program.options.defaultJobRetries (retryCycleOf ctx.program item) retries state.logicalTimeMs with
    -- dynamic-only(capacity): the next run's due time passes `Timer.maxDeadlineMs`, counted from the input's logical time
    | none => .error (.unsupported "job-retry-due")
    | some (left, dueMs) =>
      hooks.setJobRetries ctx item left (some { dueMs, failure := { code, atMs := state.logicalTimeMs } }) state
  match itemDetail? ctx state data.occurrence (·.job), itemDetail? ctx state data.occurrence (·.timer) with
  | some (item, job), _ => fail item job.retries
  | none, some (item, timer) => fail item timer.retries
  | none, none => .error (.rejected "unknown-job")

/-- Whether a failed continuation of `data` runs again as a technical failure: under `ContinuationFailure.incident`, for a
result that is not one already. -/
def failsEffect (ctx : Ctx) (data : EffectInput) : Bool :=
  match ctx.program.options.continuationFailure, data.outcome with
  | .incident, .success _ | .incident, .businessFailure _ _ _ => true
  | .incident, .technicalFailure _ | .incident, .unsupported _ | .rolledBack, _ => false

/-- A continuation an effect result reaches that cannot go on rolls back, or fails with a `model` cause (`jobFailure?`);
under a profile selecting the job-failure reading (`ContinuationFailure.incident`, CIB-EXT-0026, the boundary of
CIB-INT-0003) it instead turns the effect into a technical failure, the path a real job's retry and incident follow, as
`jobRun` does: CIB's job executor fails the job for any exception of its command (`ExecuteJobHelper.java:56-64`). -/
def effectContinuation (ctx : Ctx) (data : EffectInput) (run : EffectInput → Outcome) : Outcome :=
  match run data with
  | .error halt =>
    if (jobFailure? halt).isSome && failsEffect ctx data then run { data with outcome := .technicalFailure none }
    else .error halt
  | .ok after => .ok after

end Kernel.Step
