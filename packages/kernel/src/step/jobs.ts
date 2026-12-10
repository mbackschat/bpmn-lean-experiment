/**
 * How the failure of an input's closure becomes the input's outcome where CIB runs the work in a job rather than in
 * the command, transcribed from `Kernel/Step/Jobs.lean`: past a transaction boundary (`deferred`), in a job's or a
 * Timer's firing (`jobRun`) and in the continuation an effect result reaches (`effectContinuation`); and the transition
 * a failed job or Timer item commits (`jobFailure`). `step.ts` applies them.
 */
import { ContinuationFailure, assertNever, type Program } from "../il/types.js";
import {
  EffectOutcomeTag, FailureTag, HaltTag, SemanticCause, failed, keyOf, occurrenceOf, type EffectInput, type OccurrenceRef,
  type OpenItem, type Outcome, type State, type TimerInput,
} from "../state.js";
import { behind, crossed, failedRun, itemDetailOf, retryCycleOf, type Ctx, type Hooks } from "../hooks.js";

/**
 * `outcome`, unless it rolls back or fails with a `Model` cause after `state` crossed a transaction boundary: CIB commits
 * an input at the boundary and runs the rest in a job, which alone fails (`ExecutionEntity#performOperation`,
 * CIB-EXT-0027). Rolling the whole input back would be wrong and the kernel does not split it, so the outcome is
 * `unsupported`. An `Invariant` failure is a kernel defect CIB has no counterpart for, never that limitation, so it passes
 * unchanged. The kernel's one reader of a `SemanticCause`.
 */
export function deferred(program: Program, state: State, outcome: Outcome): Outcome {
  if (outcome.ok) return outcome;
  // dynamic-only(mechanism PLAN:J): whether a closure fails after it crossed a boundary depends on the run's data and order
  const demoted: Outcome = crossed(program, state) ? failed(FailureTag.Unsupported, "async-boundary-failure") : outcome;
  const failure = outcome.failure;
  switch (failure.tag) {
    case FailureTag.RolledBack:
      return demoted;
    case FailureTag.SemanticFailure:
      switch (failure.cause) {
        case SemanticCause.Model:
          return demoted;
        case SemanticCause.Invariant:
          return outcome;
      }
      return assertNever(failure.cause);
    case FailureTag.Rejected:
    case FailureTag.Unsupported:
    // A request is no outcome yet: the host answers it and runs the input again, whose outcome this then reads.
    case HaltTag.Request:
      return outcome;
  }
  return assertNever(failure);
}

/**
 * A continuation an effect result reaches that cannot go on rolls back, or fails with a `Model` cause; under a profile
 * selecting the job-failure reading (`ContinuationFailure.incident`, CIB-EXT-0026, the boundary of CIB-INT-0003) it
 * instead turns the effect into a technical failure, the path a real job's retry and incident follow, as `jobRun` does:
 * CIB's job executor fails the job for any exception of its command (`ExecuteJobHelper.java:56-64`).
 */
export function effectContinuation(ctx: Ctx, data: EffectInput, run: (data: EffectInput) => Outcome): Outcome {
  const result = run(data);
  const fails = !result.ok && (result.failure.tag === FailureTag.RolledBack ||
    (result.failure.tag === FailureTag.SemanticFailure && result.failure.cause === SemanticCause.Model));
  const retried = fails &&
    ctx.program.options.continuationFailure === ContinuationFailure.Incident &&
    (data.outcome.tag === EffectOutcomeTag.Success || data.outcome.tag === EffectOutcomeTag.BusinessFailure);
  return retried ? run({ ...data, outcome: { tag: EffectOutcomeTag.TechnicalFailure, message: null } }) : result;
}

/**
 * Lean's `jobRun`: `outcome` of a firing of an asynchronous continuation's job (PLAN:J design D) or of a Timer, which CIB
 * fires in a job too (`TimerEntity` is a `JobEntity`), which `fail` fails instead under `ContinuationFailure.Incident`
 * when the run rolls back or fails with a `model` cause: CIB's job executor rolls the job's command back and lowers its
 * retries in a command of its own (`FailedJobListener`, `DefaultJobRetryCmd.java:82-91`). Under `RolledBack` the firing
 * is `rolledBack`, the job or Timer still open at its due time, CIB's later retries outside the claim (PC-TIMER-03).
 */
export function jobRun(failure: ContinuationFailure, outcome: Outcome, fail: () => Outcome): Outcome {
  if (outcome.ok || failure !== ContinuationFailure.Incident) return outcome;
  const reason = outcome.failure;
  const fails = reason.tag === FailureTag.RolledBack ||
    (reason.tag === FailureTag.SemanticFailure && reason.cause === SemanticCause.Model);
  return fails ? fail() : outcome;
}

/**
 * Lean's `resultInJob`: whether CIB runs an effect result's continuation inside a job's run (`Ctx.inJob`): the effect
 * waits for its own job, an `asyncBefore` the kernel crossed into the effect's wait (`behind`), or it ran nested in
 * another job's run (`EffectDetail.inJob`), as CIB runs the delegate and what follows it in that run
 * (`ExecuteJobHelper.java:56-64`).
 */
export function resultInJob(ctx: Ctx, state: State, occurrence: OccurrenceRef): boolean {
  const found = itemDetailOf(ctx, state, occurrence, (view) => view.effect);
  if (found === null) return false;
  if (found[1].inJob === true) return true;
  const owner = occurrenceOf(state, found[0].id.occurrence);
  return owner !== null && behind(ctx.program, keyOf(state, owner));
}

/**
 * The transition that fails the job or Timer item a firing addresses (`Hooks.setJobRetries`): the retries and due time
 * its element's retry cycle gives a failed run (`failedRun`), without one a retry fewer, so its third failure opens its
 * incident (`jobIncidentOpen`, `timerIncidentOpen`).
 */
export function jobFailure(hooks: Hooks, ctx: Ctx, data: TimerInput, state: State): Outcome {
  const fail = (item: OpenItem, retries: number | null): Outcome => {
    const run = failedRun(ctx.program.options.defaultJobRetries, retryCycleOf(ctx.program, item.element), retries, state.logicalTimeMs);
    // dynamic-only(mechanism PLAN:J): the run's due time counts from the input's logical time
    if (run === null) return failed(FailureTag.Unsupported, "job-retry-due");
    return hooks.setJobRetries(ctx, item, run[0], run[1], state);
  };
  const job = itemDetailOf(ctx, state, data.occurrence, (view) => view.job);
  if (job !== null) return fail(job[0], job[1].retries);
  const timer = itemDetailOf(ctx, state, data.occurrence, (view) => view.timer);
  if (timer !== null) return fail(timer[0], timer[1].retries);
  return failed(FailureTag.Rejected, "unknown-job");
}
