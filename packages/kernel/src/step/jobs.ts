/**
 * How the failure of an input's closure becomes the input's outcome where CIB runs the work in a job rather than in
 * the command, transcribed from `Kernel/Step/Jobs.lean`: past a transaction boundary (`deferred`), in a timer firing
 * (`timerJob`) and in the continuation an effect result reaches (`effectContinuation`); and the transition a failed job
 * item commits (`jobFailure`). `step.ts` applies them.
 */
import { ContinuationFailure, assertNever, type Program } from "../il/types.js";
import {
  EffectOutcomeTag, FailureTag, HaltTag, SemanticCause, crossed, failed, type EffectInput, type Outcome, type State, type TimerInput,
} from "../state.js";
import { itemDetailOf, type Ctx, type Hooks } from "../hooks.js";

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

/** A rolled-back timer firing stays rolled back under `ContinuationFailure.RolledBack`, `unsupported` under `Incident`. */
export function timerJob(failure: ContinuationFailure, outcome: Outcome): Outcome {
  const rolledBack = !outcome.ok && outcome.failure.tag === FailureTag.RolledBack;
  // dynamic-only(mechanism PLAN:J): whether a firing's closure rolls back depends on the run's data
  return rolledBack && failure === ContinuationFailure.Incident ? failed(FailureTag.Unsupported, "timer-job-failure") : outcome;
}

/**
 * A continuation an effect result reaches that cannot go on rolls back; under a profile selecting the job-failure
 * reading (`ContinuationFailure.incident`, CIB-EXT-0026, the boundary of CIB-INT-0003) it instead turns the effect into
 * a technical failure, the path a real job's retry and incident follow.
 */
export function effectContinuation(ctx: Ctx, data: EffectInput, run: (data: EffectInput) => Outcome): Outcome {
  const result = run(data);
  const retried = !result.ok && result.failure.tag === FailureTag.RolledBack &&
    ctx.program.options.continuationFailure === ContinuationFailure.Incident &&
    (data.outcome.tag === EffectOutcomeTag.Success || data.outcome.tag === EffectOutcomeTag.BusinessFailure);
  return retried ? run({ ...data, outcome: { tag: EffectOutcomeTag.TechnicalFailure, message: null } }) : result;
}

/**
 * The transition that fails the job item a Timer firing addresses (`Hooks.failJob`). `step.ts` runs it on no input
 * until the job model's stage (AD8) makes a job's failure an outcome of its firing.
 */
export function jobFailure(hooks: Hooks, ctx: Ctx, data: TimerInput, state: State): Outcome {
  const found = itemDetailOf(ctx, state, data.occurrence, (view) => view.job);
  return found === null ? failed(FailureTag.Rejected, "unknown-job") : hooks.failJob(ctx, found[0], found[1], state);
}
