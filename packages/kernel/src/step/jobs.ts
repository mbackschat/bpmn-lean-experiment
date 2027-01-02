/**
 * How the failure of an input's closure becomes the input's outcome where CIB runs the work in a job rather than in
 * the command, transcribed from `Kernel/Step/Jobs.lean`: past a transaction boundary (`deferred`), in a job's or a
 * Timer's firing (`jobRun`) and in the continuation an effect result reaches (`effectContinuation`); and the transition
 * a failed job or Timer item commits (`jobFailure`). `step.ts` applies them.
 */
import { ContinuationFailure, assertNever, type ElementId, type Program } from "../il/types.js";
import {
  EffectOutcomeTag, type FailureCause, FailureCauseTag, FailureTag, haltFailure, locatedFailure, SemanticCause, failed, failedWith, type EffectInput,
  type Failure, type StepFailure,
  type OpenItem, type Outcome, type State, type TimerInput,
} from "../state.js";
import { crossed, failedRun, itemDetailOf, retryCycleOf, type Ctx, type Hooks } from "../hooks.js";

/**
 * Lean's `failsJob?`: the code of a failure that fails a job's run, a rollback's or a `Model` failure's, `null` for any
 * other. An `Invariant` failure is a kernel defect CIB has no counterpart for. The kernel's one reader of a
 * `SemanticCause`.
 */
function failsJob(failure: StepFailure): string | null {
  switch (failure.tag) {
    case FailureTag.RolledBack:
      return failure.code;
    case FailureTag.SemanticFailure:
      switch (failure.cause) {
        case SemanticCause.Model:
          return failure.code;
        case SemanticCause.Invariant:
          return null;
      }
      return assertNever(failure.cause);
    case FailureTag.Rejected:
    case FailureTag.Unsupported:
      return null;
  }
  return assertNever(failure);
}

/**
 * Lean's `jobFailure?`: the element, where the stop has one, and the code of a stop that fails a job's run (`failsJob`;
 * `jobRun`, `effectContinuation`) and that a transaction boundary turns unsupported (`deferred`). A request is no outcome
 * yet: the host answers it and runs the input again.
 */
function jobFailureOf(failure: Failure): readonly [ElementId | null, string] | null {
  const found = haltFailure(failure);
  const code = found === null ? null : failsJob(found[1]);
  return found === null || code === null ? null : [found[0], code];
}

/**
 * `outcome` with its failure at the element `site` finds, unless it has an element already: the innermost unit that names
 * one is CIB's latest activity, whose entry the failed command leaves on its stack
 * (`AtomicOperationInvocation.java:93-106`). Only a failure a job's run records has one (`failsJob`).
 */
export function locate(outcome: Outcome, site: () => ElementId | null): Outcome {
  if (outcome.ok) return outcome;
  const found = haltFailure(outcome.failure);
  return found === null || found[0] !== null || failsJob(found[1]) === null ? outcome : failedWith(locatedFailure(site(), found[1]));
}

/**
 * `outcome`, unless it rolls back or fails with a `Model` cause after `state` crossed a transaction boundary: CIB commits
 * an input at the boundary and runs the rest in a job, which alone fails (`ExecutionEntity#performOperation`,
 * CIB-EXT-0027). Rolling the whole input back would be wrong and the kernel does not split it, so the outcome is
 * `unsupported`; any other stop passes unchanged (`jobFailureOf`).
 */
export function deferred(program: Program, state: State, outcome: Outcome): Outcome {
  if (outcome.ok || jobFailureOf(outcome.failure) === null) return outcome;
  // dynamic-only(mechanism CIB-LIM-0139): whether a closure fails after it crossed a boundary depends on the run's data and order
  return crossed(program, state) ? failed(FailureTag.Unsupported, "async-boundary-failure") : outcome;
}

/**
 * Whether a failed continuation of `data` runs again as a technical failure: under `ContinuationFailure.Incident`, for a
 * result that is not one already.
 */
function failsEffect(ctx: Ctx, data: EffectInput): boolean {
  return ctx.program.options.continuationFailure === ContinuationFailure.Incident &&
    (data.outcome.tag === EffectOutcomeTag.Success || data.outcome.tag === EffectOutcomeTag.BusinessFailure);
}

/**
 * A continuation an effect result reaches that cannot go on rolls back, or fails with a `Model` cause (`jobFailureOf`);
 * under a profile selecting the job-failure reading (`ContinuationFailure.incident`, CIB-EXT-0026, the boundary of
 * CIB-INT-0003) it instead turns the effect into a technical failure, the path a real job's retry and incident follow, as
 * `jobRun` does: CIB's job executor fails the job for any exception of its command (`ExecuteJobHelper.java:56-64`).
 */
export function effectContinuation(ctx: Ctx, data: EffectInput, run: (data: EffectInput) => Outcome): Outcome {
  const result = run(data);
  if (result.ok) return result;
  const failure = jobFailureOf(result.failure);
  if (failure === null || !failsEffect(ctx, data)) return result;
  const cause: FailureCause = { tag: FailureCauseTag.Continuation, code: failure[1] };
  return run({ ...data, outcome: { tag: EffectOutcomeTag.TechnicalFailure, message: null, worker: null, cause } });
}

/**
 * Lean's `jobRun`: `outcome` of a firing of an asynchronous continuation's job (PLAN:J design D) or of a Timer, which CIB
 * fires in a job too (`TimerEntity` is a `JobEntity`), which `fail` fails instead under `ContinuationFailure.Incident`
 * when the run rolls back or fails with a `model` cause (`jobFailureOf`): CIB's job executor rolls the job's command
 * back and lowers its retries in a command of its own (`FailedJobListener`, `DefaultJobRetryCmd.java:82-91`), keeping the
 * failure, whose element and code `fail` takes. Under `RolledBack` the firing is `rolledBack`, the job or Timer still open at its due
 * time, CIB's later retries outside the claim (PC-TIMER-03).
 */
export function jobRun(failure: ContinuationFailure, outcome: Outcome, fail: (element: ElementId | null, code: string) => Outcome): Outcome {
  if (outcome.ok || failure !== ContinuationFailure.Incident) return outcome;
  const stopped = jobFailureOf(outcome.failure);
  return stopped === null ? outcome : fail(...stopped);
}

/**
 * The transition that fails the job or Timer item a firing addresses (`Hooks.setJobRetries`): the retries and due time
 * its element's retry cycle gives a failed run (`failedRun`), without one a retry fewer, so its third failure opens its
 * incident (`jobIncidentOpen`, `timerIncidentOpen`), and the failure `code` of the run at the input's time.
 */
export function jobFailure(hooks: Hooks, ctx: Ctx, data: TimerInput, element: ElementId | null, code: string, state: State): Outcome {
  const fail = (item: OpenItem, retries: number | null): Outcome => {
    const cycle = retryCycleOf(ctx, state, item);
    if (!cycle.ok) return cycle;
    const run = failedRun(ctx.program.options.defaultJobRetries, cycle.value, retries, state.logicalTimeMs);
    // dynamic-only(capacity): the next run's due time passes `Timer.maxDeadlineMs`, counted from the input's logical time
    if (run === null) return failed(FailureTag.Unsupported, "job-retry-due");
    return hooks.setJobRetries(ctx, item, run[0], { dueMs: run[1], failure: { activity: element ?? item.element, code, atMs: state.logicalTimeMs } }, state);
  };
  const job = itemDetailOf(ctx, state, data.occurrence, (view) => view.job);
  if (job !== null) return fail(job[0], job[1].retries);
  const timer = itemDetailOf(ctx, state, data.occurrence, (view) => view.timer);
  if (timer !== null) return fail(timer[0], timer[1].retries);
  return failed(FailureTag.Rejected, "unknown-job");
}
