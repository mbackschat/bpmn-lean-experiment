/**
 * How an attempt of a handler ends, and how a handler that keeps throwing comes to an end
 * ([effects and incidents](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#effects-and-incidents)).
 *
 * The Worker keeps the time of a call itself (`EffectRegistration.timeoutMs`), since Temporal keeps an Activity's options for all
 * its attempts: a limit there would hold for a step already open whatever is changed later. It heartbeats for the handler, by
 * which the server tells a Worker that was lost from a handler that takes long.
 *
 * A call that runs out of its time is no error, so nothing would ever end an Activity whose handler takes each call and never
 * answers, nor the Run that has to wait for it. So the Worker ends such an Activity itself once it is old enough, and the Workflow
 * calls the handler again by another one, as for a step that no Worker took (`effect-slots.ts`).
 *
 * Temporal repeats a failed attempt without an end and tells nobody. So the Worker counts the handler's own errors within one run
 * of its effect, and the last one the budget has becomes the run's technical failure, which the kernel takes as any other.
 *
 * Temporal's attempts are no such count: it also raises them for a Worker that crashed and for an attempt that ran out of time.
 * The count therefore travels in the Activity's heartbeat details. A failure carries the last ones to the server, which hands
 * them to the next attempt, whichever Worker takes it (SDK 1.27.0, `fail_activity_task` in its Core; Server 1.31.2,
 * `service/history/api/respondactivitytaskfailed/api.go`). Where no Worker takes that attempt in time, the Workflow gets them, and
 * the run's next Activity begins with the count, though without the handler's own details (`effect-slots.ts`). An error whose
 * report the server no longer takes is not counted, so the count can be too low and never too high.
 */
// `asyncLocalStorage` is exported and typed, but the SDK documents it nowhere (1.27.0), so an upgrade must look at this use.
import { ApplicationFailure, CancelledFailure, CompleteAsyncError, Context, asyncLocalStorage } from "@temporalio/activity";

import { jsonText } from "./canonical-json.js";
import { chainCapacity, utf8Bytes } from "./capacity.js";
import { attemptBeatMs, handlerErrorBudget } from "./handler-contract.js";
import { handlerTimeoutType, unansweredType } from "./handler-failures.js";
import { attemptRecord, type AttemptRecord } from "./host-machine.js";
import { isRecord } from "./population-attempt.js";
import { EffectResultKind, type EffectResult } from "./port.js";

/** Whether JSON gives `value` back as it is. A member that is `undefined` is left out, which reads the same. */
function survivesJson(value: unknown): boolean {
  if (value === null || typeof value === "string" || typeof value === "boolean" || Number.isFinite(value)) return true;
  if (Array.isArray(value)) return [...value].every(survivesJson);
  if (!isRecord(value)) return false;
  const prototype: unknown = Object.getPrototypeOf(value);
  return (prototype === null || prototype === Object.prototype) && Object.values(value).every((member) => member === undefined || survivesJson(member));
}

/**
 * The handler's `details` as JSON carries them beside the count. Throws where the count could not reach the server with them,
 * and where the next attempt would read something else, as for bytes, which Temporal alone would carry.
 */
function heartbeatDetails(details: unknown): Pick<AttemptRecord, "details"> {
  if (details === undefined) return {};
  const text = jsonText(details);
  if (text === null || !survivesJson(details)) throw new TypeError("a handler's heartbeat details must be a JSON value");
  if (utf8Bytes(text) > chainCapacity.effectResultBytes) {
    throw new TypeError(`a handler's heartbeat details must take at most ${String(chainCapacity.effectResultBytes)} bytes`);
  }
  return { details: JSON.parse(text) as unknown };
}

/** Two of the reasons (`coresdk.activity_task.ActivityCancelReason`) a Worker cancels an attempt with. */
const workerShutdown = "WORKER_SHUTDOWN";
/**
 * Somebody paused the Activity, which only keeps the next attempt from being offered: the server lets the one under way finish
 * (Server 1.31.2, `service/history/workflow/activity.go`, `PauseActivity`), so its handler is not told either.
 */
const paused = "PAUSED";

/** Fails as `context.cancelled` does, but never for one of the reasons `but`. */
async function cancelledBut(context: Context, ...but: readonly string[]): Promise<never> {
  try {
    return await context.cancelled;
  } catch (error) {
    if (error instanceof CancelledFailure && but.includes(error.message)) return new Promise<never>(() => undefined);
    throw error;
  }
}

/**
 * Fails once nobody waits for the attempt any more. The Worker holds the attempt's slot until its Activity settles
 * (`@temporalio/core-bridge` 1.27.0, `sdk-core/crates/sdk-core/src/worker/activities.rs`, `complete`), so without this a few
 * handlers that never return would take every slot. After a pause and while the Worker stops the answer still counts, and an
 * attempt abandoned then would only repeat its effect. The Worker tells an attempt of one cancellation only
 * (`issued_cancel_to_lang`, same file), so none that comes after such a one is heard here, and the handler's own time ends the attempt.
 */
const abandoned = (context: Context): Promise<never> => cancelledBut(context, workerShutdown, paused);

const noAnswer = (timeoutMs: number): string => `the handler did not answer within ${String(timeoutMs)} ms`;

/** The end of an Activity whose step gives its slot back, with the count of errors its handler threw. */
export const unansweredFailure = (timeoutMs: number, handlerErrors: number): ApplicationFailure =>
  ApplicationFailure.nonRetryable(`${noAnswer(timeoutMs)}, so another Activity calls it again`, unansweredType, { handlerErrors } satisfies AttemptRecord);

/**
 * What `handle` answers for this attempt within `timeoutMs`, or the technical failure its last permitted error is. An attempt whose
 * time is over fails, uncounted, and is abandoned: `handle` may go on, and nothing it does then is heard. `handle` is given the attempt's
 * context as without the count and with an end that is also its time's, and the SDK's own functions find the same one in it: a library that heartbeats and resumes through
 * Temporal would else read the count's record as its own details. An earlier error fails the
 * attempt as it is. One the handler marked as not retryable does so for good, whatever the count, and one thrown once the
 * attempt is cancelled is not counted, since the cancellation may be its cause. After a pause, of which the handler
 * hears nothing, its errors count as ever.
 *
 * `CompleteAsyncError` is no failure but the SDK's way to say that something else will complete the Activity. The attempt would
 * then end unseen by this count, and its answer would reach Event History before anything looked at it. So it is refused for
 * good, and the step is held.
 *
 * `before` is the count that the run's Activities before this one left. An attempt whose time is over ends the Activity too once
 * that is `returnedAfterMs` old: the server's clock says how long after it this attempt was due, so no Worker's own matters. Two
 * go on under the same Activity. A return would drop the details a handler left, so one that gets on by them would begin anew for
 * ever. And the next Activity would not be paused as this one is, as far as its Worker was told. A handler that throws the Worker's
 * own failure for such an end is judged the same way by the time its call took, since the Workflow calls it again without a pause.
 */
export async function attempted(handle: (context: Context) => Promise<EffectResult>, before: number, timeoutMs: number, returnedAfterMs: number): Promise<EffectResult> {
  const context = Context.current();
  let state = attemptRecord(context.info.heartbeatDetails) ?? { handlerErrors: before };
  let settled = false;
  const over = new AbortController();
  const timedOut = new Promise<never>((_, reject) => {
    over.signal.addEventListener("abort", () => { reject(over.signal.reason as Error); }, { once: true });
  });
  // The context's own end, but for a pause.
  const withdrawn = new AbortController();
  const tell = (): void => {
    const { reason } = context.cancellationSignal as { readonly reason: unknown };
    if (!(reason instanceof CancelledFailure && reason.message === paused)) withdrawn.abort(reason);
  };
  if (context.cancellationSignal.aborted) tell();
  else context.cancellationSignal.addEventListener("abort", tell, { once: true });
  // `TIMED_OUT` is the SDK's own word for it, by which its functions end in the handler.
  const cancelled = Promise.race([cancelledBut(context, paused), timedOut.catch(() => { throw new CancelledFailure("TIMED_OUT"); })]);
  cancelled.catch(() => undefined);
  const cancellationSignal = AbortSignal.any([withdrawn.signal, over.signal]);
  // The SDK's `sleep` waits for the end of the very context it was made with (1.27.0), so this one has a context with both ends.
  const { sleep } = new Context(context.info, cancelled, cancellationSignal, () => undefined, undefined, context.log, context.metricMeter, {});
  // The handler heartbeats and reads its details as without the count, which its own heartbeat would else replace.
  const handlers = Object.create(context, {
    info: { value: { ...context.info, startToCloseTimeoutMs: timeoutMs, heartbeatDetails: structuredClone(state.details) } },
    heartbeat: { value: (details?: unknown): void => {
      state = { handlerErrors: state.handlerErrors, ...heartbeatDetails(details) };
      if (!settled) context.heartbeat(state);
    } },
    cancelled: { value: cancelled },
    cancellationSignal: { value: cancellationSignal },
    sleep: { value: sleep },
  }) as Context;
  // Neither keeps a process alive that has nothing else to do.
  const beat = setInterval(() => { context.heartbeat(state); }, attemptBeatMs).unref();
  const begunMs = performance.now();
  /** The end of a call that had `calledMs` and gave no answer. */
  const silent = (calledMs: number): ApplicationFailure => {
    // The last details go to the next attempt with the failure.
    context.heartbeat(state);
    const { scheduledTimestampMs, currentAttemptScheduledTimestampMs } = context.info;
    const returned = currentAttemptScheduledTimestampMs - scheduledTimestampMs + calledMs >= returnedAfterMs
      && state.details === undefined && !context.cancellationSignal.aborted;
    return returned ? unansweredFailure(calledMs, state.handlerErrors) : ApplicationFailure.retryable(noAnswer(calledMs), handlerTimeoutType);
  };
  const time = setTimeout(() => { over.abort(silent(timeoutMs)); }, timeoutMs).unref();
  try {
    return await Promise.race([asyncLocalStorage.run(handlers, async () => handle(handlers)), abandoned(context), timedOut]);
  } catch (error) {
    // A handler that throws because it was told of its end may be heard before the end itself.
    if (over.signal.aborted) throw over.signal.reason;
    if (error instanceof CompleteAsyncError) {
      throw ApplicationFailure.nonRetryable("a handler must return its answer: its Activity is not to be completed from outside", error.name);
    }
    if (error instanceof ApplicationFailure && error.nonRetryable === true && error.type === unansweredType) throw silent(Math.ceil(performance.now() - begunMs));
    if (withdrawn.signal.aborted || (error instanceof ApplicationFailure && error.nonRetryable === true)) throw error;
    // Kept as well, for a heartbeat the handler still sends after it threw.
    state = { ...state, handlerErrors: state.handlerErrors + 1 };
    const { handlerErrors } = state;
    if (handlerErrors < handlerErrorBudget) {
      context.heartbeat(state);
      // After a pause the SDK reports an `AbortError` as a cancellation, which the server refuses, since nobody requested one.
      throw context.cancellationSignal.aborted ? ApplicationFailure.fromError(error) : error;
    }
    // Temporal takes a returned failure for a success, so nothing else logs this error.
    context.log.warn("a handler's errors ended one run of its effect", { handlerErrors, error });
    return { kind: EffectResultKind.TechnicalFailure };
  } finally {
    settled = true;
    clearInterval(beat);
    clearTimeout(time);
  }
}
