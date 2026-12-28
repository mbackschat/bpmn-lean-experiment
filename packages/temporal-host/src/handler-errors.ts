/**
 * How a handler that keeps throwing comes to an end
 * ([effects and incidents](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#effects-and-incidents)). Temporal repeats a failed
 * attempt without an end and tells nobody. So the Worker counts the handler's own errors within one run of its effect, and the
 * last one the budget has becomes the run's technical failure, which the kernel takes as any other.
 *
 * Temporal's attempts are no such count: it also raises them for a Worker that crashed and for an attempt that ran out of time.
 * The count therefore travels in the Activity's heartbeat details. A failure carries the last ones to the server, which hands
 * them to the next attempt, whichever Worker takes it (SDK 1.27.0, `fail_activity_task` in its Core; Server 1.31.2,
 * `service/history/api/respondactivitytaskfailed/api.go`). An error whose report the server no longer takes is not counted, so
 * the count can be too low and never too high.
 */
// `asyncLocalStorage` is exported and typed, but the SDK documents it nowhere (1.27.0), so an upgrade must look at this use.
import { ApplicationFailure, CompleteAsyncError, Context, asyncLocalStorage } from "@temporalio/activity";

import { jsonText } from "./canonical-json.js";
import { chainCapacity, utf8Bytes } from "./capacity.js";
import { handlerErrorBudget } from "./handler-contract.js";
import { isCount, isRecord } from "./population-attempt.js";
import { EffectResultKind, type EffectResult } from "./port.js";

/** What the attempts of one run hand on: the errors so far and the handler's own last heartbeat, absent where it had no details. */
interface Carried {
  readonly handlerErrors: number;
  readonly details?: unknown;
}

function carried(found: unknown): Carried {
  return isRecord(found) && isCount(found["handlerErrors"]) ? found as Readonly<Record<string, unknown>> & Carried : { handlerErrors: 0 };
}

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
function heartbeatDetails(details: unknown): Pick<Carried, "details"> {
  if (details === undefined) return {};
  const text = jsonText(details);
  if (text === null || !survivesJson(details)) throw new TypeError("a handler's heartbeat details must be a JSON value");
  if (utf8Bytes(text) > chainCapacity.effectResultBytes) {
    throw new TypeError(`a handler's heartbeat details must take at most ${String(chainCapacity.effectResultBytes)} bytes`);
  }
  return { details: JSON.parse(text) as unknown };
}

/**
 * What `handle` answers for this attempt, or the technical failure its last permitted error is. `handle` is given the attempt's
 * context as without the count, and the SDK's own functions find the same one in it: a library that heartbeats and resumes through
 * Temporal would else read the count's record as its own details. An earlier error fails the
 * attempt as it is. One the handler marked as not retryable does so for good, whatever the count, and one thrown once the
 * attempt is cancelled is not counted, since a stopping Worker or the end of the attempt's time may be its cause.
 *
 * `CompleteAsyncError` is no failure but the SDK's way to say that something else will complete the Activity. The attempt would
 * then end unseen by this count, and its answer would reach Event History before anything looked at it. So it is refused for
 * good, and the step is held.
 */
export async function withinErrorBudget(handle: (context: Context) => Promise<EffectResult>): Promise<EffectResult> {
  const context = Context.current();
  let state = carried(context.info.heartbeatDetails);
  // The handler heartbeats and reads its details as without the count, which its own heartbeat would else replace.
  const handlers = Object.create(context, {
    info: { value: { ...context.info, heartbeatDetails: structuredClone(state.details) } },
    heartbeat: { value: (details?: unknown): void => {
      state = { handlerErrors: state.handlerErrors, ...heartbeatDetails(details) };
      context.heartbeat(state);
    } },
  }) as Context;
  try {
    return await asyncLocalStorage.run(handlers, async () => handle(handlers));
  } catch (error) {
    if (error instanceof CompleteAsyncError) {
      throw ApplicationFailure.nonRetryable("a handler must return its answer: its Activity is not to be completed from outside", error.name);
    }
    if (context.cancellationSignal.aborted || (error instanceof ApplicationFailure && error.nonRetryable === true)) throw error;
    // Kept as well, for a heartbeat the handler still sends after it threw.
    state = { ...state, handlerErrors: state.handlerErrors + 1 };
    const { handlerErrors } = state;
    if (handlerErrors < handlerErrorBudget) {
      context.heartbeat(state);
      throw error;
    }
    // Temporal takes a returned failure for a success, so nothing else logs this error.
    context.log.warn("a handler's errors ended one run of its effect", { handlerErrors, error });
    return { kind: EffectResultKind.TechnicalFailure };
  }
}
