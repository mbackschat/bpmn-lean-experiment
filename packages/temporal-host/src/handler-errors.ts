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
import { ApplicationFailure, Context, asyncLocalStorage } from "@temporalio/activity";

import { jsonText } from "./canonical-json.js";
import { chainCapacity, utf8Bytes } from "./capacity.js";
import { isCount, isRecord } from "./population-attempt.js";
import { EffectResultKind, type EffectResult } from "./port.js";

/** How many errors of its handler end one run of an effect. A trial value of 2026-12-28, which no measurement chose. */
export const handlerErrorBudget = 5;

/** What the attempts of one run hand on: the errors so far and the handler's own last heartbeat, absent where it had no details. */
interface Carried {
  readonly handlerErrors: number;
  readonly details?: unknown;
}

function carried(found: unknown): Carried {
  return isRecord(found) && isCount(found["handlerErrors"]) ? found as Readonly<Record<string, unknown>> & Carried : { handlerErrors: 0 };
}

/** The handler's `details` as JSON carries them beside the count; throws where the count could not reach the server with them. */
function heartbeatDetails(details: unknown): Pick<Carried, "details"> {
  if (details === undefined) return {};
  const text = jsonText(details);
  if (text === null) throw new TypeError("a handler's heartbeat details must be a JSON value");
  if (utf8Bytes(text) > chainCapacity.effectResultBytes) {
    throw new TypeError(`a handler's heartbeat details must take at most ${String(chainCapacity.effectResultBytes)} bytes`);
  }
  return { details: JSON.parse(text) as unknown };
}

/**
 * What `handle` answers for this attempt, or the technical failure its last permitted error is. An earlier error fails the
 * attempt as it is. One the handler marked as not retryable does so for good, whatever the count, and one thrown once the
 * attempt is cancelled is not counted, since a stopping Worker or the end of the attempt's time may be its cause.
 */
export async function withinErrorBudget(handle: () => Promise<EffectResult>): Promise<EffectResult> {
  const context = Context.current();
  let state = carried(context.info.heartbeatDetails);
  // The handler heartbeats and reads its details as without the count, which its own heartbeat would else replace.
  const handlers = Object.create(context, {
    info: { value: { ...context.info, heartbeatDetails: state.details } },
    heartbeat: { value: (details?: unknown): void => {
      state = { handlerErrors: state.handlerErrors, ...heartbeatDetails(details) };
      context.heartbeat(state);
    } },
  }) as Context;
  try {
    return await asyncLocalStorage.run(handlers, async () => handle());
  } catch (error) {
    if (context.cancellationSignal.aborted || (error instanceof ApplicationFailure && error.nonRetryable === true)) throw error;
    const handlerErrors = state.handlerErrors + 1;
    if (handlerErrors < handlerErrorBudget) {
      context.heartbeat({ ...state, handlerErrors });
      throw error;
    }
    // Temporal takes a returned failure for a success, so nothing else logs this error.
    context.log.warn("a handler's errors ended one run of its effect", { handlerErrors, error });
    return { kind: EffectResultKind.TechnicalFailure };
  }
}
