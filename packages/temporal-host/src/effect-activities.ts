/**
 * The Activity that calls an effect's handler, and the check of every answer a Worker gives. An effect handler returns what the
 * effect observed, its business result. Temporal repeats an attempt whose handler threw, and the kernel sees no error but that
 * which ends the run (`handler-errors.ts`).
 */
import { createHash } from "node:crypto";

import { ApplicationFailure, CancelledFailure, Context, activityInfo } from "@temporalio/activity";

import { canonicalJson, jsonText } from "./canonical-json.js";
import { CapacityBound, capacityCode, chainCapacity, utf8Bytes } from "./capacity.js";
import type { EffectContext, EffectHandler } from "./handler-contract.js";
import { withinErrorBudget } from "./handler-errors.js";
import { malformedEffectResult } from "./host-contract.js";
import type { EffectRequest } from "./host-machine.js";
import { readEffectResult } from "./kernel-port.js";
import type { EffectResult } from "./port.js";

/**
 * A handler's `answer` as the Workflow gets it, its outputs in name order. One beyond the effect-result bound fails the
 * Activity for good, and its step is held for it, rather than Temporal refusing an oversized payload after
 * the fact; so does one the kernel cannot read: the handler acted already, so a retry would
 * only act again.
 */
export function accepted(answer: EffectResult): EffectResult {
  const text = jsonText(answer);
  if (text !== null && utf8Bytes(text) > chainCapacity.effectResultBytes) {
    const code = capacityCode(CapacityBound.EffectResult);
    throw ApplicationFailure.nonRetryable(code, code);
  }
  const read = text === null ? { refusal: "it is no JSON value" } : readEffectResult(JSON.parse(text));
  if ("refusal" in read) throw ApplicationFailure.nonRetryable(`${malformedEffectResult}: ${read.refusal}`, malformedEffectResult);
  return read.result;
}

/** The handler's idempotency key. `key` names the instance, whose identity is unique only within its population. */
function idempotencyKey(key: string): string {
  const { namespace, workflowExecution } = activityInfo();
  if (workflowExecution === undefined) throw new TypeError("an effect is called by its instance's Workflow");
  return `effect-sha256:${createHash("sha256").update(canonicalJson([namespace, workflowExecution.workflowId, key])).digest("hex")}`;
}

/** The reason a stopping Worker cancels its attempts with (`coresdk.activity_task.ActivityCancelReason`). */
const workerShutdown = "WORKER_SHUTDOWN";

/**
 * Fails once nobody waits for the attempt any more. The Worker cancels an attempt 5 s past its start-to-close time, also
 * without a heartbeat, but holds the attempt's slot until its Activity settles (`@temporalio/core-bridge` 1.27.0,
 * `sdk-core/crates/sdk-core/src/worker/activities.rs`, `ActivityLocalTimers` and `complete`), so without this a few
 * handlers that never return would take every slot from the population's Activities too. A stopping Worker cancels as
 * well, but takes the answers of what it has under way, and an attempt abandoned then would only repeat its effect.
 */
async function abandoned(): Promise<never> {
  try {
    return await Context.current().cancelled;
  } catch (error) {
    if (error instanceof CancelledFailure && error.message === workerShutdown) return new Promise<never>(() => undefined);
    throw error;
  }
}

/** The one Activity a handler's own Worker serves. */
export function createEffectActivities(handler: EffectHandler): { readonly executeEffect: (request: EffectRequest, handlerErrors?: number) => Promise<EffectResult> } {
  return {
    executeEffect: async ({ key, ...request }, handlerErrors = 0) => {
      const run = async (context: Context): Promise<EffectResult> => handler(request, given(idempotencyKey(key), context));
      return accepted(await Promise.race([withinErrorBudget(run, handlerErrors), abandoned()]));
    },
  };
}

/** What the contract promises a handler of its attempt's `context` (`handler-errors.ts`). */
function given(key: string, context: Context): EffectContext {
  return {
    idempotencyKey: key,
    cancellationSignal: context.cancellationSignal,
    heartbeatDetails: context.info.heartbeatDetails as unknown,
    heartbeat: (details) => { context.heartbeat(details); },
  };
}
