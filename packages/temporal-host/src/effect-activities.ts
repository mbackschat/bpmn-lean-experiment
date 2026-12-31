/**
 * The Activity that calls an effect's handler, and the check of every answer a Worker gives. An effect handler returns what the
 * effect observed, its business result. Temporal repeats an attempt whose handler threw, and the kernel sees no error but that
 * which ends the run (`handler-errors.ts`).
 */
import { createHash } from "node:crypto";

import { ApplicationFailure, activityInfo, type Context } from "@temporalio/activity";

import { canonicalJson, jsonText } from "./canonical-json.js";
import { CapacityBound, capacityCode, chainCapacity, utf8Bytes } from "./capacity.js";
import { loanTerms } from "./effect-slots.js";
import { handlerTimeoutMs, longestAttemptMs, type EffectContext, type EffectRegistration } from "./handler-contract.js";
import { attempted } from "./handler-errors.js";
import { malformedEffectResult } from "./host-contract.js";
import type { EffectRequest } from "./host-machine.js";
import { readEffectResult } from "./kernel-port.js";
import type { EffectResult, ScriptResult } from "./port.js";

/**
 * A handler's `answer` as the Workflow gets it, its outputs in name order. One beyond the effect-result bound fails the
 * Activity for good, and its step is held for it, rather than Temporal refusing an oversized payload after
 * the fact; so does one the kernel cannot read: the handler acted already, so a retry would
 * only act again. `ofScript` says that the answer is a Script's.
 */
export function accepted(answer: ScriptResult, ofScript: boolean): ScriptResult {
  const text = jsonText(answer);
  if (text !== null && utf8Bytes(text) > chainCapacity.effectResultBytes) {
    const code = capacityCode(CapacityBound.EffectResult);
    throw ApplicationFailure.nonRetryable(code, code);
  }
  const read = text === null ? { refusal: "it is no JSON value" } : readEffectResult(JSON.parse(text), ofScript);
  if ("refusal" in read) throw ApplicationFailure.nonRetryable(`${malformedEffectResult}: ${read.refusal}`, malformedEffectResult);
  return read.result;
}

/** The handler's idempotency key. `key` names the instance, whose identity is unique only within its population. */
function idempotencyKey(key: string): string {
  const { namespace, workflowExecution } = activityInfo();
  if (workflowExecution === undefined) throw new TypeError("an effect is called by its instance's Workflow");
  return `effect-sha256:${createHash("sha256").update(canonicalJson([namespace, workflowExecution.workflowId, key])).digest("hex")}`;
}

/** Why a Worker cannot keep `timeoutMs` as a handler's time, `null` when it can. Temporal ends an attempt at the longest time itself. */
export function timeRefusal(name: string, timeoutMs: EffectRegistration["timeoutMs"]): string | null {
  return timeoutMs === undefined || (Number.isInteger(timeoutMs) && timeoutMs >= 1_000 && timeoutMs <= longestAttemptMs) ? null
    : `${name} must be a whole number from 1000 to ${String(longestAttemptMs)}, not ${String(timeoutMs)}`;
}

/** The one Activity a handler's own Worker serves. It gives a step back whose handler has not answered for `returnedAfterMs` (`attempted`). */
export function createEffectActivities({ handler, timeoutMs = handlerTimeoutMs }: Pick<EffectRegistration, "handler" | "timeoutMs">, returnedAfterMs = loanTerms.longMs): { readonly executeEffect: (request: EffectRequest, handlerErrors?: number) => Promise<EffectResult> } {
  return {
    executeEffect: async ({ key, ...request }, handlerErrors = 0) => {
      const run = async (context: Context): Promise<EffectResult> => handler(request, given(idempotencyKey(key), context));
      return accepted(await attempted(run, handlerErrors, timeoutMs, returnedAfterMs), false);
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
