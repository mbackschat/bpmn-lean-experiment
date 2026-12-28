/**
 * The host's Activities. An effect handler returns what the effect observed, its business result. Temporal repeats an attempt
 * whose handler threw, and the kernel sees no error but that which ends the run (`handler-errors.ts`). A Script is
 * evaluated in the Worker, and its result is recorded like any effect result.
 *
 * The population Activities (`population-activities.ts`) reach other Workflows through the Worker's own client.
 */
import { createHash } from "node:crypto";

import { ApplicationFailure, CancelledFailure, Context, activityInfo } from "@temporalio/activity";

import { canonicalJson, jsonText } from "./canonical-json.js";
import { CapacityBound, capacityCode, chainCapacity, utf8Bytes } from "./capacity.js";
import { withinErrorBudget } from "./handler-errors.js";
import type { HandlerKey } from "./handler-queue.js";
import type { EffectRequest } from "./host-machine.js";
import { malformedEffectResult } from "./host-contract.js";
import { readEffectResult } from "./kernel-port.js";
import type { EffectResult } from "./port.js";
import type { HostActivities } from "./protocol.js";
import { createPopulationActivities } from "./population-activities.js";
import type { WaitingActivity } from "./population-contract.js";
import { UnsupportedScriptFormat, evaluateScript } from "./script-handler.js";

export interface EffectContext {
  /**
   * Stable across transport retries and Workflow Runs for one run of the effect, and no other run's in the Namespace,
   * whichever population it belongs to; a handler with external writes honours it. The run after a failed one has a key of
   * its own, also where the handler had succeeded and what follows the element failed, so a write that must happen once an
   * element needs a business key. Only an instance started again under a used identity, which takes its predecessor to have
   * left retention, repeats that one's keys.
   *
   * The attempt that a release of a held step permits has the held one's key. A handler that answers a known key with the
   * answer it stored brings the unusable one again, so whoever repairs it must repair that stored answer too.
   */
  readonly idempotencyKey: string;
}

/** What a handler is asked: the request without its chain-local `key`, which `EffectContext.idempotencyKey` replaces. */
export type HandlerRequest = Omit<EffectRequest, "key">;

/**
 * Answers one run of an effect; its answer names each output once. An attempt whose time is over (`effectStartToCloseMs`),
 * or whose effect was withdrawn, is abandoned, not ended: the handler may still run, its answer is dropped, and Temporal's
 * next attempt may call it again beside the first, under the same idempotency key. A handler that can stop early listens to
 * `Context.current().cancellationSignal`; one that never returns holds what it uses for as long as its Worker lives.
 *
 * A handler that throws is called again, after 1, 2, 4 and 8 seconds, until its `handlerErrorBudget`th error in one run, which
 * is that run's technical failure (`handler-errors.ts`). One that knows its failure to be such answers `technicalFailure`
 * itself, or a `businessFailure`. An error marked as not retryable (`ApplicationFailure.nonRetryable`) holds the step at once.
 * Its heartbeats and their details work as in any Activity, but the details must be a JSON value of at most 64 KiB.
 *
 * The answer is what the handler returns. Nothing else is to complete its Activity, by its task token or otherwise: a handler that
 * throws `CompleteAsyncError` for it is refused, and its step is held. An answer given from outside all the same is checked in
 * the Workflow, and one the host cannot use holds the step too.
 */
export type EffectHandler = (request: HandlerRequest, context: EffectContext) => Promise<EffectResult>;

/** A handler and the one protocol and operation it answers. */
export interface EffectRegistration extends HandlerKey {
  readonly handler: EffectHandler;
}

export interface HostActivityOptions {
  readonly effects: EffectHandler;
  /** The bound on one Script's evaluation, lowered where its Activity's time is no longer (`scriptLimit`). */
  readonly scriptTimeoutMs: number;
}

/**
 * A handler's `answer` as the Workflow gets it, its outputs in name order. One beyond the effect-result bound fails the
 * Activity for good, and its step is held for it, rather than Temporal refusing an oversized payload after
 * the fact; so does one the kernel cannot read: the handler acted already, so a retry would
 * only act again.
 */
function accepted(answer: EffectResult): EffectResult {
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

/** What an attempt keeps of its time to begin the Script and to report its result, at most half of it. */
const scriptReportMs = 5_000;

/**
 * The limit of one Script's evaluation. It ends before its attempt's time does: a result that comes later is dropped, and
 * every attempt would evaluate the Script again to the same end. Nothing else ends it, since the evaluation holds the
 * Worker's thread, on which a cancellation would be heard. Scripts that wait for that thread behind others spend their
 * own attempts' time, which this does not see.
 */
function scriptLimit(scriptTimeoutMs: number): number {
  const { startToCloseTimeoutMs } = activityInfo();
  return Math.min(scriptTimeoutMs, Math.ceil(Math.max(startToCloseTimeoutMs - scriptReportMs, startToCloseTimeoutMs / 2)));
}

/** The one Activity a handler's own Worker serves. */
export function createEffectActivities(handler: EffectHandler): Pick<HostActivities, "executeEffect"> {
  return {
    executeEffect: async ({ key, ...request }) => {
      const given = { idempotencyKey: idempotencyKey(key) };
      return accepted(await Promise.race([withinErrorBudget(() => handler(request, given)), abandoned()]));
    },
  };
}

/** The Activities the Worker of the waiting queue serves (`WaitingActivity`). */
export function createWaitingActivities(): Pick<HostActivities, WaitingActivity> {
  const { registerPopulation, emitPopulation, fireTimerStart } = createPopulationActivities();
  return { registerPopulation, emitPopulation, fireTimerStart };
}

/** The Activities the engine's own Worker serves: the population's that wait for no other Activity, and the evaluation of Scripts, but no effect. */
export function createEngineActivities(options: Pick<HostActivityOptions, "scriptTimeoutMs">): Omit<HostActivities, "executeEffect" | WaitingActivity> {
  const { registerPopulation: _registers, emitPopulation: _emits, fireTimerStart: _fires, ...population } = createPopulationActivities();
  return {
    ...population,
    evaluateScript: async (request) => {
      try {
        return accepted(evaluateScript(request, { timeoutMs: scriptLimit(options.scriptTimeoutMs) }));
      } catch (error) {
        // A retry cannot help a language the host does not run; the Workflow holds its step.
        if (error instanceof UnsupportedScriptFormat) throw ApplicationFailure.nonRetryable(error.message, error.name);
        throw error;
      }
    },
  };
}

/** Every Activity of the host in one, for a server that keeps no Task Queues apart; `effects` answers each effect it gets. */
export function createHostActivities(options: HostActivityOptions): HostActivities {
  return { ...createEngineActivities(options), ...createWaitingActivities(), ...createEffectActivities(options.effects) };
}
