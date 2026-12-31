/**
 * The host's Activities. A Script is evaluated in the Worker, and its result is recorded like any effect result; an effect
 * goes to its handler (`effect-activities.ts`).
 *
 * The population Activities (`population-activities.ts`) reach other Workflows through the Worker's own client.
 */
import { ApplicationFailure, activityInfo } from "@temporalio/activity";

import { longestScriptMs, scriptReportMs } from "./activity-retry.js";
import { accepted, createEffectActivities, timeRefusal } from "./effect-activities.js";
import type { EffectHandler } from "./handler-contract.js";
import type { HostActivities } from "./protocol.js";
import { createPopulationActivities } from "./population-activities.js";
import type { WaitingActivity } from "./population-contract.js";
import { evaluateScript } from "./script-handler.js";

export interface HostActivityOptions {
  readonly effects: EffectHandler;
  /** `EffectRegistration.timeoutMs` of `effects`. */
  readonly handlerTimeoutMs?: number;
  /** The bound on one Script's evaluation, at most `longestScriptMs`. */
  readonly scriptTimeoutMs: number;
}

/**
 * The limit of one Script's evaluation. It ends before its attempt's time does: a result that comes later is dropped, and
 * every attempt would evaluate the Script again to the same end. Nothing else ends it, since the evaluation holds the
 * Worker's thread, on which a cancellation would be heard. Scripts that wait for that thread behind others spend their
 * own attempts' time, which this does not see. `longestScriptMs` keeps within an Activity's usual time; this holds where somebody
 * shortened the time of one in Temporal, and leaves at least half of it to the Script.
 */
function scriptLimit(scriptTimeoutMs: number): number {
  const { startToCloseTimeoutMs } = activityInfo();
  return Math.min(scriptTimeoutMs, Math.ceil(Math.max(startToCloseTimeoutMs - scriptReportMs, startToCloseTimeoutMs / 2)));
}

/** The Activities the Worker of the waiting queue serves (`WaitingActivity`). */
export function createWaitingActivities(): Pick<HostActivities, WaitingActivity> {
  const { registerPopulation, offerEmit, fireTimerStart, askForTimerDate } = createPopulationActivities();
  return { registerPopulation, offerEmit, fireTimerStart, askForTimerDate };
}

/** The Activities the engine's own Worker serves: the population's that wait for no other Activity, and the evaluation of Scripts, but no effect. */
export function createEngineActivities(options: Pick<HostActivityOptions, "scriptTimeoutMs">): Omit<HostActivities, "executeEffect" | WaitingActivity> {
  const { scriptTimeoutMs } = options;
  if (!Number.isInteger(scriptTimeoutMs) || scriptTimeoutMs < 1 || scriptTimeoutMs > longestScriptMs) {
    throw new TypeError(`scriptTimeoutMs must be a whole number from 1 to ${String(longestScriptMs)}, not ${String(scriptTimeoutMs)}`);
  }
  const { registerPopulation: _registers, offerEmit: _emits, fireTimerStart: _fires, askForTimerDate: _asks, ...population } = createPopulationActivities();
  return {
    ...population,
    evaluateScript: async (request) => {
      try {
        return accepted(evaluateScript(request, { timeoutMs: scriptLimit(scriptTimeoutMs) }));
      } catch (error) {
        if (error instanceof ApplicationFailure) throw error;
        // The evaluation depends on its request alone, so an attempt after one that could not evaluate it at all, for its language
        // or for a fault of the host, would end the same, and nobody would see an endless one. The Workflow holds the step.
        const { message, name } = error instanceof Error ? error : new Error(String(error));
        throw ApplicationFailure.nonRetryable(message, name);
      }
    },
  };
}

/** Every Activity of the host in one, for a server that keeps no Task Queues apart; `effects` answers each effect it gets. */
export function createHostActivities(options: HostActivityOptions): HostActivities {
  const { effects: handler, handlerTimeoutMs: timeoutMs } = options;
  const refusal = timeRefusal("handlerTimeoutMs", timeoutMs);
  if (refusal !== null) throw new TypeError(refusal);
  return { ...createEngineActivities(options), ...createWaitingActivities(), ...createEffectActivities({ handler, ...(timeoutMs === undefined ? {} : { timeoutMs }) }) };
}
