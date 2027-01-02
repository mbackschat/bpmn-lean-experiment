/**
 * The host's Activities. A Script is evaluated beside the engine's Worker (`script-activity.ts`), and its result is recorded like
 * any effect result; an effect goes to its handler (`effect-activities.ts`).
 *
 * The population Activities (`population-activities.ts`) reach other Workflows through the Worker's own client.
 */
import { longestScriptMs } from "./activity-retry.js";
import { createEffectActivities, timeRefusal } from "./effect-activities.js";
import type { EffectHandler } from "./handler-contract.js";
import type { HostActivities } from "./protocol.js";
import { createPopulationActivities } from "./population-activities.js";
import type { WaitingActivity } from "./population-contract.js";
import { createScriptActivity } from "./script-activity.js";

export interface HostActivityOptions {
  readonly effects: EffectHandler;
  /** `EffectRegistration.timeoutMs` of `effects`. */
  readonly handlerTimeoutMs?: number;
  /** The bound on one Script's evaluation, at most `longestScriptMs`. */
  readonly scriptTimeoutMs: number;
}

/** The Activities the Worker of the waiting queue serves (`WaitingActivity`). */
export function createWaitingActivities(): Pick<HostActivities, WaitingActivity> {
  const { registerPopulation, offerEmit, fireTimerStart, askForTimerDate } = createPopulationActivities();
  return { registerPopulation, offerEmit, fireTimerStart, askForTimerDate };
}

/** The Activities the engine's own Worker serves: the population's that wait for nothing scarce, but no effect and no Script. */
export function createEngineActivities(): Omit<HostActivities, "executeEffect" | "evaluateScript" | WaitingActivity> {
  const { registerPopulation: _registers, offerEmit: _emits, fireTimerStart: _fires, askForTimerDate: _asks, ...population } = createPopulationActivities();
  return population;
}

/** The Activity the Worker of the Scripts' queue serves. */
export function createScriptActivities({ scriptTimeoutMs }: Pick<HostActivityOptions, "scriptTimeoutMs">): Pick<HostActivities, "evaluateScript"> {
  if (!Number.isInteger(scriptTimeoutMs) || scriptTimeoutMs < 1 || scriptTimeoutMs > longestScriptMs) {
    throw new TypeError(`scriptTimeoutMs must be a whole number from 1 to ${String(longestScriptMs)}, not ${String(scriptTimeoutMs)}`);
  }
  return createScriptActivity(scriptTimeoutMs);
}

/** Every Activity of the host in one, for a server that keeps no Task Queues apart; `effects` answers each effect it gets. */
export function createHostActivities(options: HostActivityOptions): HostActivities {
  const { effects: handler, handlerTimeoutMs: timeoutMs } = options;
  const refusal = timeRefusal("handlerTimeoutMs", timeoutMs);
  if (refusal !== null) throw new TypeError(refusal);
  return { ...createEngineActivities(), ...createScriptActivities(options), ...createWaitingActivities(), ...createEffectActivities({ handler, ...(timeoutMs === undefined ? {} : { timeoutMs }) }) };
}
