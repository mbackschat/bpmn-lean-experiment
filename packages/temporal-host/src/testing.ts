/**
 * Test support: the ephemeral Temporal servers, the scenario runner bound to the TypeScript kernel, a scenario's
 * recorded Script results (`withScriptResults`), a chain's Event Histories with the replay of its closed Runs, and the
 * creation of a population that asks nobody whether its name is free (`createPopulation`).
 */
import { admittingPort } from "./admitting-port.js";
import type { JsonValue } from "./port.js";
import { runScenarioThroughHost, type ScenarioHost } from "./scenario-runner.js";

export {
  createCachedLocalEnvironment,
  createCachedTimeSkippingEnvironment,
  temporalCliVersion,
  type CachedEnvironmentOptions,
  type LocalEnvironmentOptions,
} from "./ephemeral-server.js";
export { chainHistories, fetchRunHistory, replayClosedRuns, type RunHistory, type RunHistoryEvent } from "./chain-history.js";
export { createPopulation } from "./population-creation.js";
export type { ScenarioHost } from "./scenario-runner.js";
export { withScriptResults } from "./script-results.js";

/**
 * Drives `scenarioJson` on `programJson` (the kernel IL's wire form) through a host Worker serving `host.client`'s
 * task queue, and returns the canonical scenario result.
 */
export function runScenario(programJson: JsonValue, scenarioJson: JsonValue, host: ScenarioHost): Promise<JsonValue> {
  return runScenarioThroughHost(admittingPort, host, programJson, scenarioJson);
}
