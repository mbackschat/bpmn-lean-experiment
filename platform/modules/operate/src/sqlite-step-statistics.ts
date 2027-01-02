import type { DatabaseSync, SQLInputValue } from "node:sqlite";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";
import type { ExecutionPublicationProjectionImage } from "./execution-publication-contracts.js";
import { isFinal } from "./execution-publication-projection.js";
import { FlowNodeOccurrenceProjectionStatus, isFinalWith } from "./flow-node-occurrence-projection.js";
import type { FlowNodeOccurrenceProjectionImage } from "./flow-node-occurrence-projection.js";
import { replaceStepContribution, stepContribution } from "./step-contribution.js";
import type { StepStatisticsTables } from "./step-contribution.js";

export const sqliteStepStatisticsTables: StepStatisticsTables = {
  contributions: "step_contributions",
  population: "step_population_totals",
  steps: "step_totals",
  id: (text) => text,
};

/**
 * Stores what an instance adds to the statistics, in the caller's transaction. Only an instance retained to its end has a row
 * here, with all its steps or with some that can no longer be reached, and a released one: each answer reads every other one from the engine.
 * That is also how one that was ended outside it is found to be readable again, for which there is no recovery Worker in
 * this mode.
 */
export function settleSqliteStepContribution(
  database: DatabaseSync,
  instance: PublicProcessInstanceIdentity,
  execution: ExecutionPublicationProjectionImage | null,
  occurrences: FlowNodeOccurrenceProjectionImage | null,
): void {
  const whole = execution !== null &&
      (execution.status === ExecutionPublicationProjectionStatus.Released || isFinalWith(occurrences, execution) || (occurrences?.status === FlowNodeOccurrenceProjectionStatus.Lost && isFinal(execution)))
    ? stepContribution(instance.processInstanceId, execution, occurrences) : null;
  const stored = database.prepare(`SELECT contribution_json FROM ${sqliteStepStatisticsTables.contributions} WHERE process_instance_id = ?`)
    .get(instance.processInstanceId);
  const prior = stored === undefined ? null : String(stored.contribution_json);
  for (const { text, values } of replaceStepContribution(sqliteStepStatisticsTables, instance, prior, whole?.final === true ? whole : null)) {
    database.prepare(text).run(Object.fromEntries(values.map((value, index) =>
      [`$${String(index + 1)}`, value as SQLInputValue])));
  }
}
