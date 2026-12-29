import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { lockProjectedInstance } from "./execution-publication-storage.js";
import { FlowNodeOccurrenceStoredValueError } from "./flow-node-occurrence-projection.js";
import { readPostgresqlOccurrenceSnapshot } from "./flow-node-occurrence-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";
import { decodeStepContribution, replaceStepContribution, stepContribution } from "./step-contribution.js";
import type { StepContribution, StepStatisticsTables } from "./step-contribution.js";

export const postgresqlStepStatisticsTables: StepStatisticsTables = {
  contributions: "bpmn_platform.operate_step_contributions",
  population: "bpmn_platform.operate_step_population_totals",
  steps: "bpmn_platform.operate_step_totals",
  id: encodePostgresqlByteText,
};

/** Where `stepContribution` of the stored headers `execution` and `occurrence`, the aliases of a statement, is not `null`. */
export const countableHeadersSql = `(
  execution.status = 'endedOutside'
  OR occurrence.status = 'lost'
  OR (
    execution.status = 'healthy' AND occurrence.status IN ('healthy', 'unavailable')
    AND occurrence.head_revision < execution.head_revision
    AND occurrence.producer_head_revision = occurrence.head_revision
  )
  OR (
    execution.status = 'healthy' AND execution.current_json IS NOT NULL
    AND execution.head_revision = execution.producer_head_revision
    AND (
      (occurrence.status IN ('healthy', 'unavailable')
        AND occurrence.head_revision = execution.head_revision
        AND occurrence.producer_head_revision = execution.head_revision)
      OR (occurrence.status = 'endedOutside' AND execution.current_stopped IS NOT NULL)
    )
  )
)`;

type Instance = Readonly<{ processInstanceId: string; definition: DeployedDefinitionVersion }>;

/**
 * Makes the stored contribution of an instance `next`, in the transaction that writes a projection, under the instance's lock.
 * The registration says whether the totals hold the instance for good, for an index of those they do not. Recovery's lists look at
 * no closed instance that they hold and whose projections have a usual status, so a contribution is final only where neither
 * projection needs another reading.
 */
export async function settleStepContribution(
  session: PostgresqlSession,
  instance: Instance,
  next: StepContribution | null,
): Promise<void> {
  const { rows: [stored] } = await session.query({
    text: `SELECT contribution_json FROM ${postgresqlStepStatisticsTables.contributions} WHERE process_instance_id = $1`,
    values: [encodePostgresqlByteText(instance.processInstanceId)],
  });
  const prior = stored === undefined ? null : String(stored.contribution_json);
  if (next?.final !== (prior === null ? undefined : decodeStepContribution(prior).final)) {
    await session.query({
      text: "UPDATE bpmn_platform.operate_process_instances SET counted = $2 WHERE process_instance_id = $1 AND counted <> $2",
      values: [encodePostgresqlByteText(instance.processInstanceId), next?.final === true],
    });
  }
  for (const statement of replaceStepContribution(postgresqlStepStatisticsTables, instance, prior, next)) {
    await session.query(statement);
  }
}

/**
 * Settles the contribution from both projections as they are stored, for a writer of the execution alone. Occurrences that
 * cannot be decoded contribute nothing: whoever reads them reports the damage, and the execution is not at fault for it.
 */
export async function settleStoredStepContribution(session: PostgresqlSession, { instance }: OperateProcessRegistration): Promise<void> {
  let next: StepContribution | null;
  try {
    const stored = await readPostgresqlOccurrenceSnapshot(session, instance.processInstanceId);
    next = stored === null ? null : stepContribution(instance.processInstanceId, stored.execution, stored.occurrence);
  } catch (error: unknown) {
    if (!(error instanceof FlowNodeOccurrenceStoredValueError)) throw error;
    next = null;
  }
  await settleStepContribution(session, instance, next);
}

/**
 * Counts an instance whose projections were stored before the statistics were, in a transaction of its own: one that held a
 * version's totals and waited for another instance could block the writer of that instance for good. Damaged projections throw
 * `FlowNodeOccurrenceStoredValueError`.
 */
export async function countStoredInstance(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await lockProjectedInstance(session, processInstanceId);
  const stored = await readPostgresqlOccurrenceSnapshot(session, processInstanceId);
  if (stored === null) return;
  await settleStepContribution(session, stored.registration.instance, stepContribution(processInstanceId, stored.execution, stored.occurrence));
}
