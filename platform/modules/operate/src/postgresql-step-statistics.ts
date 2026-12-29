import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";
import type { ExecutionPublicationHead } from "./execution-publication-contracts.js";
import { isFinal } from "./execution-publication-projection.js";
import { lockProjectedInstance, readStoredExecutionHead, sameExecutionHead } from "./execution-publication-storage.js";
import { FlowNodeOccurrenceStoredValueError } from "./flow-node-occurrence-projection.js";
import type { FlowNodeOccurrenceHead, FlowNodeOccurrenceProjectionImage, ProjectedFlowNodeOccurrence } from "./flow-node-occurrence-projection.js";
import { readPostgresqlOccurrenceSnapshot, readStoredOccurrenceHead, sameOccurrenceHead } from "./flow-node-occurrence-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { PostgresqlOperateRecoveryFenceError } from "./postgresql-operate-recovery-step.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";
import { decodeStepContribution, isBehind, replaceStepContribution, stepContribution, stepContributionOfHeads } from "./step-contribution.js";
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

/** The steps of an instance, read before the transaction that counts it anew: PostgreSQL limits the time for which one may stand idle, and a history has no limit. */
export type PreparedSteps = FlowNodeOccurrenceProjectionImage | typeof damagedSteps | null;

/** Steps that cannot be decoded contribute nothing: whoever reads them reports the damage, and the execution is not at fault for it. */
const damagedSteps = "damaged";

/** Reads the steps that `settleExecutionContribution` will ask for once the stored execution goes from `prior` to `next`, `null` where it needs none. */
export async function prepareSteps(
  session: PostgresqlSession, registration: OperateProcessRegistration, prior: ExecutionPublicationHead | null, next: ExecutionPublicationHead,
): Promise<PreparedSteps> {
  if (!isOverForGood(prior) && !isOverForGood(next)) return null;
  const { processInstanceId } = registration.instance;
  try {
    let isNeeded = false;
    contributionAfter(processInstanceId, prior, next, await readStoredOccurrenceHead(session, registration), () => {
      isNeeded = true;
      return [];
    });
    return isNeeded ? (await readPostgresqlOccurrenceSnapshot(session, processInstanceId))?.occurrence ?? null : null;
  } catch (error: unknown) {
    if (!(error instanceof FlowNodeOccurrenceStoredValueError)) throw error;
    return damagedSteps;
  }
}

/**
 * Settles the contribution in the transaction that brings the stored execution from `prior` to `next`. The steps' head is read
 * there, and the steps themselves are those `prepared` before, as long as that head is still theirs (`FlowNodeOccurrenceHead`).
 */
export async function settleExecutionContribution(
  session: PostgresqlSession, registration: OperateProcessRegistration,
  prior: ExecutionPublicationHead | null, next: ExecutionPublicationHead, prepared: PreparedSteps,
): Promise<void> {
  const { instance } = registration;
  let contribution: StepContribution | null | typeof unchanged = null;
  if (prepared !== damagedSteps) {
    try {
      const head = await readStoredOccurrenceHead(session, registration);
      contribution = contributionAfter(instance.processInstanceId, prior, next, head, () => {
        if (prepared === null || !sameOccurrenceHead(prepared, head)) throw new PostgresqlOperateRecoveryFenceError();
        return prepared.occurrences;
      });
    } catch (error: unknown) {
      if (!(error instanceof FlowNodeOccurrenceStoredValueError)) throw error;
    }
  }
  if (contribution !== unchanged) await settleStepContribution(session, instance, contribution);
}

const unchanged = "unchanged";

/**
 * What the instance contributes once its execution went from `prior` to `next`. A running instance whose steps stay behind goes on
 * counting as it did when they were stored, which is the ordinary end too: its last steps are read after it.
 */
function contributionAfter(
  processInstanceId: string, prior: ExecutionPublicationHead | null, next: ExecutionPublicationHead,
  steps: FlowNodeOccurrenceHead | null, read: () => readonly ProjectedFlowNodeOccurrence[],
): StepContribution | null | typeof unchanged {
  if (steps !== null && !isOverForGood(prior) && isBehind(steps, next)) return unchanged;
  return stepContributionOfHeads(processInstanceId, next, steps, read);
}

/** Whether the instance can have a final contribution. That of a running one follows its occurrences alone. */
export function isOverForGood(execution: ExecutionPublicationHead | null): boolean {
  return execution !== null && (isFinal(execution) || execution.status === ExecutionPublicationProjectionStatus.EndedOutside);
}

/**
 * Prepares the count of an instance whose projections were stored before the statistics were; what it returns belongs in a
 * transaction of its own: one that held a version's totals and waited for another instance could block the writer of that
 * instance for good. Damaged projections throw `FlowNodeOccurrenceStoredValueError`, and an instance that another writer
 * changed or counted meanwhile `PostgresqlOperateRecoveryFenceError`.
 */
export async function prepareStoredCount(reader: PostgresqlSession, processInstanceId: string): Promise<(session: PostgresqlSession) => Promise<void>> {
  const stored = await readPostgresqlOccurrenceSnapshot(reader, processInstanceId);
  if (stored === null) return async () => undefined;
  const { registration, execution, occurrence } = stored;
  const contribution = stepContribution(processInstanceId, execution, occurrence);
  return async (session) => {
    await lockProjectedInstance(session, processInstanceId);
    const head = (await readStoredExecutionHead(session, processInstanceId))?.head ?? null;
    if (!sameExecutionHead(head, execution) || !sameOccurrenceHead(await readStoredOccurrenceHead(session, registration), occurrence)) {
      throw new PostgresqlOperateRecoveryFenceError();
    }
    await settleStepContribution(session, registration.instance, contribution);
  };
}
