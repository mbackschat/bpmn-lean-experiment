import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import type { RecoveryCandidatePopulation } from "@bpmn-lean/platform-recovery-runtime";

import { ExecutionPublicationProjectionStatus, ExecutionPublicationStoredValueError } from "./execution-publication-contracts.js";
import type { ExecutionPublicationHead } from "./execution-publication-contracts.js";
import { isFinal } from "./execution-publication-projection.js";
import { lockProjectedInstance, readStoredExecutionHead } from "./execution-publication-storage.js";
import { FlowNodeOccurrenceProjectionStatus, FlowNodeOccurrenceStoredValueError } from "./flow-node-occurrence-projection.js";
import type { FlowNodeOccurrenceHead } from "./flow-node-occurrence-projection.js";
import { isOpenOccurrenceSql, readStoredContribution, readStoredOccurrenceHead } from "./flow-node-occurrence-storage.js";
import type { StoredContribution } from "./flow-node-occurrence-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";
import { carriedContribution, countsAt, inOrder, replaceStepContribution } from "./step-contribution.js";
import type { CountedSteps, StepContribution, StepCounts, StepStatisticsTables } from "./step-contribution.js";

export const postgresqlStepStatisticsTables: StepStatisticsTables = {
  contributions: "bpmn_platform.operate_step_contributions",
  population: "bpmn_platform.operate_step_population_totals",
  steps: "bpmn_platform.operate_step_totals",
  id: encodePostgresqlByteText,
};

/**
 * Whether `countStoredSteps` has something to store for the registered instance `member`: one whose steps nobody has counted up to their
 * head, however far the engine is, or one that counts without steps and has no contribution at all. What it stores ends that. Steps
 * that contradict the engine are left out. It is a value and no join, so that each instance is looked up by its key.
 */
export const isUncountedSql = `(
  SELECT CASE
    WHEN occurrence.status = 'lost' OR (
      (execution.status = 'endedOutside' OR (execution.current_stopped IS NOT NULL AND occurrence.status = 'endedOutside'))
      AND (
        execution.current_json IS NOT NULL AND execution.head_revision = execution.producer_head_revision
        AND occurrence.status <> 'gap'
        AND occurrence.head_revision = execution.head_revision AND occurrence.producer_head_revision = execution.head_revision
      ) IS NOT TRUE
    ) THEN contribution.contribution_json IS NULL
    ELSE occurrence.status <> 'gap' AND occurrence.head_revision > 0 AND (
      starts_with(contribution.contribution_json, '{"headRevision":' || occurrence.head_revision::text || ',')
      AND position('"steps":[' in contribution.contribution_json) > 0
    ) IS NOT TRUE
  END
  FROM bpmn_platform.operate_execution_publications AS execution
  LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
    ON occurrence.process_instance_id = execution.process_instance_id
  LEFT JOIN ${postgresqlStepStatisticsTables.contributions} AS contribution
    ON contribution.process_instance_id = execution.process_instance_id
  WHERE execution.process_instance_id = member.process_instance_id
)`;

/**
 * The instances that the totals do not hold, which are all that run and a few others, in the order of the index over them. Hardly one is
 * uncounted: whoever writes a page of an instance writes its count too, so only what was stored before the statistics, or lost its
 * count in a migration, is. To look at all of them each time would take seconds at several hundred thousand.
 */
export const instancesOutsideTotals: Omit<RecoveryCandidatePopulation, "family"> = {
  text: `
    SELECT process_instance_id, process_id, definition_version, source_sha256, population_ordinal
    FROM bpmn_platform.operate_process_instances WHERE NOT counted
  `,
  key: {
    columns: "process_id, definition_version, source_sha256, population_ordinal", place: "$2, $3, $4, $5",
    of: (row) => [row.process_id, row.definition_version, row.source_sha256, row.population_ordinal],
  },
  itemKey: (row) => row.process_instance_id as Uint8Array,
};

type Instance = Readonly<{ processInstanceId: string; definition: DeployedDefinitionVersion }>;

/**
 * Makes the stored contribution of an instance, which is `prior`, to `next`, in the transaction that writes a projection, under the instance's lock.
 * The registration says whether the totals hold the instance for good, for an index of those they do not, and since when: from then on the
 * days count that its history is kept, which begin anew where the history turns out not to be whole. Recovery's lists look at
 * no closed instance that they hold and whose projections have a usual status, so a contribution is final only where neither
 * projection needs another reading.
 */
export async function settleStepContribution(
  session: PostgresqlSession,
  instance: Instance,
  prior: StoredContribution | null,
  next: StepContribution | null,
): Promise<void> {
  if (next?.final !== prior?.value.final) {
    await session.query({
      text: `
        UPDATE bpmn_platform.operate_process_instances
        SET counted = $2, ended_at_epoch_ms = CASE WHEN $2 THEN floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint END
        WHERE process_instance_id = $1 AND counted <> $2
      `,
      values: [encodePostgresqlByteText(instance.processInstanceId), next?.final === true],
    });
  }
  for (const statement of replaceStepContribution(postgresqlStepStatisticsTables, instance, prior?.text ?? null, next)) {
    await session.query(statement);
  }
}

/**
 * Settles the contribution in the transaction that brings the stored execution from `prior` to `next`. The steps are not read: what
 * they count stands in the stored contribution, and where nobody has counted them the family of the statistics does.
 */
export async function settleExecutionContribution(
  session: PostgresqlSession, registration: OperateProcessRegistration, prior: ExecutionPublicationHead | null, next: ExecutionPublicationHead,
): Promise<void> {
  const { instance } = registration;
  const stored = await readStoredContribution(session, instance.processInstanceId);
  let contribution: StepContribution | null = null;
  try {
    const steps = await readStoredOccurrenceHead(session, registration);
    if (steps !== null && !isOverForGood(prior) && goesOnBehind(steps, next)) return;
    contribution = carriedContribution(next, steps, {
      counts: steps === null ? null : countsAt(stored?.value ?? null, steps.headRevision),
      anyOpen: isFinal(next) && await hasOpenSteps(session, instance.processInstanceId),
    });
  } catch (error: unknown) {
    // Whoever reads the steps reports the damage, and the execution is not at fault for it: they contribute nothing.
    if (!(error instanceof FlowNodeOccurrenceStoredValueError)) throw error;
  }
  await settleStepContribution(session, instance, stored, contribution);
}

/**
 * Whether the steps stay behind the execution and are still read. Their count then stands as it is, whole at the engine's head or not,
 * and their own pages carry it on. That is the ordinary end too: the last steps are read after it.
 */
function goesOnBehind(steps: FlowNodeOccurrenceHead, execution: ExecutionPublicationHead): boolean {
  return execution.status === ExecutionPublicationProjectionStatus.Healthy && steps.headRevision < execution.headRevision &&
    (steps.status === FlowNodeOccurrenceProjectionStatus.Healthy || steps.status === FlowNodeOccurrenceProjectionStatus.Unavailable);
}

/** Whether the instance can have a final contribution. That of a running one follows its occurrences alone. */
export function isOverForGood(execution: ExecutionPublicationHead | null): boolean {
  return execution !== null && (isFinal(execution) || execution.status === ExecutionPublicationProjectionStatus.EndedOutside);
}

async function hasOpenSteps(session: PostgresqlSession, processInstanceId: string): Promise<boolean> {
  const { rows } = await session.query({
    text: `
      SELECT 1 AS open
      FROM bpmn_platform.operate_flow_node_occurrences AS step
      WHERE step.hosting_process_instance_id = $1 AND ${isOpenOccurrenceSql("step")}
      LIMIT 1
    `,
    values: [encodePostgresqlByteText(processInstanceId)],
  });
  return rows.length > 0;
}

/**
 * Counts the steps of one instance up to their head, in a transaction of its own, and stores its contribution. The instance's
 * lock is held meanwhile, so that a busy instance cannot be faster again and again; the totals of its version are taken only
 * after it. Damaged projections throw `FlowNodeOccurrenceStoredValueError`.
 */
export async function countStoredSteps(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await lockProjectedInstance(session, processInstanceId);
  let stored;
  try {
    stored = await readStoredExecutionHead(session, processInstanceId);
  } catch (error: unknown) {
    if (error instanceof ExecutionPublicationStoredValueError) throw new FlowNodeOccurrenceStoredValueError(error);
    throw error;
  }
  if (stored === null) return;
  const { registration, head } = stored;
  const steps = await readStoredOccurrenceHead(session, registration);
  const counted = steps === null || steps.status === FlowNodeOccurrenceProjectionStatus.Lost
    ? { counts: null, anyOpen: false } : await countedSteps(session, processInstanceId);
  await settleStepContribution(
    session, registration.instance, await readStoredContribution(session, processInstanceId), carriedContribution(head, steps, counted));
}

/**
 * `stepCounts` of all steps of the instance `$1`, made by the database from the canonical text, in which a quotation mark within an id is
 * escaped, so that nothing else in it reads like these members. `$2` is that text up to the element's id. What is not of the
 * instance's own diagram comes as one group without an element, and a text that is none of a step is found by the sum.
 */
export const postgresqlStepCountSql = `
  SELECT
    CASE WHEN starts_with(step.occurrence_json, $2::text) AND position('"role":"element"}' in step.occurrence_json) > 0
      THEN split_part(split_part(step.occurrence_json, '"elementId":', 2), ',"activation":', 1) END AS element_json,
    count(*)::text AS steps,
    count(*) FILTER (WHERE right(step.occurrence_json, 16) = '"terminal":null}')::text AS open,
    count(*) FILTER (WHERE right(step.occurrence_json, 23) = '"terminal":"completed"}')::text AS completed,
    count(*) FILTER (WHERE right(step.occurrence_json, 23) = '"terminal":"cancelled"}')::text AS cancelled
  FROM bpmn_platform.operate_flow_node_occurrences AS step
  WHERE step.hosting_process_instance_id = $1
  GROUP BY element_json
`;

async function countedSteps(session: PostgresqlSession, processInstanceId: string): Promise<CountedSteps> {
  const { rows } = await session.query({
    text: postgresqlStepCountSql,
    values: [encodePostgresqlByteText(processInstanceId), `{"occurrence":{"processInstanceId":${JSON.stringify(processInstanceId)},"elementId":`],
  });
  const counts: StepCounts[] = [];
  let anyOpen = false;
  for (const { element_json: element, steps, ...ends } of rows) {
    const [open, completed, cancelled] = [Number(ends.open), Number(ends.completed), Number(ends.cancelled)] as const;
    if (open + completed + cancelled !== Number(steps)) throw new FlowNodeOccurrenceStoredValueError(new TypeError("a stored occurrence says neither that it is open nor how it ended"));
    anyOpen ||= open > 0;
    if (element !== null) counts.push([JSON.parse(String(element)) as string, open, completed, cancelled]);
  }
  return { counts: inOrder(counts), anyOpen };
}
