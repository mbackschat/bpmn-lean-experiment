import type { ExecutionPublicationResult, FlowNodeOccurrencePublicationResult } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { anyKeySql, isHistoryDueSql } from "@bpmn-lean/platform-recovery-runtime";

import { isOpenOccurrenceSql } from "./flow-node-occurrence-storage.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

export const historyFaultsTable = "bpmn_platform.operate_history_faults";
const processes = "bpmn_platform.operate_process_instances";
const executions = "bpmn_platform.operate_execution_publications";
const occurrences = "bpmn_platform.operate_flow_node_occurrence_publications";

/** The two parts of a history. The steps are judged by the execution, so they never go further. */
export type HistoryPart = "execution" | "steps";

const isGivenUp = (part: HistoryPart): string =>
  `EXISTS (SELECT 1 FROM ${historyFaultsTable} AS fault WHERE fault.process_instance_id = process.process_instance_id AND fault.part = '${part}')`;

/**
 * Whether the stored execution is all that its engine had when it was read last, over the rows `process` and `execution`; of a closed
 * instance only with its end. One that was ended outside the engine and can be read no more is asked for again, so it never is.
 */
const isExecutionWhole = `COALESCE(
  execution.status = 'released' OR (
    execution.status = 'healthy' AND execution.current_json IS NOT NULL AND execution.head_revision = execution.producer_head_revision
    AND (process.observation <> 'closed' OR execution.current_process_status <> 'running' OR execution.current_stopped IS NOT NULL)
  ), false)`;

const areStepsAtHead = `(
  occurrence.status = 'healthy' AND occurrence.head_revision = execution.head_revision AND occurrence.producer_head_revision = execution.head_revision
)`;

/** Whether a step is open after the end: a contradiction, since the engine ends all open steps with the instance. One that was stopped keeps them. */
const isStepOpenAfterEnd = `(
  process.observation = 'closed' AND execution.current_stopped IS NULL AND EXISTS (
    SELECT 1 FROM bpmn_platform.operate_flow_node_occurrences AS step
    WHERE step.hosting_process_instance_id = process.process_instance_id AND ${isOpenOccurrenceSql("step")}
  ))`;

/** Whether the stored steps are those of the whole execution, also where some of them are known to be lost. */
const areStepsWhole = `COALESCE(
  execution.status = 'released' OR occurrence.status = 'lost' OR (${areStepsAtHead} AND NOT ${isStepOpenAfterEnd}), false)`;

/** Whether nothing more is to be read of the history of an instance that is closed. */
const isSettled = `(${isGivenUp("execution")} OR (${isExecutionWhole} AND (${areStepsWhole} OR ${isGivenUp("steps")})))`;

const histories = `
  ${processes} AS process
  LEFT JOIN ${executions} AS execution ON execution.process_instance_id = process.process_instance_id
  LEFT JOIN ${occurrences} AS occurrence ON occurrence.process_instance_id = process.process_instance_id`;

/**
 * The instances of whose histories something has still to be read, as `candidate_key`: those whose last reading left something, once their
 * pause is over, and the closed ones that have no reading, as after an update or a restore. The finished ones grow without end and this is
 * asked again and again, so it never looks at one of them, and at no instance at rest: each of its four selects has an index of its own, and the
 * rest is looked up by key, as a value, since PostgreSQL may join by going through a whole table.
 */
export function historyBacklogSql(): string {
  return `
    SELECT waiting.candidate_key
    FROM (SELECT reading.process_instance_id AS candidate_key FROM bpmn_platform.instance_readings AS reading WHERE ${isHistoryDueSql("reading")} OFFSET 0) AS waiting
    WHERE (SELECT process.observation <> 'deleted' FROM ${processes} AS process WHERE process.process_instance_id = waiting.candidate_key)
    UNION
    SELECT unsettled.process_instance_id AS candidate_key
    FROM (
      SELECT process_instance_id FROM ${processes} WHERE NOT counted AND observation = 'closed' AND ${anyKeySql("process_instance_id")}
      UNION SELECT process_instance_id FROM ${executions} WHERE status NOT IN ('healthy', 'released') AND ${anyKeySql("process_instance_id")}
      UNION SELECT process_instance_id FROM ${occurrences} WHERE status NOT IN ('healthy', 'lost') AND ${anyKeySql("process_instance_id")}
    ) AS unsettled
    WHERE (SELECT reading.process_instance_id FROM bpmn_platform.instance_readings AS reading WHERE reading.process_instance_id = unsettled.process_instance_id) IS NULL
      AND (SELECT process.observation = 'closed' AND NOT ${isSettled} FROM ${histories} WHERE process.process_instance_id = unsettled.process_instance_id)
  `;
}

/** What is stored of a history, without reading it. */
export type StoredHistoryState = Readonly<{
  isClosed: boolean;
  isUnknownToEngine: boolean;
  /** Whether the time until which the history was read is due to be noted again (`noteHistoryRead`), or the closing of a registration. */
  isNoteDue: boolean;
  execution: Readonly<{ headRevision: number; isWhole: boolean; isGivenUp: boolean; currentJson: string | null; isOver: boolean; producerHeadRevision: number }>;
  steps: Readonly<{ headRevision: number; isWhole: boolean; isGivenUp: boolean; isLost: boolean; isOpenAfterEnd: boolean; producerHeadRevision: number }>;
}>;

export async function readHistoryState(session: Pick<PostgresqlSession, "query">, processInstanceId: string): Promise<StoredHistoryState | null> {
  const { rows: [row] } = await session.query({
    text: `
      SELECT process.observation = 'closed' AS is_closed, process.unknown_to_engine_since_epoch_ms IS NOT NULL AS is_unknown,
        COALESCE(process.history_read_at_epoch_ms < floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint - 600000, false) AS is_note_due,
        COALESCE(execution.current_process_status <> 'running' OR execution.current_stopped IS NOT NULL, false) AS is_over,
        COALESCE(execution.head_revision, 0) AS execution_head, COALESCE(execution.producer_head_revision, 0) AS execution_producer_head, execution.current_json,
        COALESCE(occurrence.head_revision, 0) AS steps_head, COALESCE(occurrence.producer_head_revision, 0) AS steps_producer_head,
        COALESCE(occurrence.status = 'lost', false) AS is_lost,
        ${isExecutionWhole} AS is_execution_whole, ${areStepsWhole} AS are_steps_whole,
        COALESCE(execution.status = 'healthy' AND ${isExecutionWhole} AND ${areStepsAtHead} AND ${isStepOpenAfterEnd}, false) AS is_step_open_after_end,
        ${isGivenUp("execution")} AS is_execution_given_up, ${isGivenUp("steps")} AS are_steps_given_up
      FROM ${histories} WHERE process.process_instance_id = $1 AND process.observation <> 'deleted'
    `,
    values: [encodePostgresqlByteText(processInstanceId)],
  });
  if (row === undefined) return null;
  const isOver = row.is_over === true;
  return {
    isClosed: row.is_closed === true, isUnknownToEngine: row.is_unknown === true,
    isNoteDue: row.is_note_due === true || (isOver && row.is_closed !== true),
    execution: {
      headRevision: Number(row.execution_head), producerHeadRevision: Number(row.execution_producer_head), isWhole: row.is_execution_whole === true,
      isGivenUp: row.is_execution_given_up === true, currentJson: row.current_json === null ? null : String(row.current_json), isOver,
    },
    steps: {
      headRevision: Number(row.steps_head), producerHeadRevision: Number(row.steps_producer_head), isWhole: row.are_steps_whole === true,
      isGivenUp: row.are_steps_given_up === true, isLost: row.is_lost === true, isOpenAfterEnd: row.is_step_open_after_end === true,
    },
  };
}

/** Whether nothing more can come of the history of an instance that ended. */
export function isHistorySettled({ isClosed, execution, steps }: StoredHistoryState): boolean {
  return isClosed && (execution.isGivenUp || (execution.isWhole && (steps.isWhole || steps.isGivenUp)));
}

/**
 * After which revision the engine is asked, as one question serves both parts: after the execution, or after the steps where these are behind
 * a whole execution, which then waits until they have caught up.
 */
export function askedAfter({ execution, steps }: StoredHistoryState): number {
  const stepsAreBehind = execution.isWhole && !steps.isGivenUp && !steps.isLost && steps.headRevision < execution.headRevision;
  return stepsAreBehind && !execution.isGivenUp ? steps.headRevision : execution.headRevision;
}

/** What one reading of the engine told of a history, both parts asked for after `afterRevision`. */
export type AnsweredHistory = Readonly<{
  afterRevision: number;
  /** The revision that the engine told of the instance, `null` where it told none. */
  revision: number | null;
  execution: ExecutionPublicationResult;
  occurrences: FlowNodeOccurrencePublicationResult;
}>;
