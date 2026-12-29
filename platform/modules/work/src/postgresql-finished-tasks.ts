/**
 * A completed task leaves the stored list with the transaction that records the engine's commit, not with the next reading of
 * its instance. Two readings can still have the task from before the commit: one of the instance that is under way, and
 * one of the whole list that a server shares. Neither compares clocks. Each keeps the number of the newest audit event from
 * before it began, and whatever was committed under a later number may be missing from it. The commit and its audit event
 * are one transaction, which holds the lock of the head from before it takes its number until it has committed. So a number is
 * never visible before a smaller one, as it could be if a sequence gave them.
 *
 * An instance read anew after the commit is believed: no commit opens the same occurrence again, so an engine that has the
 * task open was restored from a time before it, and somebody has to complete it again.
 */
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { WorkTaskReference } from "./work-contracts.js";
import { encodePostgresqlWorkText, taskSqlValues } from "./postgresql-work-values.js";
import { decodeStoredAuditEvent, sameJson } from "./work-repository-values.js";

/** The number of the newest audit event, as the statement sees it. */
export const auditHeadSql = "COALESCE((SELECT head FROM bpmn_platform.work_audit_source_head WHERE singleton = true), 0)";

/** The events of the completions committed after the number `head`. */
export const finishedSinceSql = (head: string) => `
  SELECT event_json FROM bpmn_platform.work_audit_outbox
  WHERE ordinal > ${head}::bigint AND action_outcome = 'committed'
`;

/** The task that a stored event of `finishedSinceSql` completed, or `null` for a damaged one, which must not take the list. */
export function finishedTask(eventJson: unknown): WorkTaskReference | null {
  try {
    const { hostingProcessInstanceId, taskId } = decodeStoredAuditEvent(eventJson);
    return { hostingProcessInstanceId, taskId };
  } catch {
    return null;
  }
}

/**
 * Takes the task out of both generations. The lock is the one a reading of the instance is stored under, so the reading is
 * either stored before, and loses the task here, or finds the event of this transaction afterwards.
 */
export async function removeFinishedTask(session: PostgresqlSession, task: WorkTaskReference): Promise<void> {
  await session.query({
    text: "SELECT 1 FROM bpmn_platform.work_processes WHERE process_instance_id = $1 FOR UPDATE",
    values: [encodePostgresqlWorkText(task.hostingProcessInstanceId, "hostingProcessInstanceId")],
  });
  await session.query({
    text: `
      DELETE FROM bpmn_platform.work_snapshot_tasks
      WHERE generation = ANY (ARRAY(
          SELECT unnest(ARRAY[completed_generation, building_generation])
          FROM bpmn_platform.work_snapshot_control WHERE singleton = true
        ))
        AND process_instance_id = $1 AND task_process_instance_id = $2 AND element_id = $3 AND activation = $4
    `,
    values: taskSqlValues(task),
  });
}

/** Whether one of `tasks` was completed after the number `head`. The caller holds the lock of the instance's registration. */
export async function wasFinishedSince(session: PostgresqlSession, head: number, tasks: readonly WorkTaskReference[]): Promise<boolean> {
  if (tasks.length === 0) return false;
  const { rows } = await session.query({ text: finishedSinceSql("$1"), values: [head] });
  const finished = rows.map(({ event_json: json }) => finishedTask(json));
  return tasks.some((task) => finished.some((other) => sameJson(task, other)));
}
