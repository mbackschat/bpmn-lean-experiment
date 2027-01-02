import { DeletionObstacle } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { rowsOfInstances } from "@bpmn-lean/platform-recovery-runtime";
import type { InstanceRows } from "@bpmn-lean/platform-recovery-runtime";

import { holdsItsClaimSql } from "./postgresql-work-recovery-candidates.js";

type Session = Pick<PostgresqlSession, "query">;

const processes = "bpmn_platform.work_processes";
const outbox = "bpmn_platform.work_audit_outbox";

/** The bytes of an identity in hexadecimal and whether an operator released the instance. */
export type InstanceToDelete = Readonly<{ key: string; isReleased: boolean }>;

const bytes = (keys: readonly string[]): readonly Buffer[] => keys.map((key) => Buffer.from(key, "hex"));

/**
 * Locks the registrations of the instances and tells what keeps one from being deleted here, `null` where nothing does. One that is not registered,
 * or that another transaction holds, is uncertain.
 *
 * A completion that lost its claim before it was sent is never sent and stays `reserved` for good, so it holds nothing up. One of a released instance
 * may stay undecided for good, since the engine is not asked for it, and the answer about the instance itself decides instead.
 *
 * With `decided` the instances are marked as deleted already, and what came while the decision was made is asked for.
 */
export async function workObstacles(session: Session, instances: readonly InstanceToDelete[], decided = false): Promise<ReadonlyMap<string, DeletionObstacle | null>> {
  const keys = bytes(instances.map(({ key }) => key));
  const { rows: locked } = await session.query({
    text: `SELECT encode(process_instance_id, 'hex') AS key FROM ${processes} WHERE process_instance_id = ANY($1::bytea[]) FOR UPDATE SKIP LOCKED`,
    values: [keys],
  });
  // A statement of its own, which sees what was stored before the locks were there.
  const { rows } = await session.query({
    text: `
      SELECT encode(process.process_instance_id, 'hex') AS key, CASE
        WHEN process.observation <> '${decided ? "deleted" : "closed"}' THEN '${DeletionObstacle.StateUncertain}'
        WHEN NOT process.process_instance_id = ANY($2::bytea[]) AND EXISTS (
          SELECT 1 FROM bpmn_platform.work_completions AS completion
          WHERE completion.hosting_process_instance_id = process.process_instance_id
            AND (completion.state IN ('submitting', 'indeterminate') OR (completion.state = 'reserved' AND ${holdsItsClaimSql}))
        ) THEN '${DeletionObstacle.ActionUndecided}'
        WHEN EXISTS (SELECT 1 FROM ${outbox} AS entry WHERE entry.hosting_process_instance_id = process.process_instance_id AND NOT entry.delivered)
          -- The first that waits may be from before entries named their instance; all later ones name it.
          OR (SELECT entry.hosting_process_instance_id IS NULL FROM ${outbox} AS entry WHERE NOT entry.delivered ORDER BY entry.ordinal LIMIT 1)
          THEN '${DeletionObstacle.EntryNotCopied}'
      END AS obstacle
      FROM ${processes} AS process WHERE process.process_instance_id = ANY($1::bytea[])
    `,
    values: [bytes(locked.map(({ key }) => key as string)), bytes(instances.filter(({ isReleased }) => isReleased).map(({ key }) => key))],
  });
  const found = new Map(rows.map(({ key, obstacle }) => [key as string, obstacle as DeletionObstacle | null]));
  return new Map(instances.map(({ key }) => {
    const obstacle = found.get(key);
    return [key, obstacle === undefined ? DeletionObstacle.StateUncertain : obstacle];
  }));
}

/** From here on every reader passes over the instances. */
export async function markWorkDeleted(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({ text: `UPDATE ${processes} SET observation = 'deleted' WHERE process_instance_id = ANY($1::bytea[])`, values: [bytes(keys)] });
}

/** Shows instances again that were decided on and of which nothing went. */
export async function bringWorkBack(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({ text: `UPDATE ${processes} SET observation = 'closed' WHERE process_instance_id = ANY($1::bytea[])`, values: [bytes(keys)] });
}

/** What this module stores of an instance beside its registration and the entries about its tasks. */
export const workRows: readonly InstanceRows[] = [
  rowsOfInstances({ name: "work_actions", instance: "hosting_process_instance_id", long: ["result_json"] }),
  rowsOfInstances({ name: "work_completions", instance: "hosting_process_instance_id", long: ["binding_json", "result_json"], leases: { family: "work.completion", itemKey: "action_id" } }),
  rowsOfInstances({ name: "work_claims", instance: "hosting_process_instance_id" }),
];

/** What `removeWorkRegistrations` removes. */
export const workRegistrationTables = ["work_processes"] as const;

/** Removes the registrations of instances of which nothing else is left. */
export async function removeWorkRegistrations(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({ text: `DELETE FROM ${processes} WHERE process_instance_id = ANY($1::bytea[])`, values: [bytes(keys)] });
}

/** Counts `deleted` registrations as settled, so that none is told as lost, or as many as no longer where it is negative. Every start waits for this row, so it is written last. */
export async function settleWorkRecords(session: Session, deleted: number): Promise<void> {
  await session.query({ text: "UPDATE bpmn_platform.work_snapshot_control SET settled_losses = settled_losses + $1 WHERE singleton = true", values: [deleted] });
}
