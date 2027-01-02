import { DeletionObstacle } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { lastEntryWaitsSql, waitsForHistoryAloneSql } from "@bpmn-lean/platform-recovery-runtime";

import { releasedAskedForMs } from "./instance-release.js";
import { dayMs, deletableSql, endedVersionSql, lastChangeSql, nowSql } from "./postgresql-history-deletion.js";

type Session = Pick<PostgresqlSession, "query">;

/** An ended instance whose days are over. `key` has the bytes of its identity in hexadecimal, so that one that is no text holds up no other. */
export type DueInstance = Readonly<{ key: string; days: number }>;

const processes = "bpmn_platform.operate_process_instances";
const heldBack = "bpmn_platform.operate_history_deletion_held_back";
const keyOf = (column: string): string => `encode(${column}, 'hex') AS key`;

/** When an instance that could not go is looked at again at first. Each further time it waits twice as long, and at most a day. */
const againAfterMs = 600_000;

export const deletionInForceSql = `SELECT default_days FROM (${lastChangeSql}) AS last WHERE last.is_on AND last.deletes_from_epoch_ms <= ${nowSql}`;
/** Those whose time has come, by the row `held`. None waits for more than a day, so a later time is from before the clock was put back. */
const asksNowSql = `(held.asks_at_epoch_ms <= ${nowSql} OR held.asks_at_epoch_ms > ${nowSql} + ${String(dayMs)})`;
export const heldBackDueSql = `SELECT 1 FROM ${heldBack} AS held WHERE ${asksNowSql}`;

export const keyBytes = (keys: readonly string[]): readonly Buffer[] => keys.map((key) => Buffer.from(key, "hex"));

/** The default days while the deletion is on and its 24 hours are over, `null` while nothing may be deleted. */
export async function readDeletionInForce(session: Session): Promise<Readonly<{ defaultDays: number | null }> | null> {
  const { rows: [row] } = await session.query({ text: deletionInForceSql });
  return row === undefined ? null : { defaultDays: row.default_days === null ? null : Number(row.default_days) };
}

/** Lets instances that were held back be picked again once their time has come. */
export async function askHeldBackAgain(session: Session, limit: number): Promise<void> {
  await session.query({
    text: `
      WITH asked AS MATERIALIZED (
        SELECT held.process_instance_id FROM ${heldBack} AS held WHERE ${asksNowSql} ORDER BY held.asks_at_epoch_ms LIMIT $1
      ), freed AS (
        UPDATE ${processes} AS process SET deletion_held = false FROM asked WHERE process.process_instance_id = asked.process_instance_id
      )
      UPDATE ${heldBack} AS held SET asks_at_epoch_ms = NULL FROM asked WHERE held.process_instance_id = asked.process_instance_id
    `,
    values: [limit],
  });
}

/**
 * Picks and locks ended instances whose days are over, version by version and the oldest of each first. Neither open ones nor those within their
 * days are read. One that another transaction holds is left for the next time. It only picks: what speaks against one is asked by
 * `operateObstacles` in a later statement, which sees everything that was stored before the lock was there.
 *
 * The record of the days is joined inward, so that a version without one keeps its instances whatever the default is.
 *
 * `only` is the one instance to look at, where there is one, and else those of `except` are passed over.
 */
export async function pickDueInstances(
  session: Session, defaultDays: number | null, limit: number, { only = null, except = [] }: Readonly<{ only?: string | null; except?: readonly string[] | undefined }> = {},
): Promise<readonly DueInstance[]> {
  const daysOf = (version: string) => `
    SELECT ${version}, CASE kept.kind WHEN 'days' THEN kept.days WHEN 'none' THEN $1::integer END AS days`;
  const isDueSql = `${deletableSql("process")} AND process.ended_at_epoch_ms <= ${nowSql} - version.days::bigint * ${String(dayMs)}`;
  if (only !== null) {
    const { rows } = await session.query({
      text: `
        SELECT ${keyOf("process.process_instance_id")}, version.days
        FROM ${processes} AS process CROSS JOIN LATERAL (
          ${daysOf("kept.version")} FROM bpmn_platform.version_history_days AS kept WHERE kept.process_id = process.process_id AND kept.version = process.definition_version
        ) AS version
        WHERE process.process_instance_id = $2 AND ${isDueSql} FOR UPDATE OF process SKIP LOCKED
      `,
      values: [defaultDays, Buffer.from(only, "hex")],
    });
    return dueInstances(rows);
  }
  const { rows } = await session.query({
    text: `
      WITH RECURSIVE ${endedVersionSql}, version AS MATERIALIZED (
        ${daysOf("one.process_id, one.definition_version")} FROM ended_version AS one
        JOIN bpmn_platform.version_history_days AS kept ON kept.process_id = one.process_id AND kept.version = one.definition_version
      )
      SELECT ${keyOf("due.process_instance_id")}, version.days
      FROM version CROSS JOIN LATERAL (
        SELECT process.process_instance_id FROM ${processes} AS process
        WHERE process.process_id = version.process_id AND process.definition_version = version.definition_version
          AND ${isDueSql} ${except.length === 0 ? "" : "AND process.process_instance_id <> ALL($3::bytea[])"}
        ORDER BY process.ended_at_epoch_ms LIMIT $2 FOR UPDATE SKIP LOCKED
      ) AS due
      LIMIT $2
    `,
    values: [defaultDays, limit, ...except.length === 0 ? [] : [keyBytes(except)]],
  });
  return dueInstances(rows);
}

function dueInstances(rows: readonly PostgresqlRow[]): readonly DueInstance[] {
  return rows.map(({ key, days }) => ({ key: key as string, days: Number(days) }));
}

/**
 * What keeps each picked instance from going, `null` where nothing in this module does, and whether an operator released it. A released one may still
 * run, and it goes only after the engine has answered, 30 days or more after the release, that it does not.
 *
 * One that is counted has the end of which its days count, so it goes also while the rest of its history is asked for again and again. A reading that is
 * under way meanwhile finds it deleted.
 *
 * Of one that is `decided` on, only an action is asked for that came while the decision was made: it may have no answer yet, or an entry that is not copied.
 */
export async function operateObstacles(session: Session, keys: readonly string[], decided = false): Promise<ReadonlyMap<string, Readonly<{ obstacle: DeletionObstacle | null; isReleased: boolean }>>> {
  const { rows } = await session.query({
    text: `
      SELECT ${keyOf("process.process_instance_id")}, released.process_instance_id IS NOT NULL AS is_released, CASE
        WHEN process.observation <> '${decided ? "deleted" : "closed"}' OR NOT process.counted THEN '${DeletionObstacle.StateUncertain}'
        WHEN ${String(!decided)} AND EXISTS (
          SELECT 1 FROM bpmn_platform.instance_readings AS reading
          WHERE reading.process_instance_id = process.process_instance_id AND ${waitsForHistoryAloneSql("reading")} IS NOT TRUE
        ) THEN '${DeletionObstacle.HistoryBeingRead}'
        WHEN EXISTS (
          SELECT 1 FROM bpmn_platform.operate_incident_actions AS action
          WHERE action.hosting_process_instance_id = process.process_instance_id AND action.state IN ('reserved', 'submitting', 'indeterminate')
        ) THEN '${DeletionObstacle.ActionUndecided}'
        WHEN ${lastEntryWaitsSql("bpmn_platform.operate_incident_action_audit_outbox", "process.process_instance_id")} THEN '${DeletionObstacle.EntryNotCopied}'
        WHEN ${String(!decided)} AND released.process_instance_id IS NOT NULL AND NOT EXISTS (
          SELECT 1 FROM bpmn_platform.operate_released_instance_watch AS watch
          JOIN bpmn_platform.operate_instance_releases AS release ON release.release_id = released.release_id
          WHERE watch.process_instance_id = released.process_instance_id AND watch.running_since_epoch_ms IS NULL
            AND watch.answered_at_epoch_ms >= release.recorded_at_epoch_ms + ${String(releasedAskedForMs)}
        ) THEN '${DeletionObstacle.EngineNotAsked}'
      END AS obstacle
      FROM ${processes} AS process
      LEFT JOIN bpmn_platform.operate_released_instances AS released ON released.process_instance_id = process.process_instance_id
      WHERE process.process_instance_id = ANY($1::bytea[])
    `,
    values: [keyBytes(keys)],
  });
  return new Map(rows.map(({ key, obstacle, is_released: isReleased }) => [key as string, { obstacle: obstacle as DeletionObstacle | null, isReleased: isReleased === true }]));
}

/** From here on every reader passes over the instances. What is due to be read or asked of them is due no more. */
export async function markOperateDeleted(session: Session, keys: readonly string[]): Promise<void> {
  const values = [keyBytes(keys)];
  await session.query({
    text: `
      UPDATE ${processes} SET observation = 'deleted', deleted_at_epoch_ms = ${nowSql}, history_read_at_epoch_ms = NULL, unknown_to_engine_since_epoch_ms = NULL
      WHERE process_instance_id = ANY($1::bytea[])
    `,
    values,
  });
  await session.query({ text: `DELETE FROM ${heldBack} WHERE process_instance_id = ANY($1::bytea[])`, values });
}

/**
 * Keeps instances that cannot go yet from being picked again at once, so that they never stand before the others, and answers how often each was held
 * back by now and whether the last time was for another reason. One with `asksAtEpochMs` is looked at again then, or after a day where that comes first. One that was cleared since is passed over.
 */
export async function holdBack(
  session: Session, instances: readonly Readonly<{ key: string; obstacle: DeletionObstacle; asksAtEpochMs?: number | null }>[],
): Promise<ReadonlyMap<string, Readonly<{ tries: number; isNewObstacle: boolean }>>> {
  const keys = keyBytes(instances.map(({ key }) => key));
  const { rows } = await session.query({
    text: `
      WITH found AS MATERIALIZED (
        SELECT given.*, COALESCE(earlier.tries, 0) AS earlier_tries, earlier.obstacle IS DISTINCT FROM given.obstacle AS is_new
        FROM unnest($1::bytea[], $2::text[], $3::bigint[]) AS given (process_instance_id, obstacle, asks_at)
        LEFT JOIN ${heldBack} AS earlier ON earlier.process_instance_id = given.process_instance_id
        WHERE (SELECT true FROM ${processes} AS stored WHERE stored.process_instance_id = given.process_instance_id)
      ), stored AS (
        INSERT INTO ${heldBack} AS held (process_instance_id, obstacle, tries, asks_at_epoch_ms)
        SELECT process_instance_id, obstacle, earlier_tries + 1,
          LEAST(COALESCE(asks_at, ${nowSql} + ${String(againAfterMs)} * power(2, LEAST(earlier_tries, 20))::bigint), ${nowSql} + ${String(dayMs)})
        FROM found
        ON CONFLICT (process_instance_id) DO UPDATE SET obstacle = excluded.obstacle, tries = excluded.tries, asks_at_epoch_ms = excluded.asks_at_epoch_ms
      )
      SELECT ${keyOf("process_instance_id")}, (earlier_tries + 1)::integer AS tries, is_new FROM found
    `,
    values: [keys, instances.map(({ obstacle }) => obstacle), instances.map(({ asksAtEpochMs = null }) => asksAtEpochMs)],
  });
  await session.query({ text: `UPDATE ${processes} SET deletion_held = true WHERE process_instance_id = ANY($1::bytea[])`, values: [keys] });
  return new Map(rows.map(({ key, tries, is_new: isNew }) => [key as string, { tries: Number(tries), isNewObstacle: isNew === true }]));
}

/**
 * Counts `deleted` registrations as settled, so that none is told as lost, or as many as no longer where it is negative. An
 * operator sets this number too, after a loss. One that is too low for it then must not keep everybody from being cleared, as a number below zero would. Every start waits for
 * this row, so it is written last.
 */
export async function settleOperateRecords(session: Session, deleted: number): Promise<void> {
  await session.query({ text: "UPDATE bpmn_platform.operate_incident_snapshot_control SET settled_losses = GREATEST(settled_losses + $1, 0) WHERE singleton = true", values: [deleted] });
}
