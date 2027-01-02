import { Buffer } from "node:buffer";

import { deletionSoonDays, maximumCountedHistories, maximumNamedDeletionVersions, parseStoredJson, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { PublicStayingInstances } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { anyKeySql } from "@bpmn-lean/platform-recovery-runtime";

import type { HistoryDeletionChange, HistoryDeletionCount, HistoryDeletionRepository } from "./history-deletion.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

const processes = "bpmn_platform.operate_process_instances";
const changesTable = "bpmn_platform.operate_history_deletion_changes";
const countTable = "bpmn_platform.operate_history_deletion_count";
export const nowSql = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";
const lastRevisionSql = `COALESCE((SELECT max(revision) FROM ${changesTable}), 0)`;
export const dayMs = 86_400_000;

/** The change that is the setting now, if there was one. */
export const lastChangeSql = `SELECT revision, is_on, default_days, deletes_from_epoch_ms FROM ${changesTable} ORDER BY revision DESC LIMIT 1`;

/** Whether the days of an ended instance count: it was not deleted and is not held back. An index holds these alone. */
export const deletableSql = (of: string): string => `${of}.counted AND ${of}.ended_at_epoch_ms IS NOT NULL AND ${of}.observation <> 'deleted' AND NOT ${of}.deletion_held`;

/** How old a count gets before the next one is made. A change of the setting does not wait for it. */
const countEveryMs = 600_000;

/** How many instances get their time in one statement, each of which writes a row with its entries in every index. */
const datedAtOnce = 1_000;

/**
 * The range is true of every instance and leads PostgreSQL to the index of these alone, for the reason of `anyKeySql`. In the order in which they
 * began, neighbours are written together, and the log of the database has each page once and not again for each of its rows.
 */
const undatedSql = `SELECT ordinal FROM ${processes} WHERE counted AND ended_at_epoch_ms IS NULL AND ordinal BETWEEN (SELECT 0::bigint) AND (SELECT 9007199254740991::bigint)`;

/** Finds a row while an ended instance has no time of its end, or the last count is old or was made for another setting. */
export const historyDeletionDueSql = `
  SELECT 1 WHERE EXISTS (${undatedSql}) OR NOT EXISTS (
    SELECT 1 FROM ${countTable}
    WHERE counted_at_epoch_ms BETWEEN ${nowSql} - ${String(countEveryMs)} AND ${nowSql} AND revision = ${lastRevisionSql}
  )
`;

/** The setting and the last count of the shared store. */
export class PostgresqlHistoryDeletionRepository implements HistoryDeletionRepository {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query" | "databaseClockEpochMs">) {}

  async changes(limit: number): ReturnType<HistoryDeletionRepository["changes"]> {
    const nowEpochMs = await this.runtime.databaseClockEpochMs();
    const { rows } = await this.runtime.query({
      text: `
        SELECT revision::text, actor_id, changed_at_epoch_ms::text, is_on, default_days, deletes_from_epoch_ms::text
        FROM ${changesTable} AS change ORDER BY change.revision DESC LIMIT $1
      `,
      values: [limit],
    });
    return { nowEpochMs, changes: rows.map(readChange) };
  }

  async add({ revision, actorId, changedAtEpochMs, isOn, defaultDays, deletesFromEpochMs }: HistoryDeletionChange): Promise<boolean> {
    const { rowCount } = await this.runtime.query({
      text: `
        INSERT INTO ${changesTable} (revision, actor_id, changed_at_epoch_ms, is_on, default_days, deletes_from_epoch_ms)
        VALUES ($1, $2, $3, $4, $5, $6) ON CONFLICT (revision) DO NOTHING
      `,
      values: [revision, encodePostgresqlByteText(actorId), changedAtEpochMs, isOn, defaultDays, deletesFromEpochMs],
    });
    return rowCount === 1;
  }

  async counted(): Promise<HistoryDeletionCount | null> {
    const { rows: [row] } = await this.runtime.query({
      text: `
        SELECT counted_at_epoch_ms::text, revision::text, due::text, due_soon::text, without_days::text,
          not_understood::text, not_understood_versions_json, not_read::text, not_read_versions_json, not_whole::text
        FROM ${countTable}
      `,
    });
    return row === undefined ? null : {
      countedAtEpochMs: whole(row.counted_at_epoch_ms), revision: whole(row.revision), due: whole(row.due), dueSoon: whole(row.due_soon), withoutDays: whole(row.without_days),
      notUnderstood: { instances: whole(row.not_understood), versions: readVersions(row.not_understood_versions_json) },
      notRead: { instances: whole(row.not_read), versions: readVersions(row.not_read_versions_json) }, notWhole: whole(row.not_whole),
    };
  }
}

/**
 * Keeps the numbers that the page Incidents shows. `step` first gives a time to ended instances that have none, a thousand of them, and counts
 * once all have one, so that no count after an update passes over them.
 */
export class PostgresqlHistoryDeletionStep {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query">) {}

  /** What is to be written under the lease, if anything is. */
  async step(): Promise<Readonly<{ apply: (session: Pick<PostgresqlSession, "query">) => Promise<void> }>> {
    if (await this.#date()) return { apply: async () => undefined };
    const query = await this.#count();
    return { apply: async (session) => { await session.query(query); } };
  }

  /** Whether there was an instance without a time. One that another transaction holds waits for the next step. */
  async #date(): Promise<boolean> {
    const { rows: [row] } = await this.runtime.query({
      text: `
        WITH undated AS MATERIALIZED (${undatedSql} ORDER BY ordinal LIMIT ${String(datedAtOnce)} FOR UPDATE SKIP LOCKED), dated AS (
          UPDATE ${processes} AS process SET ended_at_epoch_ms = ${nowSql} FROM undated WHERE process.ordinal = undated.ordinal
        )
        SELECT EXISTS (${undatedSql}) AS any_undated
      `,
    });
    return row?.any_undated === true;
  }

  async #count(): Promise<Readonly<{ text: string; values: readonly unknown[] }>> {
    const { rows: [row] } = await this.runtime.query({ text: historyDeletionCountSql });
    if (row === undefined) throw new Error("the ended instances have no count");
    return {
      text: `
        INSERT INTO ${countTable} AS stored (counted_at_epoch_ms, revision, due, due_soon, without_days, not_understood, not_understood_versions_json, not_read, not_read_versions_json, not_whole)
        VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10)
        ON CONFLICT (singleton) DO UPDATE SET
          counted_at_epoch_ms = excluded.counted_at_epoch_ms, revision = excluded.revision, due = excluded.due, due_soon = excluded.due_soon, without_days = excluded.without_days,
          not_understood = excluded.not_understood, not_understood_versions_json = excluded.not_understood_versions_json,
          not_read = excluded.not_read, not_read_versions_json = excluded.not_read_versions_json, not_whole = excluded.not_whole
      `,
      values: [
        row.counted_at, row.revision, row.due, row.due_soon, row.without_days, row.not_understood, JSON.stringify(namedVersions(row.not_understood_versions)),
        row.not_read, JSON.stringify(namedVersions(row.not_read_versions)), row.not_whole,
      ],
    };
  }
}

/** Up to `maximumCountedHistories` ended instances of the versions that `of` selects, over the index that holds ended ones alone. */
const endedSql = (of: string, range = ""): string => `(
  SELECT count(*) FROM (
    SELECT 1 FROM version CROSS JOIN LATERAL (
      SELECT 1 FROM ${processes} AS process
      WHERE process.process_id = version.process_id AND process.definition_version = version.definition_version
        AND ${deletableSql("process")} ${range}
      ORDER BY process.ended_at_epoch_ms LIMIT ${String(maximumCountedHistories)}
    ) AS ended
    WHERE ${of} LIMIT ${String(maximumCountedHistories)}
  ) AS counted
)::text`;

/** The first versions of a kind, each as the bytes of its Process and its number. */
const namedSql = (kind: "notUnderstood" | "notRead"): string => `COALESCE((
  SELECT jsonb_agg(jsonb_build_array(encode(named.process_id, 'hex'), named.definition_version::text) ORDER BY named.process_id, named.definition_version)
  FROM (
    SELECT process_id, definition_version FROM version WHERE kind = '${kind}' ORDER BY process_id, definition_version LIMIT ${String(maximumNamedDeletionVersions)}
  ) AS named
), '[]'::jsonb)`;

/** The versions with ended instances, found by one step through the index from each to the next, whatever the number of their instances. */
export const endedVersionSql = `ended_version AS (
  (
    SELECT process.process_id, process.definition_version FROM ${processes} AS process WHERE ${deletableSql("process")}
    ORDER BY process.process_id, process.definition_version, process.ended_at_epoch_ms LIMIT 1
  )
  UNION ALL
  SELECT following.process_id, following.definition_version
  FROM ended_version AS one CROSS JOIN LATERAL (
    SELECT process.process_id, process.definition_version FROM ${processes} AS process
    WHERE ${deletableSql("process")} AND (process.process_id, process.definition_version) > (one.process_id, one.definition_version)
    ORDER BY process.process_id, process.definition_version, process.ended_at_epoch_ms LIMIT 1
  ) AS following
)`;

/**
 * All numbers of a count, without the instances that were deleted or are held back. No number reads more entries than it can tell. The instances
 * that are open, and those within their days, are not read. Each part asks for the order of that index, or PostgreSQL could take another one,
 * which holds the open instances too.
 *
 * A version without a record of its days is joined only to be told as one that was not read. Whatever deletes joins the record inward: taken
 * for a version without days it could lose its instances to the default.
 */
export const historyDeletionCountSql = `
  WITH RECURSIVE ${endedVersionSql}, setting AS MATERIALIZED (
    SELECT last.revision, last.default_days, ${nowSql} AS now
    FROM (SELECT 1) AS always LEFT JOIN (${lastChangeSql}) AS last ON true
  ), version AS MATERIALIZED (
    SELECT one.process_id, one.definition_version, COALESCE(kept.kind, 'notRead') AS kind,
      setting.now - (CASE kept.kind WHEN 'days' THEN kept.days WHEN 'none' THEN setting.default_days END)::bigint * ${String(dayMs)} AS due_until
    FROM ended_version AS one
    CROSS JOIN setting
    LEFT JOIN bpmn_platform.version_history_days AS kept ON kept.process_id = one.process_id AND kept.version = one.definition_version
  )
  SELECT setting.now::text AS counted_at, COALESCE(setting.revision, 0)::text AS revision,
    ${endedSql("version.due_until IS NOT NULL", "AND process.ended_at_epoch_ms <= version.due_until")} AS due,
    ${endedSql("version.due_until IS NOT NULL", `AND process.ended_at_epoch_ms > version.due_until AND process.ended_at_epoch_ms <= version.due_until + ${String(deletionSoonDays * dayMs)}`)} AS due_soon,
    ${endedSql("version.kind = 'none' AND version.due_until IS NULL")} AS without_days,
    ${endedSql("version.kind = 'notUnderstood'")} AS not_understood,
    ${endedSql("version.kind = 'notRead'")} AS not_read,
    (SELECT count(*) FROM (
      SELECT 1 FROM ${processes} WHERE NOT counted AND observation = 'closed' AND ${anyKeySql("process_instance_id")} LIMIT ${String(maximumCountedHistories)}
    ) AS unsettled)::text AS not_whole,
    ${namedSql("notUnderstood")} AS not_understood_versions,
    ${namedSql("notRead")} AS not_read_versions
  FROM setting
`;

/** One whose name is damaged is left out, or it would keep every number from the page. */
function namedVersions(found: unknown): readonly (readonly [string, number])[] {
  return (found as readonly (readonly [string, string])[]).flatMap(([processId, version]) => {
    try {
      return [[decodeExactText(Buffer.from(processId, "hex")), Number(version)] as const];
    } catch {
      return [];
    }
  });
}

function readVersions(encoded: unknown): PublicStayingInstances["versions"] {
  const versions = parseStoredJson(encoded, "the stored versions whose instances stay");
  if (!Array.isArray(versions)) throw damaged();
  return versions.map((version: unknown) => {
    if (!Array.isArray(version) || typeof version[0] !== "string") throw damaged();
    return { processId: version[0], version: whole(version[1]) };
  });
}

function readChange({ revision, actor_id: actorId, changed_at_epoch_ms: changedAt, is_on: isOn, default_days: defaultDays, deletes_from_epoch_ms: from }: PostgresqlRow): HistoryDeletionChange {
  if (!(actorId instanceof Uint8Array) || typeof isOn !== "boolean") throw damaged();
  return {
    revision: whole(revision), actorId: decodeExactText(actorId), isOn, changedAtEpochMs: whole(changedAt),
    defaultDays: defaultDays === null ? null : whole(defaultDays), deletesFromEpochMs: from === null ? null : whole(from),
  };
}

/** PostgreSQL tells a bigint as text. */
function whole(value: unknown): number {
  const number = typeof value === "string" && value !== "" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number)) throw damaged();
  return number;
}

function damaged(): UndecodableValueError {
  return new UndecodableValueError("the stored setting or count of the deletion cannot be read");
}
