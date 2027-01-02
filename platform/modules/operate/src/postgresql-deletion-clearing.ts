import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { rowsOfInstances } from "@bpmn-lean/platform-recovery-runtime";
import type { InstanceRows } from "@bpmn-lean/platform-recovery-runtime";

import { deletionInForceSql, heldBackDueSql, keyBytes } from "./postgresql-deletion-decision.js";
import { dayMs, nowSql } from "./postgresql-history-deletion.js";
import type { StoredKind } from "./sent-command-storage.js";
import { forgottenAnswerLaterMs } from "./sent-commands.js";
import type { FinalSendResult, SentReceivers } from "./sent-commands.js";

type Session = Pick<PostgresqlSession, "query">;
type SentKind = StoredKind<SentReceivers, FinalSendResult>["kind"];

const processes = "bpmn_platform.operate_process_instances";
const restTable = "bpmn_platform.operate_history_deletion_rest";
const sentCommands = "bpmn_platform.operate_sent_commands";

/** How long the data of an instance stays after the decision, so that an export that began before can end. */
const clearedAfterMs = 3_600_000;
/** The longest pause in which nobody decides or clears. */
export const longestDeletionRestMs = 60_000;

const instance = "process_instance_id";
const hosting = "hosting_process_instance_id";

/** What this module stores of an instance beside its registration, in the order in which the foreign keys let it go. The entries about its operators' actions go before. */
export const operateRows: readonly InstanceRows[] = [
  rowsOfInstances({ name: "operate_released_instance_watch", instance }),
  rowsOfInstances({ name: "operate_released_instances", instance }),
  rowsOfInstances({ name: "operate_taken_up_instances", instance }),
  rowsOfInstances({ name: "operate_business_keys", instance: hosting }),
  rowsOfInstances({ name: "operate_step_contributions", instance, long: ["contribution_json"] }),
  rowsOfInstances({ name: "operate_execution_history_gaps", instance }),
  rowsOfInstances({ name: "operate_execution_publication_records", instance, long: ["record_json"] }),
  rowsOfInstances({ name: "operate_execution_publication_batches", instance, long: ["batch_json"] }),
  rowsOfInstances({ name: "operate_execution_publications", instance, long: ["identity_json", "current_json"] }),
  rowsOfInstances({ name: "operate_flow_node_occurrences", instance: hosting, long: ["occurrence_json"] }),
  rowsOfInstances({ name: "operate_flow_node_occurrence_batches", instance, long: ["batch_json"] }),
  rowsOfInstances({ name: "operate_flow_node_occurrence_publications", instance, long: ["identity_json"] }),
  rowsOfInstances({ name: "operate_history_faults", instance, long: ["evidence"] }),
  rowsOfInstances({ name: "operate_incident_actions", instance: hosting, long: ["binding_json", "result_json"], leases: { family: "operate.incident-action", itemKey: "action_id" } }),
  rowsOfInstances({ name: "operate_reading_wishes", instance }),
  rowsOfInstances({ name: "operate_unrecorded_instances", instance, long: ["definition_json"] }),
];

/** What is removed with the registrations, by `removeOperateRegistrations`. */
export const operateRegistrationTables = ["operate_history_deletion_held_back", "operate_process_instances"] as const;

/** The Messages whose answers name the instances, as far as Temporal has forgotten them, so that nobody can send one a second time. `retentionMs` is how long it keeps an ended Run, `null` where nobody knows. */
export function sentMessageRows(retentionMs: number | null): InstanceRows {
  return rowsOfInstances({
    name: "operate_sent_commands", instance: "named_process_instance_id", long: ["value_names_json", "result_json"],
    only: retentionMs === null ? "false" : `stored.answered_at_epoch_ms < ${nowSql} - ${String(retentionMs + forgottenAnswerLaterMs)}`,
  });
}

/**
 * Whether the instance that the expression names is registered here, also as a deleted one whose data is not cleared yet. Written so that it is looked up by its key:
 * for an `EXISTS` PostgreSQL may read all registrations once.
 */
export const isRegisteredSql = (named: string): string => `COALESCE((SELECT true FROM ${processes} AS registered WHERE registered.process_instance_id = ${named} LIMIT 1), false)`;

/**
 * Picks and locks the Messages or the Signals whose answers name no instance and are older than `days`, those answered first at the front, up to `limit` of them and `bytes` of
 * what is stored outside their rows, and always one. None goes before Temporal has forgotten its answer, or the same one could be sent once more. Most such Messages reached
 * nobody. Of a few the engine did not tell in time which instance hosts the one that it reached. A Signal goes to many, so no instance takes it along. The keys are their identifiers.
 */
export async function pickOldCommands(
  session: Session, { kind, days, retentionMs, limit, bytes, only, except }: Readonly<{ kind: SentKind; days: number; retentionMs: number; limit: number; bytes: number; only: readonly string[] | null; except: readonly string[] }>,
): Promise<Readonly<{ keys: readonly string[]; isFull: boolean }>> {
  const { rows } = await session.query({
    text: `
      SELECT encode(sent.command_id, 'hex') AS key, COALESCE(pg_column_size(sent.result_json), 0) + pg_column_size(sent.value_names_json) AS size FROM ${sentCommands} AS sent
      WHERE sent.kind = '${kind}' AND sent.named_process_instance_id IS NULL AND sent.answered_at_epoch_ms <= ${nowSql} - $1::bigint
        AND sent.command_id <> ALL($3::bytea[]) ${only === null ? "" : "AND sent.command_id = ANY($4::bytea[])"}
      ORDER BY sent.answered_at_epoch_ms LIMIT $2 FOR UPDATE SKIP LOCKED
    `,
    values: [Math.max(days * dayMs, retentionMs + forgottenAnswerLaterMs), limit, keyBytes(except), ...only === null ? [] : [keyBytes(only)]],
  });
  let total = 0;
  const beyond = rows.findIndex(({ size }, index) => (total += Number(size)) > bytes && index > 0);
  return { keys: (beyond === -1 ? rows : rows.slice(0, beyond)).map(({ key }) => key as string), isFull: beyond !== -1 || rows.length === limit };
}

/** Removes Messages or Signals by their identifiers. With the limit each is looked up by its key also where PostgreSQL takes the table for small. */
export async function removeCommands(session: Session, kind: SentKind, keys: readonly string[]): Promise<void> {
  await session.query({
    text: `
      DELETE FROM ${sentCommands} WHERE ctid = ANY(ARRAY(
        SELECT command.place FROM unnest($1::bytea[]) AS given (command_id) CROSS JOIN LATERAL (
          SELECT sent.ctid AS place FROM ${sentCommands} AS sent WHERE sent.kind = '${kind}' AND sent.command_id = given.command_id LIMIT 1
        ) AS command
      ))
    `,
    values: [keyBytes(keys)],
  });
}

/** Those of the instances that the answer to a Message names which still stays, each with the time from which the last one may go, `null` where nobody knows it. */
export async function instancesWithMessages(session: Session, keys: readonly string[], retentionMs: number | null): Promise<ReadonlyMap<string, number | null>> {
  const { rows } = await session.query({
    text: `
      SELECT encode(named_process_instance_id, 'hex') AS key, max(answered_at_epoch_ms)::text AS answered_at
      FROM ${sentCommands} WHERE named_process_instance_id = ANY($1::bytea[]) GROUP BY named_process_instance_id
    `,
    values: [keyBytes(keys)],
  });
  return new Map(rows.map(({ key, answered_at: answeredAt }) => [key as string, retentionMs === null ? null : Number(answeredAt) + retentionMs + forgottenAnswerLaterMs]));
}

/** A deleted instance whose data is still there, whole or, where `isBegun`, in part. */
export type InstanceToClear = Readonly<{ key: string; isBegun: boolean; /** Whether the days of its version are over as they stand now. */ isDue: boolean }>;

/** `behindMs` is for how long the first of those whose data is whole has waited beyond its hour. */
export type PickedToClear = Readonly<{ begun: readonly InstanceToClear[]; whole: readonly InstanceToClear[]; behindMs: number }>;

/**
 * Picks up to `limit` instances of which some data went, and as many whose data is whole, those decided on first at the front and those of one time by
 * their keys. The index has no key, so which of one time the limit takes is open: each of the others is picked as soon as those before it are gone. While the deletion is
 * on, the latter are those whose hour is over, and one decided on in a time to come is from before the clock was put back. While it is off
 * they are all those that are to come back, and none of the former. `only` is the one instance to look at, where there is one, and else those of `except`
 * are passed over.
 */
export async function pickInstancesToClear(
  session: Session, { inForce, limit, only, except = [] }: Readonly<{ inForce: Readonly<{ defaultDays: number | null }> | null; limit: number; only: string | null; except?: readonly string[] | undefined }>,
): Promise<PickedToClear> {
  const some = (isBegun: boolean, when: string) => `(
    SELECT process.process_instance_id, process.process_id, process.definition_version, process.ended_at_epoch_ms, process.deleted_at_epoch_ms, process.clearing_began
    FROM ${processes} AS process
    WHERE process.observation = 'deleted' AND NOT process.deletion_held AND process.clearing_began = ${String(isBegun)} ${when} ${only !== null ? "AND process.process_instance_id = $3" : except.length === 0 ? "" : "AND process.process_instance_id <> ALL($3::bytea[])"}
    ORDER BY process.clearing_began, process.deleted_at_epoch_ms LIMIT $2
  )`;
  const picked = inForce === null ? some(false, "") : [
    some(true, ""),
    some(false, `AND process.deleted_at_epoch_ms <= ${nowSql} - ${String(clearedAfterMs)}`),
    some(false, `AND process.deleted_at_epoch_ms > ${nowSql} + ${String(clearedAfterMs)}`),
  ].reduce((all, one) => `${all} UNION ALL ${one}`);
  const query = {
    text: `
      SELECT encode(picked.process_instance_id, 'hex') AS key, picked.clearing_began AS is_begun, (${nowSql} - ${String(clearedAfterMs)} - picked.deleted_at_epoch_ms)::text AS behind_ms,
        COALESCE(picked.ended_at_epoch_ms <= ${nowSql} - (CASE kept.kind WHEN 'days' THEN kept.days WHEN 'none' THEN $1::integer END)::bigint * ${String(dayMs)}, false) AS is_due
      FROM (${picked}) AS picked
      LEFT JOIN bpmn_platform.version_history_days AS kept ON kept.process_id = picked.process_id AND kept.version = picked.definition_version
    `,
    values: [inForce?.defaultDays ?? null, limit, ...only !== null ? [Buffer.from(only, "hex")] : except.length === 0 ? [] : [keyBytes(except)]],
  };
  // The one instance is found by its key, and nothing but all the others would come in order.
  const { rows } = only === null ? await inOrderOfIndex(session, async () => await session.query(query)) : await session.query(query);
  const found = rows.map(({ key, is_begun: isBegun, is_due: isDue, behind_ms: behindMs }) => ({ key: key as string, isBegun: isBegun === true, isDue: isDue === true, behindMs: Number(behindMs) }));
  // Each part came from the index in order, and PostgreSQL may have mixed them when it joined the days. Those of one decision have the same time.
  found.sort((one, other) => other.behindMs - one.behindMs || (one.key < other.key ? -1 : 1));
  const whole = found.filter(({ isBegun }) => !isBegun).slice(0, limit);
  return { begun: found.filter(({ isBegun }) => isBegun), whole, behindMs: whole.reduce((longest, { behindMs }) => Math.max(longest, behindMs), 0) };
}

/**
 * Runs `query` while PostgreSQL may not sort, so that it takes the rows from an index in their order and ends at the limit. Left to choose, it reads and sorts all
 * rows where it takes them for few, as after a restore, and would do so again for each part of them.
 */
export async function inOrderOfIndex<Found>(session: Session, query: () => Promise<Found>): Promise<Found> {
  const { rows: [before] } = await session.query({ text: "WITH before AS MATERIALIZED (SELECT current_setting('enable_sort') AS sorts) SELECT sorts, set_config('enable_sort', 'off', true) FROM before" });
  const found = await query();
  await session.query({ text: "SELECT set_config('enable_sort', $1, true)", values: [before?.sorts ?? "on"] });
  return found;
}

/** Shows instances again whose data is whole, because the deletion was turned off or their version keeps them longer now. */
export async function bringOperateBack(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({ text: `UPDATE ${processes} SET observation = 'closed', deleted_at_epoch_ms = NULL WHERE process_instance_id = ANY($1::bytea[])`, values: [keyBytes(keys)] });
}

/** Notes that some data of the instances went, so that they cannot come back. */
export async function noteClearingBegan(session: Session, keys: readonly string[]): Promise<void> {
  await session.query({ text: `UPDATE ${processes} SET clearing_began = true WHERE process_instance_id = ANY($1::bytea[])`, values: [keyBytes(keys)] });
}

/** Removes the registrations of instances of which nothing else is left, and counts them for their version. */
export async function removeOperateRegistrations(session: Session, keys: readonly string[]): Promise<void> {
  const values = [keyBytes(keys)];
  await session.query({ text: "DELETE FROM bpmn_platform.operate_history_deletion_held_back WHERE process_instance_id = ANY($1::bytea[])", values });
  await session.query({
    text: `
      WITH gone AS (DELETE FROM ${processes} WHERE process_instance_id = ANY($1::bytea[]) RETURNING process_id, definition_version)
      INSERT INTO bpmn_platform.operate_deleted_instances AS counted (process_id, definition_version, deleted)
      SELECT process_id, definition_version, count(*) FROM gone GROUP BY process_id, definition_version
      ON CONFLICT (process_id, definition_version) DO UPDATE SET deleted = counted.deleted + excluded.deleted
    `,
    values,
  });
}

/** Finds a row while a rest lasts. One that ends later than the longest one is from before the clock was put back. */
const restingSql = `SELECT 1 FROM ${restTable} WHERE rests_until_epoch_ms > ${nowSql} AND rests_until_epoch_ms <= ${nowSql} + ${String(longestDeletionRestMs)}`;

/**
 * Finds a row while somebody has to decide or clear: outside a rest, where the deletion is in force, or where it is not and instances that were decided on
 * are still to come back.
 */
export const instanceDeletionDueSql = `
  SELECT 1 WHERE NOT EXISTS (${restingSql}) AND (
    EXISTS (${deletionInForceSql}) OR EXISTS (${heldBackDueSql})
    OR EXISTS (SELECT 1 FROM ${processes} WHERE observation = 'deleted' AND NOT deletion_held AND NOT clearing_began)
  )
`;

/** Whether nobody may decide or clear now. Asked under the lease, it also knows of the rest that the turn before left at its end. */
export async function isDeletionResting(session: Session): Promise<boolean> {
  return (await session.query({ text: restingSql })).rows.length > 0;
}

/** Lets nobody decide or clear for so long. */
export async function restFromDeletion(session: Session, forMs: number): Promise<void> {
  await session.query({
    text: `
      INSERT INTO ${restTable} (rests_until_epoch_ms) VALUES (${nowSql} + $1::bigint)
      ON CONFLICT (singleton) DO UPDATE SET rests_until_epoch_ms = excluded.rests_until_epoch_ms
    `,
    values: [Math.ceil(forMs)],
  });
}
