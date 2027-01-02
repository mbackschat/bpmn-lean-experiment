/**
 * How long each statement of migration 0067 takes on a full stock, how much write-ahead log it writes and which tables it keeps locked until the end. The stock was
 * filled in behind that migration, so it is taken back first, and afterwards everything has to be as it was.
 */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { partMark } from "./processors.ts";

const folder = new URL("../../../../../foundation/recovery-runtime/migrations/", import.meta.url);

/** The statements of a migration one by one, without its comments. A body between two `$migration$` is one statement. */
function statementsOf(text: string): readonly string[] {
  const found: string[] = [];
  let [lines, isBody]: [string[], boolean] = [[], false];
  for (const line of text.split("\n")) {
    if (!isBody && (line.startsWith("--") || line.trim() === "")) continue;
    lines.push(line);
    if (line.includes("$migration$")) isBody = line.startsWith("DO ");
    if (isBody || !line.endsWith(";")) continue;
    found.push(lines.reduce((all, one) => `${all}\n${one}`));
    lines = [];
  }
  assert.deepEqual([lines, isBody], [[], false], "the migration does not end with a statement");
  return found;
}

/** What the schema says of every table, without the order of its columns and without the room that the trial leaves in its indexes. */
async function schemaOf(runtime: PostgresqlRuntime): Promise<readonly string[]> {
  const { rows } = await runtime.query({
    text: `
      SELECT 'column ' || table_schema || '.' || table_name || ' ' || column_name || ' ' || data_type || ' ' || is_nullable || ' ' || COALESCE(column_default, '') AS said FROM information_schema.columns WHERE table_schema IN ('bpmn_platform', 'bpmn_platform_meta')
      UNION ALL SELECT 'constraint ' || conrelid::regclass || ' ' || conname || ' ' || pg_get_constraintdef(oid) FROM pg_constraint WHERE connamespace IN ('bpmn_platform'::regnamespace, 'bpmn_platform_meta'::regnamespace) AND contype <> 'n'
      UNION ALL SELECT 'index ' || indexrelid::regclass || ' ' || regexp_replace(pg_get_indexdef(indexrelid), ' WITH \\(fillfactor=''?70''?\\)', '') FROM pg_index JOIN pg_class ON pg_class.oid = indrelid WHERE relnamespace = 'bpmn_platform'::regnamespace
      UNION ALL SELECT 'setting ' || pg_class.oid::regclass || ' ' || setting FROM pg_class, unnest(reloptions) AS setting WHERE relnamespace = 'bpmn_platform'::regnamespace AND relkind = 'r'
      ORDER BY said`,
  });
  return rows.map(({ said }) => String(said));
}

const takeBack = `
  DROP INDEX bpmn_platform.operate_process_instances_to_clear_idx, bpmn_platform.operate_sent_commands_named_idx, bpmn_platform.work_actions_host_idx, bpmn_platform.work_completions_host_idx, bpmn_platform.operate_incident_actions_open_host_idx;
  ALTER TABLE bpmn_platform.operate_process_instances DROP CONSTRAINT operate_process_instances_deletion_check, DROP COLUMN deleted_at_epoch_ms, DROP COLUMN clearing_began;
  ALTER TABLE bpmn_platform.operate_history_deletion_held_back DROP CONSTRAINT operate_history_deletion_held_back_obstacle_check,
    ADD CONSTRAINT operate_history_deletion_held_back_obstacle_check CHECK (obstacle IN ('stateUncertain', 'historyBeingRead', 'entryNotCopied', 'actionUndecided', 'engineNotAsked'));
  DROP TABLE bpmn_platform.operate_history_deletion_rest, bpmn_platform.operate_deleted_instances, bpmn_platform.action_history_marks;
  ALTER TABLE bpmn_platform.operate_sent_commands DROP CONSTRAINT operate_sent_commands_named_check, DROP COLUMN named_process_instance_id;
  DO $back$
  DECLARE changed regclass;
  BEGIN
    FOR changed IN SELECT oid::regclass FROM pg_class WHERE relnamespace = 'bpmn_platform'::regnamespace AND relkind = 'r' AND reloptions IS NOT NULL
      AND relname NOT IN ('instance_readings', 'operate_process_instances', 'work_processes')
    LOOP
      EXECUTE format('ALTER TABLE %s RESET (autovacuum_vacuum_scale_factor, autovacuum_analyze_scale_factor, autovacuum_vacuum_insert_scale_factor)', changed);
    END LOOP;
  END
  $back$;
  ALTER TABLE bpmn_platform_meta.schema_epoch DROP CONSTRAINT schema_epoch_epoch_check;
  UPDATE bpmn_platform_meta.schema_epoch SET epoch = 66;
  ALTER TABLE bpmn_platform_meta.schema_epoch ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 66)`;

/** Takes the migration back in the database of `patient` and applies it again, statement by statement in one transaction, as the product does. `messages` of the sent Messages have an answer that names an instance. */
export async function timeMigration(patient: PostgresqlRuntime, connectionString: string, messages: number, tell: (text: string) => void): Promise<void> {
  const [name, ...others] = (await readdir(folder)).filter((each) => each.startsWith("0067_"));
  assert.ok(name !== undefined && others.length === 0, "there is not just one migration 0067");
  const statements = statementsOf(await readFile(new URL(name, folder), "utf8"));
  const wanted = await schemaOf(patient);
  await patient.query({ text: takeBack });
  assert.notDeepEqual(await schemaOf(patient), wanted, "nothing was taken back");
  await patient.query({
    text: `INSERT INTO bpmn_platform.operate_sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, value_names_json, result_json, answered_at_epoch_ms)
      SELECT 'message', convert_to('of the shop ' || md5(number::text)::uuid, 'UTF8'), 'shop'::bytea, 1780000000000 + number, 1780000000000 + number, repeat('ab', 32), repeat('12', 32), 'Payment received'::bytea, 'waiting', '["amount"]',
        jsonb_build_object('kind', 'delivered', 'instance', jsonb_build_object('processInstanceId', 'instance-' || md5(number::text)::uuid, 'hostingProcessInstanceId', 'instance-' || md5(number::text)::uuid))::text, 1780000000000 + number
      FROM generate_series(1, $1::bigint) AS number`,
    values: [messages],
  });
  await patient.query({ text: "VACUUM (ANALYZE) bpmn_platform.operate_sent_commands" });
  await patient.query({ text: "CHECKPOINT" });
  const { rows: sizes } = await patient.query({
    text: `SELECT relname::text AS table, reltuples::bigint::float8 AS rows, pg_size_pretty(pg_table_size(oid)) AS size FROM pg_class WHERE relnamespace = 'bpmn_platform'::regnamespace
      AND relname IN ('operate_process_instances', 'work_actions', 'work_completions', 'operate_sent_commands', 'operate_incident_actions') ORDER BY relname`,
  });
  tell(`the stock that the migration meets: ${sizes.map(({ table, rows, size }) => `${String(table)} ${String(rows)} rows, ${String(size)}`).toString()}`);
  // The limit of each statement that the product sets (`postgresql-migrations.ts`).
  const migrating = createPostgresqlRuntime({
    connectionString, applicationName: "deletion-migration", maxConnections: 1, connectionTimeoutMs: 5_000, idleTimeoutMs: 600_000, queryTimeoutMs: 310_000, statementTimeoutMs: 300_000,
    lockTimeoutMs: 300_000, idleInTransactionSessionTimeoutMs: 300_000,
  });
  const began = performance.now();
  let [committing, written] = [0, 0];
  const heldSince = new Map<string, number>();
  try {
    await migrating.transaction(async (session) => {
      const log = async () => Number((await session.query({ text: "SELECT pg_wal_lsn_diff(pg_current_wal_insert_lsn(), '0/0')::bigint AS at" })).rows[0]!.at);
      const first = await log();
      for (const [index, text] of statements.entries()) {
        const before = await log();
        const from = performance.now();
        await session.query({ text });
        const ms = performance.now() - from;
        const { rows } = await session.query({
          text: `SELECT DISTINCT locks.relation::regclass::text AS table, locks.mode FROM pg_locks AS locks JOIN pg_class AS held ON held.oid = locks.relation
            WHERE locks.pid = pg_backend_pid() AND locks.granted AND held.relkind = 'r' AND held.relnamespace = 'bpmn_platform'::regnamespace
              AND locks.mode IN ('ShareLock', 'ShareRowExclusiveLock', 'ExclusiveLock', 'AccessExclusiveLock')`,
        });
        const fresh = rows.map(({ table, mode }) => `${String(table).replace("bpmn_platform.", "")} ${String(mode)}`).filter((each) => !heldSince.has(each));
        for (const each of fresh) heldSince.set(each, from);
        tell(`migration 0067, statement ${String(index + 1)} of ${String(statements.length)}: ${ms.toFixed(0)} ms, ${((await log() - before) / 1_048_576).toFixed(1)} MB of write-ahead log, new locks: ${fresh.toString() || "none"}: ${text.replaceAll(/\s+/gu, " ").slice(0, 110)}`);
      }
      written = await log() - first;
      committing = performance.now();
    });
  } finally { await migrating.close(); }
  const over = performance.now();
  tell(`migration 0067 in all: ${((over - began) / 1_000).toFixed(1)} s, ${(written / 1_048_576).toFixed(0)} MB of write-ahead log; the commit took ${(over - committing).toFixed(0)} ms`);
  const longest = [...heldSince].toSorted(([, one], [, other]) => one - other).slice(0, 12).map(([held, since]) => `${held} for ${((over - since) / 1_000).toFixed(1)} s`);
  tell(`migration 0067 locked ${String(heldSince.size)} times until the end, the earliest: ${longest.toString()}. AccessExclusiveLock lets nobody read or write, ShareLock nobody write, ShareUpdateExclusiveLock is not told, since it holds up neither`);
  assert.deepEqual(await schemaOf(patient), wanted, "the schema is another one than before");
  const { rows: [named] } = await patient.query({ text: "SELECT count(*)::float8 AS many FROM bpmn_platform.operate_sent_commands WHERE named_process_instance_id IS NOT NULL" });
  assert.equal(Number(named!.many), messages, "not every Message names its instance");

  // PostgreSQL looks once a minute for what it has to clean up, and a cleaning stands in its log only when it has ended.
  await patient.query({ text: `DO $part$ BEGIN RAISE LOG '${partMark}after the migration'; END $part$` });
  const from = Date.now();
  let isCleaning = true;
  while (Date.now() - from < 180_000 || (isCleaning && Date.now() - from < 1_200_000)) {
    await new Promise((resolve) => { setTimeout(resolve, 5_000); });
    const { rows: [active] } = await patient.query({ text: "SELECT count(*)::float8 AS many FROM pg_stat_activity WHERE backend_type = 'autovacuum worker'" });
    isCleaning = Number(active!.many) > 0;
  }
  tell(`after the migration PostgreSQL cleaned up by itself ${isCleaning ? "and HAD NOT ENDED" : "and had nothing left to do"} after ${((Date.now() - from) / 60_000).toFixed(1)} minutes; the lines READING cleaning, after the migration, tell of it`);
}
