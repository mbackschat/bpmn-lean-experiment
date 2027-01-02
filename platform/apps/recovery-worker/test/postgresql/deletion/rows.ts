/** Which rows an ended instance has, how the trial copies them under names of their own, and how it clears them again. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/**
 * Every table with rows of one instance, in the order in which the foreign keys let them go: its column with the instance, the order of its rows,
 * and the revision at which the product writes each, where it writes them one after the other.
 */
type Table = Readonly<{ name: string; key: string; order: string; phase: string }>;
const table = (name: string, key = "process_instance_id", order = key, phase = "0"): Table => ({ name, key, order, phase });
const hosting = "hosting_process_instance_id";
export const tables: readonly Table[] = [
  table("operate_released_instance_watch"), table("operate_released_instances"), table("operate_taken_up_instances"),
  table("operate_business_keys", hosting), table("operate_step_contributions"), table("operate_execution_history_gaps"),
  table("operate_execution_publication_records", "process_instance_id", "revision", "batch_from_revision"),
  table("operate_execution_publication_batches", "process_instance_id", "from_revision", "from_revision"),
  table("operate_execution_publications"),
  table("operate_flow_node_occurrences", hosting, "start_revision, start_index", "start_revision"),
  table("operate_flow_node_occurrence_batches", "process_instance_id", "from_revision", "from_revision"),
  table("operate_flow_node_occurrence_publications"), table("operate_history_faults"),
  table("operate_incident_action_audit_outbox", hosting, "ordinal", "ordinal"), table("audit_incident_events", hosting, "ordinal", "ordinal"), table("operate_incident_actions", hosting, "action_id"),
  table("work_audit_outbox", hosting, "ordinal", "ordinal"), table("audit_work_events", hosting, "ordinal", "ordinal"),
  table("work_actions", hosting, "action_id"), table("work_completions", hosting, "action_id"), table("work_claims", hosting, "element_id, activation"),
  table("instance_readings"), table("operate_reading_wishes"), table("operate_unrecorded_instances"),
  table("definition_starts_by_hand"), table("message_start_publications"),
  table("work_processes"), table("operate_process_instances"), table("confirmed_process_instances"),
];
/** The note stays: its row is emptied and not removed. */
export const noteTable = "confirmed_process_instances";
/** The families whose work names an instance alone. Their rows are looked up by their primary key. */
const leaseFamilies = ["instances.reading", "operate.step-statistics", "definitions.confirmed-registration", "definitions.direct-start"];

export const literal = (text: string): string => `'${text.replaceAll("'", "''")}'`;
export const nowSql = "floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint";

/** A text that no two instances share, and where a copy gets its own: everything but the last 32 digits stays. */
type Token = Readonly<{ text: string; fresh: string }>;
type Column = Readonly<{ name: string; type: string; isIdentity: boolean; tokens: readonly number[] }>;
export type Template = Readonly<{ tokens: readonly Token[]; tables: readonly Readonly<{ name: string; rows: number; bytes: number; columns: readonly Column[] }>[] }>;

/** Keeps the rows of the instance `id` beside the product's tables, and finds out in which columns its own texts stand. */
export async function takeTemplate(runtime: PostgresqlRuntime, id: string, startId: string): Promise<Template> {
  for (const { name, key, order, phase } of tables) {
    await runtime.query({
      text: `CREATE TABLE bpmn_trial.${name} AS SELECT row_number() OVER (ORDER BY ${order}) AS trial_seq, (${phase})::bigint AS trial_phase, stored.*
        FROM bpmn_platform.${name} AS stored WHERE ${key} = ${literal(id)}::bytea`,
    });
  }
  const texts = new Set([id, startId]);
  for (const { name } of tables) {
    for (const column of ["action_id", "event_id"]) {
      const { rows: [has] } = await runtime.query({ text: "SELECT 1 FROM information_schema.columns WHERE table_schema = 'bpmn_trial' AND table_name = $1 AND column_name = $2", values: [name, column] });
      if (has === undefined) continue;
      for (const { text } of (await runtime.query({ text: `SELECT DISTINCT convert_from(${column}, 'UTF8') AS text FROM bpmn_trial.${name}` })).rows) texts.add(String(text));
    }
  }
  // A claim's name can hold the name of the completion after it, so the longer one is replaced first.
  const tokens = [...texts].toSorted((left, right) => right.length - left.length).map((text, index): Token => {
    const digest = `md5('${String(index)}:' || number)`;
    if (/^[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}$/u.test(text)) return { text, fresh: `${digest}::uuid::text` };
    assert.match(text, /.{32}$/u, `the text ${text} is too short to get a name of its own`);
    return { text, fresh: `${literal(text.slice(0, -32))} || ${digest}` };
  });
  const found = [];
  for (const { name } of tables) {
    const { rows: [size] } = await runtime.query({ text: `SELECT count(*)::int AS rows, COALESCE(sum(pg_column_size(stored.*)), 0)::int AS bytes FROM bpmn_trial.${name} AS stored` });
    if (Number(size!.rows) === 0) continue;
    const { rows } = await runtime.query({
      text: `SELECT column_name::text AS name, data_type::text AS type, is_identity = 'YES' AS is_identity FROM information_schema.columns
        WHERE table_schema = 'bpmn_platform' AND table_name = $1 AND is_generated = 'NEVER' ORDER BY ordinal_position`,
      values: [name],
    });
    const columns: Column[] = [];
    for (const { name: column, type, is_identity: isIdentity } of rows) {
      const own: number[] = [];
      if (["bytea", "text", "jsonb"].includes(String(type))) {
        const text = type === "bytea" ? `convert_from(${String(column)}, 'UTF8')` : `${String(column)}::text`;
        for (const [index, token] of tokens.entries()) {
          const { rows: [row] } = await runtime.query({ text: `SELECT COALESCE(bool_or(position(${literal(token.text)} IN ${text}) > 0), false) AS holds FROM bpmn_trial.${name}` });
          if (row!.holds === true) own.push(index);
        }
      }
      columns.push({ name: String(column), type: String(type), isIdentity: isIdentity === true, tokens: own });
    }
    found.push({ name, rows: Number(size!.rows), bytes: Number(size!.bytes), columns });
  }
  return { tokens, tables: found };
}

/**
 * The statement that gives the instances with the numbers `$1` to `$2` the rows of `name`, those of the revision `$3` alone where `isOnePhase`. `own` has
 * the values that a copy does not take over, by column, which may name `fresh.number`, `stored.trial_seq` and further parameters. The rows of a table come in the order of the steps, so an instance's own lie among those of all others of the same portion, as they do where many run at once.
 */
export function copySql(template: Template, name: string, own: Readonly<Record<string, string>>, isOnePhase = false): string {
  const { columns } = template.tables.find((each) => each.name === name)!;
  const used = [...new Set(columns.flatMap(({ tokens }) => tokens))];
  const values = columns.map(({ name: column, type, tokens }) => {
    if (own[column] !== undefined) return own[column];
    if (tokens.length === 0) return `stored.${column}`;
    const text = tokens.reduce((inner, index) => `replace(${inner}, ${literal(template.tokens[index]!.text)}, fresh.t${String(index)})`, type === "bytea" ? `convert_from(stored.${column}, 'UTF8')` : `stored.${column}::text`);
    return type === "bytea" ? `convert_to(${text}, 'UTF8')` : type === "jsonb" ? `(${text})::jsonb` : text;
  });
  return `
    WITH fresh AS MATERIALIZED (SELECT ${["number", ...used.map((index) => `${template.tokens[index]!.fresh} AS t${String(index)}`)].toString()} FROM generate_series($1::bigint, $2::bigint) AS number)
    INSERT INTO bpmn_platform.${name} (${columns.map(({ name: column }) => column).toString()}) OVERRIDING SYSTEM VALUE
    SELECT ${values.toString()} FROM bpmn_trial.${name} AS stored CROSS JOIN fresh${isOnePhase ? " WHERE stored.trial_phase = $3::bigint" : ""} ORDER BY stored.trial_seq, fresh.number`;
}

/** The instance's own name under the number `$1`. */
export const nameSql = (template: Template, id: string): string => `SELECT ${template.tokens.find(({ text }) => text === id)!.fresh} AS id FROM generate_series($1::bigint, $1::bigint) AS number`;

/** The tables that lose rows, which the design has cleaned up as soon as 1 % of their rows changed, as 0056 does for others. */
const cleanedSql = tables.map(({ name }) => `ALTER TABLE bpmn_platform.${name} SET (autovacuum_vacuum_scale_factor = 0.01, autovacuum_analyze_scale_factor = 0.01);`);

/** What the design adds to the tables, without which nothing could be found or noted. */
export const designSql = `
  ${cleanedSql.reduce((all, one) => `${all}\n  ${one}`)}
  ALTER TABLE bpmn_platform.operate_process_instances ADD COLUMN ended_at_epoch_ms bigint, ADD COLUMN decided_at_epoch_ms bigint;
  ALTER TABLE bpmn_platform.confirmed_process_instances ADD COLUMN deleted_at_epoch_ms bigint, ADD COLUMN deleted_after_days integer;
  CREATE TABLE bpmn_platform.action_history_marks (history text NOT NULL, thousand bigint NOT NULL, bits bit(1000) NOT NULL, last_deleted_on date NOT NULL, PRIMARY KEY (history, thousand));
  CREATE TABLE bpmn_platform.deleted_instances (process_id bytea NOT NULL, definition_version bigint NOT NULL, deleted bigint NOT NULL, PRIMARY KEY (process_id, definition_version));
  CREATE INDEX operate_process_instances_ended_idx ON bpmn_platform.operate_process_instances (process_id, definition_version, ended_at_epoch_ms) WHERE observation = 'closed' AND ended_at_epoch_ms IS NOT NULL;
  CREATE INDEX operate_process_instances_decided_idx ON bpmn_platform.operate_process_instances (decided_at_epoch_ms) WHERE observation = 'deleted';
  CREATE INDEX operate_incident_actions_host_idx ON bpmn_platform.operate_incident_actions (hosting_process_instance_id);
  CREATE INDEX work_actions_host_idx ON bpmn_platform.work_actions (hosting_process_instance_id);
  CREATE INDEX work_completions_host_idx ON bpmn_platform.work_completions (hosting_process_instance_id);
  DO $$
  DECLARE
    old record;
    dropped integer := 0;
  BEGIN
    FOR old IN SELECT conrelid::regclass AS owner, conname FROM pg_constraint WHERE contype = 'c' AND (
      (conrelid IN ('bpmn_platform.operate_process_instances'::regclass, 'bpmn_platform.work_processes'::regclass) AND pg_get_constraintdef(oid) LIKE '%observation%closed%')
      OR (conrelid = 'bpmn_platform.confirmed_process_instances'::regclass AND pg_get_constraintdef(oid) LIKE '%''confirmed''%')
    ) LOOP
      EXECUTE format('ALTER TABLE %s DROP CONSTRAINT %I', old.owner, old.conname);
      dropped := dropped + 1;
    END LOOP;
    IF dropped < 4 THEN RAISE EXCEPTION 'only % of the four constraints on the states were found', dropped; END IF;
  END $$;
`;

/** Decides up to `limit` instances of a version that ended first, as the design's first short transaction, and returns how many. */
export async function decide(session: PostgresqlSession, processId: string, version: number, limit: number): Promise<number> {
  const { rowCount } = await session.query({
    text: `
      WITH due AS MATERIALIZED (
        SELECT stored.process_instance_id FROM bpmn_platform.operate_process_instances AS stored
        WHERE stored.process_id = $1 AND stored.definition_version = $2 AND stored.observation = 'closed' AND stored.ended_at_epoch_ms <= (SELECT ${nowSql} - 86400000)
        ORDER BY stored.ended_at_epoch_ms LIMIT $3 FOR UPDATE SKIP LOCKED
      ), able AS MATERIALIZED (
        SELECT due.process_instance_id FROM due
        WHERE (SELECT work.observation FROM bpmn_platform.work_processes AS work WHERE work.process_instance_id = due.process_instance_id) = 'closed'
          AND NOT EXISTS (SELECT 1 FROM bpmn_platform.work_audit_outbox AS entry WHERE entry.hosting_process_instance_id = due.process_instance_id AND NOT entry.delivered)
          AND NOT EXISTS (SELECT 1 FROM bpmn_platform.operate_incident_action_audit_outbox AS entry WHERE entry.hosting_process_instance_id = due.process_instance_id AND NOT entry.delivered)
          AND NOT EXISTS (SELECT 1 FROM bpmn_platform.work_completions AS action WHERE action.hosting_process_instance_id = due.process_instance_id AND action.state IN ('reserved', 'submitting', 'indeterminate'))
          AND NOT EXISTS (SELECT 1 FROM bpmn_platform.operate_incident_actions AS action WHERE action.hosting_process_instance_id = due.process_instance_id AND action.state IN ('reserved', 'submitting', 'indeterminate'))
      ), noted AS (
        UPDATE bpmn_platform.${noteTable} AS note SET state = 'deleted', deleted_at_epoch_ms = ${nowSql}, deleted_after_days = 1 FROM able WHERE note.process_instance_id = able.process_instance_id
      ), closed_work AS (
        UPDATE bpmn_platform.work_processes AS work SET observation = 'deleted' FROM able WHERE work.process_instance_id = able.process_instance_id
      )
      UPDATE bpmn_platform.operate_process_instances AS stored SET observation = 'deleted', decided_at_epoch_ms = ${nowSql} FROM able WHERE stored.process_instance_id = able.process_instance_id
    `,
    values: [Buffer.from(processId), version, limit],
  });
  return rowCount ?? 0;
}

export type Cleared = Readonly<{ instances: number; rows: number; entries: number }>;

/** Clears up to `limit` decided instances whole, in the order of the foreign keys. What others wait for, the marks, the count of the version and both heads, comes last. */
export async function clear(session: PostgresqlSession, limit: number): Promise<Cleared> {
  const { rows: picked } = await session.query({
    text: `SELECT process_instance_id AS id, process_id, definition_version::int AS version FROM bpmn_platform.operate_process_instances
      WHERE observation = 'deleted' ORDER BY decided_at_epoch_ms LIMIT $1 FOR UPDATE SKIP LOCKED`,
    values: [limit],
  });
  if (picked.length === 0) return { instances: 0, rows: 0, entries: 0 };
  const ids = [picked.map(({ id }) => Buffer.from(id as Uint8Array))];
  const numbers: Record<"work" | "incident", string[]> = { work: [], incident: [] };
  let rows = 0;
  for (const { name, key } of tables) {
    if (name === noteTable) continue;
    const history = name === "audit_work_events" ? "work" : name === "audit_incident_events" ? "incident" : null;
    const removed = await session.query({ text: `DELETE FROM bpmn_platform.${name} WHERE ${key} = ANY ($1::bytea[])${history === null ? "" : " RETURNING ordinal::text AS ordinal"}`, values: ids });
    rows += removed.rowCount ?? 0;
    if (history !== null) numbers[history].push(...removed.rows.map(({ ordinal }) => String(ordinal)));
  }
  rows += (await session.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE family = ANY ($2::text[]) AND item_key = ANY ($1::bytea[])", values: [...ids, leaseFamilies] })).rowCount ?? 0;
  const noted = await session.query({
    text: `UPDATE bpmn_platform.${noteTable} SET direct_intent_json = NULL, direct_start_command = NULL, starter_kind = NULL, started_by = NULL WHERE process_instance_id = ANY ($1::bytea[])`, values: ids,
  });
  assert.equal(noted.rowCount, picked.length, "an instance without a note");
  for (const [history, ordinals] of Object.entries(numbers)) {
    if (ordinals.length === 0) continue;
    await session.query({ text: "DELETE FROM bpmn_platform.action_history_damage WHERE history = $1 AND ordinal = ANY ($2::bigint[])", values: [history, ordinals] });
    await session.query({
      text: `
        INSERT INTO bpmn_platform.action_history_marks AS stored (history, thousand, bits, last_deleted_on)
        SELECT $1::text, (ordinal - 1) / 1000, bit_or(set_bit(repeat('0', 1000)::bit(1000), ((ordinal - 1) % 1000)::int, 1)), current_date FROM unnest($2::bigint[]) AS ordinal GROUP BY 2 ORDER BY 2
        ON CONFLICT (history, thousand) DO UPDATE SET bits = stored.bits | excluded.bits, last_deleted_on = excluded.last_deleted_on
      `,
      values: [history, ordinals],
    });
  }
  await session.query({
    text: `
      INSERT INTO bpmn_platform.deleted_instances AS stored (process_id, definition_version, deleted)
      SELECT process_id, version, count(*) FROM unnest($1::bytea[], $2::bigint[]) AS each (process_id, version) GROUP BY 1, 2 ORDER BY 1, 2
      ON CONFLICT (process_id, definition_version) DO UPDATE SET deleted = stored.deleted + excluded.deleted
    `,
    values: [picked.map(({ process_id: processId }) => Buffer.from(processId as Uint8Array)), picked.map(({ version }) => version)],
  });
  for (const head of ["operate_incident_snapshot_control", "work_snapshot_control"]) {
    await session.query({ text: `UPDATE bpmn_platform.${head} SET settled_losses = settled_losses + $1 WHERE singleton`, values: [picked.length] });
  }
  return { instances: picked.length, rows, entries: numbers.work.length + numbers.incident.length };
}
