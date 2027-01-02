/** Which rows an ended instance has, and how the trial copies them under names of their own. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

const { clearedTables } = await import(new URL("../../../dist/deletion-clearing.js", import.meta.url).href) as typeof import("../../../src/deletion-clearing.ts");

/** A table with rows of one instance: its column with the instance, the order of its rows, and the revision at which the product writes each, where it writes them one after the other. */
type Table = Readonly<{ name: string; key: string; order: string; phase: string }>;
const hosting = "hosting_process_instance_id";
const ordered: Readonly<Record<string, readonly [order: string, phase: string]>> = {
  operate_execution_publication_records: ["revision", "batch_from_revision"], operate_execution_publication_batches: ["from_revision", "from_revision"],
  operate_flow_node_occurrences: ["start_revision, start_index", "start_revision"], operate_flow_node_occurrence_batches: ["from_revision", "from_revision"],
  operate_incident_action_audit_outbox: ["ordinal", "ordinal"], audit_incident_events: ["ordinal", "ordinal"], work_audit_outbox: ["ordinal", "ordinal"], audit_work_events: ["ordinal", "ordinal"],
  operate_incident_actions: ["action_id", "0"], work_actions: ["action_id", "0"], work_completions: ["action_id", "0"], work_claims: ["element_id, activation", "0"],
};
const hosted = ["operate_business_keys", "operate_flow_node_occurrences", "operate_incident_action_audit_outbox", "audit_incident_events", "operate_incident_actions", "work_audit_outbox", "audit_work_events", "work_actions", "work_completions", "work_claims"];
/** What the program under test clears, and the note. Two tables have a key of their own kind, and no instance of the trial has a row there. */
export const tables: readonly Table[] = [...clearedTables.filter((name) => !["recovery_leases", "action_history_damage"].includes(name)), "confirmed_process_instances"].map((name) => {
  const key = hosted.includes(name) ? hosting : name === "operate_sent_commands" ? "named_process_instance_id" : "process_instance_id";
  const [order, phase] = ordered[name] ?? [key, "0"];
  return { name, key, order, phase };
});
/** The note stays: its row is emptied and not removed. */
export const noteTable = "confirmed_process_instances";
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

/** The instance's own name under `number`. */
export const freshNameSql = (template: Template, id: string): string => template.tokens.find(({ text }) => text === id)!.fresh;
/** The instance's own name under the number `$1`. */
export const nameSql = (template: Template, id: string): string => `SELECT ${freshNameSql(template, id)} AS id FROM generate_series($1::bigint, $1::bigint) AS number`;
