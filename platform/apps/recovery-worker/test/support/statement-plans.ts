/** How PostgreSQL carries out a statement in installations that are unlike the one of the tests. */
import assert from "node:assert/strict";

import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { explainFor, plannedFor, type PlannedFor } from "../../../../foundation/postgresql-runtime/test/support/general-plan.ts";

export type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number;
  "Rows Removed by Index Recheck"?: number; "Heap Fetches"?: number; Plans?: readonly PlanNode[];
}>;
export type Explained = Readonly<{ Plan: PlanNode; "Planning Time": number; "Execution Time": number; JIT?: Readonly<{ Timing: Readonly<{ Total: number }> }> }>;

/** Replaces what PostgreSQL knows of the size of every table and of what is in it, as it is where nothing was analyzed since. */
const statistics = (pages: number, rows: number, tables = "relnamespace = 'bpmn_platform'::regnamespace AND relkind = 'r'") => `
  WITH forgotten AS (DELETE FROM pg_statistic WHERE starelid IN (SELECT oid FROM pg_class WHERE ${tables}))
  UPDATE pg_class SET relpages = ${String(pages)}, reltuples = ${String(rows)}, relallvisible = 0 WHERE ${tables}
`;

/** What an installation may have otherwise than this one, each of which makes PostgreSQL prefer other plans. `histories` are tables that grow beside the others. */
export const planSettings = (histories: readonly string[]): Readonly<Record<string, string>> => ({
  "the statistics of these rows": "SELECT 1",
  "little memory": "SET LOCAL work_mem = '64kB'",
  "much memory": "SET LOCAL work_mem = '1GB'",
  "no parallel Worker": "SET LOCAL max_parallel_workers_per_gather = 0",
  "a fast disk": "SET LOCAL random_page_cost = 1",
  "histories analyzed with one row": statistics(1, 1, `oid = ANY (ARRAY[${histories.map((table) => `'bpmn_platform.${table}'::regclass`)}])`),
  "no statistics, as after a restore": statistics(0, -1),
  "the statistics of empty tables": statistics(0, 0),
  "the size of tables with one row": statistics(1, 1),
});

/** `query` explained after `setting`, which is undone, with a plan for its values unless another is asked for. */
export async function explain(runtime: PostgresqlRuntime, options: string, query: PostgresqlQuery, setting: string, way = plannedFor.ownValues as PlannedFor): Promise<Explained> {
  return await runtime.withDedicatedSession(async (session) => {
    await session.query({ text: "BEGIN" });
    try {
      await session.query({ text: setting });
      return await explainFor(way, session, options, query) as Explained;
    } finally {
      await session.query({ text: "ROLLBACK" });
    }
  });
}

/** The rows that a step of a plan looked at in all its rounds together, also those that it did not take. */
export const rowsSeen = (node: PlanNode): number => (node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0) + (node["Rows Removed by Index Recheck"] ?? 0)) * node["Actual Loops"];

/** What is stored of one open instance for the lists. Its history plays no part in them. */
export const tablesOfOne = [
  "operate_process_instances", "work_processes", "instance_readings", "work_instance_readings", "work_open_tasks", "operate_instance_readings", "operate_open_incidents",
] as const;

/** The checksum of a copied task, whose group and named person are those of its source. */
const copiedHashSql = (source: string, prefix: string): string => {
  const text = (column: string) => `to_json(replace(convert_from(${column}, 'UTF8'), '${source}', '${prefix}' || number))::text`;
  return `sha256(convert_to('[' || ${text("process_instance_id")} || ',' || ${text("task_process_instance_id")} || ',' || ${text("element_id")} || ',' || activation || ',' || ${text("group_id")}
    || ',' || COALESCE(${text("named_person")}, 'null') || ']' || replace(shown_json, '${source}', '${prefix}' || number), 'UTF8'))`;
};

/**
 * Stores what is stored of the instance `source` for those with the numbers `first` to `last` in place of its own as well, since reading each of them
 * would take minutes. Their places in the population come `behind` so many others, and `tables` are those of which something is stored of it.
 */
export async function copyInstance(runtime: PostgresqlRuntime, source: `${string}-0`, first: number, last: number, behind = 0, tables: readonly string[] = tablesOfOne): Promise<void> {
  const prefix = source.slice(0, -1);
  await runtime.transaction(async (session) => {
    await session.query({ text: "SET LOCAL session_replication_role = replica" });
    for (const table of tables) {
      const { rows } = await session.query({
        text: `SELECT column_name::text AS name, data_type::text AS type FROM information_schema.columns
          WHERE table_schema = 'bpmn_platform' AND table_name = $1 AND is_identity = 'NO' AND is_generated = 'NEVER' ORDER BY ordinal_position`,
        values: [table],
      });
      const columns = rows.map(({ name, type }) => {
        const own: Readonly<Record<string, string>> = {
          bytea: `CASE WHEN position('${source}'::bytea IN ${String(name)}) > 0 THEN convert_to(replace(convert_from(${String(name)}, 'UTF8'), '${source}', '${prefix}' || number), 'UTF8') ELSE ${String(name)} END`,
          text: `replace(${String(name)}, '${source}', '${prefix}' || number)`,
        };
        // The checksum covers the key of the task and who may see it, as the reading calculates it.
        if (name === "shown_hash") return [name, copiedHashSql(source, prefix)] as const;
        return [String(name), name === "population_ordinal" || name === "place" ? `${name} + number + ${String(behind)}` : own[String(type)] ?? String(name)] as const;
      });
      assert.ok(columns.length > 0, table);
      await session.query({
        text: `INSERT INTO bpmn_platform.${table} (${columns.map(([name]) => name)})
          SELECT ${columns.map(([, value]) => value)} FROM bpmn_platform.${table}, generate_series($1::bigint, $2::bigint) AS number WHERE process_instance_id = '${source}'::bytea`,
        values: [first, last],
      });
    }
  });
}
