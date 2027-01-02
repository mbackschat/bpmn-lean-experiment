/**
 * Three statements that the list reads beside its pages, each as the product has it and in the proposed form, which ends after 1,001 instances. The
 * product's texts are taken from the product itself. The proposed ones stand here alone until a plan has shown that they cure the cause.
 */
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { anyKeySql, countedInstances, joinByKeySql, laterActionsValueSql, PostgresqlListFacts } from "@bpmn-lean/platform-recovery-runtime";

import type { Explained, PlanNode } from "../support/statement-plans.ts";

export const statementNames = ["behind", "done since", "ages"] as const;
export type StatementName = typeof statementNames[number];
export const formNames = ["today", "proposed"] as const;
export type FormName = typeof formNames[number];
export type Forms = Readonly<Record<StatementName, Readonly<Record<FormName, PostgresqlQuery>>>>;
/** One statement as it was asked once. `found` is how many instances it told of, and `failure` why it told nothing. */
export type Asked = Readonly<{ at: number; name: StatementName; form: FormName; ms: number; found: number | null; failure?: string }>;

/**
 * The index that the proposed form for what is behind needs: in the order of time, where the product's is in the order of the keys, and without the instances that have
 * ended. Of those the list shows the last step until a whole look finds them gone, so they would be the oldest of all and each of them looked up and left out.
 */
export const proposedIndexSql = `
  CREATE INDEX trial_behind_since_idx ON bpmn_platform.instance_readings (behind_since_epoch_ms) WHERE behind_since_epoch_ms IS NOT NULL AND read_mark <> 'missing'
`;

const tables = { registrations: "bpmn_platform.work_processes", part: "bpmn_platform.work_instance_readings" } as const;
const readings = "bpmn_platform.instance_readings";
const nowSql = "(SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint)";
const most = String(countedInstances + 1);

const isListed = `
  (SELECT process.process_instance_id FROM ${tables.registrations} AS process WHERE process.process_instance_id = reading.process_instance_id AND process.observation IN ('active', 'indeterminate')) IS NOT NULL
    AND COALESCE((SELECT part.unread_cause IS NULL FROM ${tables.part} AS part WHERE part.process_instance_id = reading.process_instance_id), false)
`;

/** How many are older than `$1`, counted to 1,001 from the oldest on, and how old the oldest is. */
const behind = `
  SELECT
    (SELECT count(*) FROM (
      SELECT 1 FROM ${readings} AS reading
      WHERE reading.behind_since_epoch_ms BETWEEN (SELECT 0) AND (SELECT ${nowSql} - $1::bigint) AND reading.read_mark <> 'missing' AND reading.read_at_epoch_ms <= ${nowSql} + 1000 AND ${isListed}
      ORDER BY reading.behind_since_epoch_ms LIMIT ${most}
    ) AS old) AS aged,
    (SELECT reading.behind_since_epoch_ms FROM ${readings} AS reading
      WHERE reading.behind_since_epoch_ms BETWEEN (SELECT 0) AND (SELECT ${String(Number.MAX_SAFE_INTEGER)}) AND reading.read_mark <> 'missing' AND reading.read_at_epoch_ms <= ${nowSql} + 1000 AND ${isListed}
      ORDER BY reading.behind_since_epoch_ms LIMIT 1) AS oldest_epoch_ms
`;

const owedOf = (table: string, outcomes: string): string => `
  WITH RECURSIVE next (candidate_key, place) AS (
    (SELECT hosting_process_instance_id, 1 FROM ${table} WHERE reading_owed AND action_outcome IN (${outcomes}) AND action_outcome = 'committed' AND ${anyKeySql("hosting_process_instance_id")}
      ORDER BY hosting_process_instance_id LIMIT 1)
    UNION ALL
    SELECT (SELECT event.hosting_process_instance_id FROM ${table} AS event
      WHERE event.reading_owed AND event.action_outcome IN (${outcomes}) AND event.action_outcome = 'committed' AND event.hosting_process_instance_id > next.candidate_key
      ORDER BY event.hosting_process_instance_id LIMIT 1), next.place + 1
    FROM next WHERE next.candidate_key IS NOT NULL AND next.place < ${most}
  ) SELECT candidate_key FROM next WHERE candidate_key IS NOT NULL
`;
/** From one instance to the next one in the index, so that it ends after 1,001 whatever PostgreSQL expects, and then the same of each as today. */
const doneSince = `
  SELECT owed.candidate_key AS process_instance_id, ${laterActionsValueSql("reading")} AS later_actions, fresh.fresh_at_epoch_ms
  FROM (
    SELECT both_modules.candidate_key FROM (
      SELECT * FROM (${owedOf("bpmn_platform.work_audit_outbox", "'committed', 'indeterminate'")}) AS of_work
      UNION SELECT * FROM (${owedOf("bpmn_platform.operate_incident_action_audit_outbox", "'committed', 'indeterminate', 'outcomeUnknown'")}) AS of_operate
    ) AS both_modules LIMIT ${most}
  ) AS owed
  ${joinByKeySql(readings, "reading", "reading.process_instance_id = owed.candidate_key")}
  ${joinByKeySql("bpmn_platform.fresh_readings", "fresh", "fresh.process_instance_id = owed.candidate_key")}
  WHERE fresh.fresh_at_epoch_ms IS NOT NULL AND ${isListed}
`;

/** The instances read longest ago come first, and nothing is older than its reading, so it ends at the first 1,001 that are older than `$1`. */
const ages = `
  SELECT count(*) AS aged, (SELECT max(listed_at_epoch_ms) FROM ${readings} WHERE listed_at_epoch_ms <= ${nowSql} + 1000) AS last_listed_at_epoch_ms
  FROM (
    SELECT 1 FROM ${readings} AS reading
    WHERE reading.read_at_epoch_ms BETWEEN (SELECT 0) AND (SELECT ${nowSql} - $1::bigint)
      AND (SELECT fresh.fresh_at_epoch_ms FROM bpmn_platform.fresh_readings AS fresh WHERE fresh.process_instance_id = reading.process_instance_id) < ${nowSql} - $1::bigint AND ${isListed}
    ORDER BY reading.read_at_epoch_ms LIMIT ${most}
  ) AS old
`;

/** Lets the product ask a database that is none, once while the engine's list goes on and once while it stands still, and keeps what it asked. */
export async function formsOf(maxAgeMs: number): Promise<Forms> {
  const asked: PostgresqlQuery[] = [];
  const now = 1_000_000_000_000;
  let lookedAt = now;
  const runtime = {
    query: async (query: PostgresqlQuery) => {
      asked.push(query);
      const state = { now_epoch_ms: now, has_begun: true, looked_at_epoch_ms: lookedAt, unshown_since_epoch_ms: null, silent_since_epoch_ms: null, last_read_at_epoch_ms: now, first_read_at_epoch_ms: 1 };
      const isLacked = query.text.includes("AS lacked") || query.text.includes("AS owed");
      return { rows: isLacked ? [] : [{ ...state, aged: 0, oldest_epoch_ms: null, last_listed_at_epoch_ms: null, open_instances: 1 }], rowCount: 1 };
    },
  } as unknown as Pick<PostgresqlRuntime, "query">;
  for (const at of [now, now - 10 * maxAgeMs]) {
    lookedAt = at;
    const facts = new PostgresqlListFacts({ ...tables, runtime, maxAgeMs, reportFailure: (error) => { throw error; } });
    await facts.read();
    await facts.actedOn();
    await facts.settled();
  }
  const today = (part: string): PostgresqlQuery => {
    const found = asked.find(({ text }) => text.includes(part));
    if (found === undefined) throw new Error(`the list did not ask for ${part}`);
    return found;
  };
  return {
    behind: { today: today("min(reading.behind_since_epoch_ms)"), proposed: { text: behind, values: [maxAgeMs] } },
    "done since": { today: today("AS owed"), proposed: { text: doneSince } },
    ages: { today: today("JOIN bpmn_platform.fresh_readings AS fresh ON"), proposed: { text: ages, values: [maxAgeMs] } },
  };
}

/** Asks each statement once in both forms, in another order each time, so that neither always finds what the other one has just read. */
export async function askForms(runtime: Pick<PostgresqlRuntime, "query">, forms: Forms, round: number, names: readonly StatementName[] = statementNames): Promise<readonly Asked[]> {
  const all: Asked[] = [];
  for (const name of names) {
    for (const form of round % 2 === 0 ? formNames : formNames.toReversed()) {
      const [at, began] = [Date.now(), performance.now()];
      try {
        const { rows } = await runtime.query<PostgresqlRow>(forms[name][form]);
        all.push({ at, name, form, ms: performance.now() - began, found: name === "done since" ? rows.length : Number(rows[0]?.aged) });
      } catch (error: unknown) {
        all.push({ at, name, form, ms: performance.now() - began, found: null, failure: `${String(error)}${error instanceof Error && error.cause !== undefined ? ` (${String(error.cause)})` : ""}`.slice(0, 200) });
      }
    }
  }
  return all;
}

type Node = PlanNode & Readonly<{ "Actual Total Time"?: number; "Shared Hit Blocks"?: number; "Shared Read Blocks"?: number; "Rows Removed by Filter"?: number; "Heap Fetches"?: number; "Subplan Name"?: string; Plans?: readonly Node[] }>;

/** Each step of a plan from the outside to the inside: rows in so many rounds, the time of all rounds with what is inside, and the pages with what is inside. */
export function planText({ Plan, "Planning Time": planned, "Execution Time": ran }: Explained): string {
  const steps: string[] = [];
  const walk = (node: Node, depth: number): void => {
    const loops = node["Actual Loops"];
    const removed = node["Rows Removed by Filter"] ?? 0;
    const fetched = node["Heap Fetches"] ?? 0;
    // What never ran says nothing.
    if (loops === 0) return;
    steps.push(`${">".repeat(depth)}${node["Node Type"]}${node["Index Name"] === undefined ? node["Relation Name"] === undefined ? "" : ` ${node["Relation Name"]}` : ` ${node["Index Name"]}`} ${String(Math.round(node["Actual Rows"] * loops))} rows${loops === 1 ? "" : ` in ${String(loops)} rounds`}${
      removed === 0 ? "" : `, ${String(removed * loops)} left out`}${fetched === 0 ? "" : `, ${String(fetched)} looked up in the table`}, ${((node["Actual Total Time"] ?? 0) * loops).toFixed(1)} ms, ${String((node["Shared Hit Blocks"] ?? 0) + (node["Shared Read Blocks"] ?? 0))} pages, ${String(node["Shared Read Blocks"] ?? 0)} not in memory`);
    for (const inner of node.Plans ?? []) walk(inner, depth + 1);
  };
  walk(Plan, 0);
  // The dearest steps are at the outside, so a plan of very many steps is cut at its end.
  return `planned in ${planned.toFixed(1)} ms, ran ${ran.toFixed(1)} ms: ${steps.slice(0, 40).reduce((all, step) => `${all} | ${step}`, "")}${steps.length > 40 ? ` | and ${String(steps.length - 40)} more steps` : ""}`;
}
