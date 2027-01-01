/**
 * Measures the action history at a length. It belongs to one decision and never to the main branch. Each line of a result begins with READING.
 *
 *   node history-scale.measure.ts <entries> <part>...
 *
 * old     what a look of the version before costs on the same rows; OLD_CHECKOUT names its built checkout
 * pages   each look whose filter has an index, from the disk and from memory
 * known   the same looks while the daily check knows damaged entries
 * bare    the two filters without an index, and what an index for each would cost
 * daily   the daily run as the recovery Worker does it, with looks beside it
 * index   three ways to learn that an index lost an entry
 * writes  what an entry costs to write with the new indexes and without them
 *
 * Bars, set before the first run: each page of `pages` below 200 ms from the disk, the slowest of its turns; the daily run of both histories
 * below 15 minutes; a write at most a tenth slower than without the new indexes.
 *
 * Expected, written before the first run, all guessed: a page 20 to 80 ms from the disk and 5 to 30 ms from memory at every length; a filter
 * without an index at 13 million 5 to 60 s for whoever acts most; the daily run 4 to 8 minutes at 13 million; a write 3 to 8 % slower; each of the
 * two large new indexes of the tasks 1 to 2 GB at 13 million and built in 30 to 60 s.
 *
 * The history is that of tasks with `entries` entries and that of operators with a tenth of them. 2,000 people act, person k about 1 / k as often
 * as the first, so that the first does about 9 of 100. Each instance has two tasks, each claimed and completed, so six entries that lie up to
 * 3,000 numbers apart; 1 task in 500 is given back instead.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { statfsSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

import { ActionHistoryCheck, PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";
import type { HistoryCompleteness, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../postgresql-runtime/test/support/migrated-database.ts";
import { incidentItem, workItem } from "../support/audit-repository-contract.ts";
import { storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
assert.ok(baseUrl !== undefined, "BPMN_TEST_POSTGRES_URL is required");
const parts = new Set(process.argv.slice(3));
const limitMs = Number(process.env.LIMIT_MINUTES ?? 30) * 60_000;
const beganAtMs = performance.now();
const leftMs = () => limitMs - (performance.now() - beganAtMs);
/** What an installation has before this change, and the number of its last migration. */
const schemaBefore = 57;
const portion = 250_000;
const barOfAPageMs = 200;
const barOfTheDailyRunMs = 15 * 60_000;
const barOfAWrite = 1.1;
/** After this the product breaks off a statement. */
const productLimitMs = 5_000;
const { work, incident } = storedStreams;
const newIndexes = {
  workPerson: "bpmn_platform.audit_work_actor_kind_ordinal_idx",
  incidentPerson: "bpmn_platform.audit_incident_actor_kind_ordinal_idx",
  incidentKind: "bpmn_platform.audit_incident_kind_ordinal_idx",
  workInstance: "bpmn_platform.work_audit_outbox_host_ordinal_idx",
  incidentInstance: "bpmn_platform.operate_incident_action_audit_outbox_host_ordinal_idx",
} as const;

let failures = 0;
const read = (line: string) => { console.log(`READING ${line}`); };
const shown = (value: number) => value.toFixed(value < 10 ? 2 : value < 100 ? 1 : 0);
const middle = (values: readonly number[]) => values.toSorted((left, right) => left - right)[Math.floor(values.length / 2)] ?? Number.NaN;
const spread = (values: readonly number[]) => `${shown(middle(values))} (${shown(Math.min(...values))} to ${shown(Math.max(...values))})`;
const megabytes = (bytes: unknown) => `${(Number(bytes) / 1_000_000).toFixed(0)} MB`;
const timed = async <Result>(run: () => Promise<Result>): Promise<readonly [Result, number]> => {
  const began = performance.now();
  const result = await run();
  return [result, performance.now() - began];
};
/** What fails is told, and the rest is measured all the same. */
const guarded = async (what: string, run: () => Promise<void>) => {
  if (leftMs() <= 0) { failures += 1; read(`${what}: NOT MEASURED, the time of the job is over`); return; }
  const began = performance.now();
  try { await run(); } catch (error: unknown) {
    failures += 1;
    read(`${what} FAILED: ${error instanceof Error ? error.stack ?? error.message : String(error)}`);
  }
  read(`${what}: done after ${shown((performance.now() - began) / 1_000)} s, ${shown(leftMs() / 60_000)} minutes left`);
};

const database = migratedDatabase(baseUrl, "history-scale");
/** Waits for the end of what the product would break off. */
const patient = createPostgresqlRuntime({
  connectionString: database.connectionString, applicationName: "history-scale-measurement", maxConnections: 6, connectionTimeoutMs: 5_000, idleTimeoutMs: 600_000,
  queryTimeoutMs: 1_200_000, statementTimeoutMs: 1_200_000, lockTimeoutMs: 60_000, idleInTransactionSessionTimeoutMs: 600_000,
});
const ask = async (text: string, values: readonly unknown[] = []): Promise<readonly PostgresqlRow[]> => (await patient.query({ text, values })).rows;
const one = async (text: string, values: readonly unknown[] = []): Promise<string> => {
  const [row] = await ask(text, values);
  assert.ok(row !== undefined, `no row: ${text}`);
  return String(Object.values(row)[0]);
};
/** Runs `run` in one session with `settings`, which end with it. */
const withSettings = async (settings: readonly string[], run: (session: PostgresqlSession) => Promise<void>) => {
  await patient.withDedicatedSession(async (session) => {
    try {
      for (const setting of settings) await session.query({ text: `SET ${setting}` });
      await run(session);
    } finally { await session.query({ text: "RESET ALL" }); }
  });
};

/** `json` as an expression of SQL in which each `<name>` is the text of the column of that name. */
const joinedSql = (json: string) => json.split(/<(\w+)>/u).map((piece, index) => index % 2 === 0 ? `'${piece.replaceAll("'", "''")}'` : piece).join(" || ");
const uuidSql = (text: string) => `(md5(${text})::uuid)::text`;
const shareSql = (column: string) => `((hashint8extended(${column}, 1) & 1048575)::float8 / 1048576)`;
const recordedSql = `to_char(timestamp '2026-10-01 08:00:00' + ordinal * interval '1 second', 'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"')`;
const bytesSql = (columns: readonly string[]) => columns.map((column) => `convert_to(${column}, 'UTF8') AS ${column}_bytes`).join(", ");
const workPerson = (rank: number) => `person-${String(rank).padStart(4, "0")}@example.org`;
const operator = (rank: number) => `operator-${String(rank).padStart(2, "0")}@example.org`;

/** The entries $1 to $2 of the tasks. Each subquery is computed once for a row, for which the OFFSET is there. */
const workRows = `
  SELECT ordinal, kind, outcome, ${bytesSql(["event", "action", "person", "instance", "element"])}, ${joinedSql(JSON.stringify(workItem(1, {
    eventId: "<event>", actorId: "<person>", recordedAt: "<recorded>", hostingProcessInstanceId: "<instance>",
    taskId: { processInstanceId: "<instance>", elementId: "<element>", activation: 1 },
    action: { kind: "<kind>", actionId: "<action>", outcome: "<outcome>" } as unknown as WorkAuditEvent["action"],
  }).event))} AS json
  FROM (
    SELECT ordinal, ${recordedSql} AS recorded, ${uuidSql("'event' || ordinal")} AS event,
      ${uuidSql("'action' || (task * 3 + CASE WHEN step = 0 OR returned THEN step ELSE 1 END)")} AS action,
      'person-' || lpad(rank::text, 4, '0') || '@example.org' AS person,
      'start:36:' || ${uuidSql("'instance' || (task / 2 - (task % 2) * 500)")} || ':2:17:18:StartEvent_Invoice' AS instance,
      CASE task % 2 WHEN 0 THEN 'Activity_CheckInvoice' ELSE 'Activity_ApproveInvoice' END AS element,
      CASE WHEN step = 0 THEN 'claim' WHEN NOT returned THEN 'completion' WHEN step = 1 THEN 'release' ELSE 'claim' END AS kind,
      CASE WHEN step = 0 THEN 'claimed' WHEN returned THEN CASE step WHEN 1 THEN 'released' ELSE 'claimed' END WHEN step = 1 THEN 'reserved' ELSE 'committed' END AS outcome
    FROM (
      SELECT ordinal, task, step, rank, task % 500 = 499 AND rank > 1 AS returned
      FROM (SELECT ordinal, (ordinal - 1) / 3 AS task, (ordinal - 1) % 3 AS step, floor(power(2000::float8, ${shareSql("(ordinal - 1) / 3")}))::int AS rank
        FROM generate_series($1::bigint, $2::bigint) AS ordinal OFFSET 0) AS numbered OFFSET 0
    ) AS placed OFFSET 0
  ) AS named`;
/** The entries $1 to $2 of the operators: 50 people, five incidents for each instance, two entries for each action. */
const incidentRows = `
  SELECT ordinal, action_number, kind, outcome, activation::bigint AS activation, ${bytesSql(["event", "action", "person", "instance"])}, ${joinedSql(JSON.stringify(incidentItem(1, {
    eventId: "<event>", actorId: "<person>", recordedAt: "<recorded>", hostingProcessInstanceId: "<instance>",
    incidentId: { effectId: { processInstanceId: "<instance>", elementId: "Activity_BookInvoice", activation: "<activation>" as unknown as number }, generation: 1 },
    actionId: "<action>", actionKind: "<kind>" as "retryIncident", outcome: "<outcome>" as "reserved",
  }).event).replace('"<activation>"', "<activation>"))} AS json
  FROM (
    SELECT ordinal, action_number, ${recordedSql} AS recorded, ${uuidSql("'incident event' || ordinal")} AS event, ${uuidSql("'incident action' || action_number")} AS action,
      'operator-' || lpad(rank::text, 2, '0') || '@example.org' AS person,
      'start:36:' || ${uuidSql("'held instance' || (action_number / 5)")} || ':2:17:18:StartEvent_Invoice' AS instance, (action_number % 5 + 1)::text AS activation,
      CASE WHEN action_number % 5000 = 4999 AND rank > 1 THEN 'cancelIncidentProcess' ELSE 'retryIncident' END AS kind,
      CASE ordinal % 2 WHEN 1 THEN 'reserved' ELSE 'committed' END AS outcome
    FROM (SELECT ordinal, (ordinal - 1) / 2 AS action_number, floor(power(50::float8, ${shareSql("(ordinal - 1) / 2")}))::int AS rank
      FROM generate_series($1::bigint, $2::bigint) AS ordinal OFFSET 0) AS numbered OFFSET 0
  ) AS named`;

/** Takes the indexes of a table away but its key, and returns the statements that bring them back. */
async function indexesSetAside(table: string): Promise<readonly string[]> {
  const constraints = await ask("SELECT conname AS name, pg_get_constraintdef(oid) AS definition FROM pg_constraint WHERE conrelid = $1::regclass AND contype = 'u'", [table]);
  const indexes = await ask(`SELECT indexrelid::regclass::text AS name, pg_get_indexdef(indexrelid) AS definition FROM pg_index
    WHERE indrelid = $1::regclass AND NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conindid = indexrelid AND conrelid = indrelid)`, [table]);
  for (const { name } of constraints) await ask(`ALTER TABLE ${table} DROP CONSTRAINT "${String(name)}"`);
  for (const { name } of indexes) await ask(`DROP INDEX ${String(name)}`);
  return [...constraints.map(({ name, definition }) => `ALTER TABLE ${table} ADD CONSTRAINT "${String(name)}" ${String(definition)}`), ...indexes.map(({ definition }) => String(definition))];
}

async function inPortions(last: number, store: (first: number, last: number) => Promise<void>): Promise<void> {
  for (let first = 1; first <= last; first += portion) await store(first, Math.min(last, first + portion - 1));
}

/** Stores both histories as their producers and the recovery Worker do, all delivered. */
async function load(entries: number, ofOperators: number): Promise<void> {
  const tables = [work.source, work.sink, incident.source, incident.sink];
  // Nothing of PostgreSQL's own cleaning falls into a measurement.
  for (const table of tables) await ask(`ALTER TABLE ${table} SET (autovacuum_enabled = false)`);
  const rebuild = { source: await indexesSetAside(work.source), sink: await indexesSetAside(work.sink) };
  const [, storedMs] = await timed(async () => {
    const results = await Promise.allSettled([
      inPortions(entries, async (first, last) => { await ask(`INSERT INTO ${work.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
        SELECT ordinal, event_bytes, action_bytes, outcome, json, true, instance_bytes, false FROM (${workRows}) AS stored`, [first, last]); }),
      inPortions(entries, async (first, last) => { await ask(`INSERT INTO ${work.sink} (
          ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json)
        SELECT ordinal, event_bytes, person_bytes, instance_bytes, instance_bytes, element_bytes, 1, kind, action_bytes, outcome, json FROM (${workRows}) AS stored`, [first, last]); }),
      (async () => {
        await ask(`INSERT INTO bpmn_platform.operate_process_instances (
            process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal)
          SELECT convert_to('start:36:' || ${uuidSql("'held instance' || number")} || ':2:17:18:StartEvent_Invoice', 'UTF8'), 'process'::bytea, 1, repeat('0', 64), '{}', 'locator'::bytea, 'closed', number + 1
          FROM generate_series(0::bigint, $1::bigint) AS number`, [Math.floor(ofOperators / 10)]);
        await inPortions(ofOperators, async (first, last) => {
          await ask(`INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
              incident_activation, incident_generation, action_kind, binding_json, state, result_json)
            SELECT action_bytes, person_bytes, instance_bytes, instance_bytes, 'Activity_BookInvoice'::bytea, activation, 1, kind, '{}', 'committed', '{}'
            FROM (${incidentRows}) AS stored WHERE outcome = 'reserved'`, [first, last]);
          await ask(`INSERT INTO ${incident.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
            SELECT ordinal, event_bytes, action_bytes, outcome, json, true, instance_bytes, false FROM (${incidentRows}) AS stored`, [first, last]);
          await ask(`INSERT INTO ${incident.sink} (ordinal, event_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
              incident_activation, incident_generation, action_kind, action_id, outcome, event_json)
            SELECT ordinal, event_bytes, person_bytes, instance_bytes, instance_bytes, 'Activity_BookInvoice'::bytea, activation, 1, kind, action_bytes, outcome, json
            FROM (${incidentRows}) AS stored`, [first, last]);
        });
      })(),
    ]);
    for (const result of results) if (result.status === "rejected") throw result.reason;
  });
  for (const [stream, head] of [[work, entries], [incident, ofOperators]] as const) {
    for (const table of [stream.sourceHead, stream.sinkHead]) await ask(`UPDATE ${table} SET head = $1`, [head]);
  }
  const [, rebuiltMs] = await timed(async () => {
    const results = await Promise.allSettled([rebuild.source, rebuild.sink].map(async (statements) => {
      await withSettings(["maintenance_work_mem = '1500MB'"], async (session) => { for (const text of statements) await session.query({ text }); });
    }));
    for (const result of results) if (result.status === "rejected") throw result.reason;
  });
  const [, cleanedMs] = await timed(async () => { for (const table of tables) await ask(`VACUUM (ANALYZE) ${table}`); });
  read(`stored ${String(entries)} entries of tasks and ${String(ofOperators)} of operators in ${shown(storedMs / 1_000)} s, their indexes built in ${shown(rebuiltMs / 1_000)} s, cleaned in ${shown(cleanedMs / 1_000)} s`);
}

/** Empties PostgreSQL's cache of the history and the operating system's of all files. */
async function evict(): Promise<void> {
  await ask("CHECKPOINT");
  await ask(`SELECT pg_buffercache_evict_relation(relation) FROM (
    SELECT stored::regclass AS relation FROM unnest($1::text[]) AS stored
    UNION ALL SELECT indexrelid::regclass FROM pg_index JOIN unnest($1::text[]) AS stored ON indrelid = stored::regclass) AS relations`, [[work.source, work.sink, incident.source, incident.sink]]);
  execFileSync("sudo", ["-n", "sh", "-c", "sync; echo 3 > /proc/sys/vm/drop_caches"]);
}

type Repositories = Readonly<{ work: PostgresqlAuditRepository; incident: PostgresqlIncidentAuditRepository }>;
type Answer = Readonly<{ shown: readonly string[]; completeness: HistoryCompleteness }>;
type Look = Readonly<{ name: string; read: (repositories: Repositories) => Promise<Answer> }>;
type Module = Readonly<{ PostgresqlAuditRepository: typeof PostgresqlAuditRepository; PostgresqlIncidentAuditRepository: typeof PostgresqlIncidentAuditRepository }>;

const repositoriesOf = (runtime: PostgresqlRuntime, from: Module = { PostgresqlAuditRepository, PostgresqlIncidentAuditRepository }): Repositories =>
  ({ work: new from.PostgresqlAuditRepository(runtime), incident: new from.PostgresqlIncidentAuditRepository(runtime) });
const pageOf = async <Event>(reading: Promise<HistoryReading<Event>>): Promise<Answer> => {
  const { entries, completeness } = await reading;
  return { shown: entries.map(({ kind, ordinal }) => `${kind === "whole" ? "" : `${kind} `}${String(ordinal)}`), completeness };
};
const snapshotOf = async <Event extends Readonly<{ eventId: string }>>(reading: Promise<Readonly<{ events: readonly Event[]; completeness: HistoryCompleteness }>>): Promise<Answer> => {
  const { events, completeness } = await reading;
  return { shown: events.map(({ eventId }) => eventId), completeness };
};
const page = { order: "newestFirst", limit: 51 } as const;
const limits = { maxEvents: 1_000, maxStoredBytes: 10_000_000 };

async function looksAt(entries: number, ofOperators: number): Promise<Readonly<{ indexed: readonly Look[]; bare: readonly Look[] }>> {
  const text = async (column: string, table: string, where: string, values: readonly unknown[]) =>
    await one(`SELECT convert_from(${column}, 'UTF8') FROM ${table} WHERE ${where} ORDER BY ordinal LIMIT 1`, values);
  const half = Math.floor(entries / 2);
  const [instance, whoOfInstance] = [await text("hosting_process_instance_id", work.sink, "ordinal = $1", [half]), await text("actor_id", work.sink, "ordinal = $1", [half])];
  const held = await text("hosting_process_instance_id", incident.sink, "ordinal = $1", [Math.floor(ofOperators / 2)]);
  const [busy, quiet, busyOperator] = [workPerson(1), workPerson(1_900), operator(1)];
  const oldest = await text("task_process_instance_id", work.sink, "actor_id = convert_to($1, 'UTF8')", [busy]);
  const oldestHeld = await text("incident_process_instance_id", incident.sink, "actor_id = convert_to($1, 'UTF8') AND incident_activation = 1", [busyOperator]);
  const oldestIncident = { effectId: { processInstanceId: oldestHeld, elementId: "Activity_BookInvoice", activation: 1 }, generation: 1 };
  read(`the busiest person has ${await one(`SELECT count(*) FROM ${work.sink} WHERE actor_id = convert_to($1, 'UTF8')`, [busy])} entries, the quiet one ${await one(`SELECT count(*) FROM ${work.sink} WHERE actor_id = convert_to($1, 'UTF8')`, [quiet])}, the busiest operator ${await one(`SELECT count(*) FROM ${incident.sink} WHERE actor_id = convert_to($1, 'UTF8')`, [busyOperator])}`);
  const ofWork = (query: Partial<Parameters<PostgresqlAuditRepository["search"]>[0]>): Look["read"] => async (from) => await pageOf(from.work.search({ actorId: busy, ...page, ...query }));
  const ofOperator = (query: Partial<Parameters<PostgresqlIncidentAuditRepository["search"]>[0]>): Look["read"] => async (from) => await pageOf(from.incident.search({ ...page, ...query }));
  return {
    indexed: [
      { name: "tasks, busiest person, newest", read: ofWork({}) },
      { name: "tasks, busiest person, from the middle", read: ofWork({ afterOrdinal: half }) },
      { name: "tasks, busiest person, oldest first", read: async (from) => await pageOf(from.work.search({ actorId: busy, limit: 51 })) },
      { name: "tasks, busiest person, a kind that the person never did", read: ofWork({ actionKind: "release" }) },
      { name: "tasks, busiest person, completions", read: ofWork({ actionKind: "completion" }) },
      { name: "tasks, quiet person, newest", read: ofWork({ actorId: quiet }) },
      { name: "tasks, quiet person, releases", read: ofWork({ actorId: quiet, actionKind: "release" }) },
      { name: "tasks, one instance", read: async (from) => await snapshotOf(from.work.snapshotHostingProcessInstance(instance, limits)) },
      { name: "tasks, a person in one instance", read: ofWork({ actorId: whoOfInstance, hostingProcessInstanceId: instance }) },
      { name: "tasks, busiest person in an instance of others, one kind", read: ofWork({ hostingProcessInstanceId: instance, actionKind: "release" }) },
      { name: "operators, all, newest", read: ofOperator({}) },
      { name: "operators, all, from the middle", read: ofOperator({ afterOrdinal: Math.floor(ofOperators / 2) }) },
      { name: "operators, a kind that nobody did", read: ofOperator({ actionKind: "cancelInstance" }) },
      { name: "operators, a rare kind", read: ofOperator({ actionKind: "cancelIncidentProcess" }) },
      { name: "operators, busiest operator, newest", read: ofOperator({ actorId: busyOperator }) },
      { name: "operators, busiest operator, a kind never done", read: ofOperator({ actorId: busyOperator, actionKind: "cancelIncidentProcess" }) },
      { name: "operators, one instance", read: async (from) => await snapshotOf(from.incident.snapshotHostingProcessInstance(held, limits)) },
      { name: "operators, one instance, one kind", read: ofOperator({ hostingProcessInstanceId: held, actionKind: "retryIncident" }) },
      { name: "operators, one incident of a named instance", read: ofOperator({ hostingProcessInstanceId: oldestHeld, incidentId: oldestIncident }) },
    ],
    bare: [
      { name: "tasks, busiest person, process of the task, the person's oldest", read: ofWork({ taskProcessInstanceId: oldest }) },
      { name: "tasks, busiest person, process of the task, where the person did nothing", read: ofWork({ taskProcessInstanceId: "start:36:no-such-instance" }) },
      { name: "tasks, quiet person, process of the task, where the person did nothing", read: ofWork({ actorId: quiet, taskProcessInstanceId: "start:36:no-such-instance" }) },
      { name: "operators, one old incident without its instance", read: ofOperator({ incidentId: oldestIncident }) },
      { name: "operators, busiest operator, one old incident without its instance", read: ofOperator({ actorId: busyOperator, incidentId: oldestIncident }) },
    ],
  };
}

const requireWhole = ({ completeness }: Answer, name: string) => {
  assert.deepEqual([completeness.comparison, completeness.damaged, completeness.missing, completeness.notCopied], ["compared", 0, 0, 0], name);
};
/** The times of a look from the disk and from memory, and what it showed. One that takes more than ten seconds has one turn of each. */
async function timesOf(look: Look, from: Repositories, diskTurns: number, memoryTurns: number) {
  const [disk, memory]: [number[], number[]] = [[], []];
  let answer: Answer | null = null;
  for (let turn = 0; turn < diskTurns && !disk.some((ms) => ms > 10_000); turn += 1) {
    await evict();
    const [found, ms] = await timed(async () => await look.read(from));
    requireWhole(found, look.name);
    assert.ok(answer === null || JSON.stringify(answer.shown) === JSON.stringify(found.shown), "another answer than before");
    answer = found;
    disk.push(ms);
  }
  for (let turn = 0; turn < memoryTurns && !memory.some((ms) => ms > 10_000); turn += 1) memory.push((await timed(async () => await look.read(from)))[1]);
  assert.ok(answer !== null);
  return { disk, memory, answer };
}

/** A runtime that keeps what is sent through it. */
function watched(runtime: PostgresqlRuntime): Readonly<{ runtime: PostgresqlRuntime; sent: PostgresqlQuery[] }> {
  const sent: PostgresqlQuery[] = [];
  return { sent, runtime: { ...runtime, query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as PostgresqlRuntime };
}

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Shared Read Blocks"?: number;
  "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number; "Rows Removed by Index Recheck"?: number; Plans?: readonly PlanNode[];
}>;
async function planOf({ text, values = [] }: PostgresqlQuery): Promise<string> {
  const [row] = await ask(`EXPLAIN (ANALYZE, BUFFERS, TIMING OFF, FORMAT JSON) ${text}`, values);
  const nodes: string[] = [];
  const visit = (node: PlanNode): void => {
    const rows = (node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0) + (node["Rows Removed by Index Recheck"] ?? 0)) * node["Actual Loops"];
    if (/Scan/u.test(node["Node Type"])) nodes.push(`${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""} ${String(Math.round(rows))} rows`);
    for (const child of node.Plans ?? []) visit(child);
  };
  visit((row as unknown as { "QUERY PLAN": [{ Plan: PlanNode }] })["QUERY PLAN"][0].Plan);
  return nodes.join(", ");
}

const sizeOf = async (name: string) => megabytes(await one("SELECT pg_relation_size($1::regclass)", [name]));

async function measurePages(name: string, looks: readonly Look[], expected: ReadonlyMap<string, string>, diskTurns: number): Promise<void> {
  const missed: string[] = [];
  for (const look of looks) {
    if (leftMs() < 0) { failures += 1; read(`${name}: ${look.name}: NOT MEASURED, the time of the job is over`); continue; }
    const from = watched(database.runtime);
    const repositories = repositoriesOf(from.runtime);
    const { disk, memory, answer } = await timesOf(look, repositories, diskTurns, 11);
    const before = expected.get(look.name);
    if (before !== undefined) assert.equal(JSON.stringify(answer.shown), before, `${look.name}: another answer than the version before`);
    const isKept = Math.max(...disk) < barOfAPageMs;
    if (!isKept) missed.push(look.name);
    read(`${name}: ${look.name}: disk ${spread(disk)} ms, memory ${spread(memory)} ms, ${String(answer.shown.length)} entries shown, ${String(from.sent.length / (disk.length + memory.length))} statements${before === undefined ? "" : ", the same answer as before"}; bar ${String(barOfAPageMs)} ms from the disk: ${isKept ? "KEPT" : "MISSED"}`);
    if (!isKept) for (const query of from.sent.slice(0, from.sent.length / (disk.length + memory.length))) read(`${name}: ${look.name}: plan ${await planOf(query)}`);
  }
  read(`BAR ${name}: ${missed.length === 0 ? "KEPT by every look" : `MISSED by ${missed.join("; ")}`}`);
}

async function measureKnown(entries: number, looks: readonly Look[]): Promise<void> {
  for (const known of [100, 1_000]) {
    await ask("DELETE FROM bpmn_platform.action_history_damage");
    await ask(`INSERT INTO bpmn_platform.action_history_damage (history, ordinal)
      SELECT 'work', number * $1::bigint FROM generate_series(1, $2::bigint) AS number`, [Math.max(1, Math.floor((entries - 10_000) / known)), Math.min(known, entries - 10_000)]);
    // These entries are whole. A look reads each of them again from both records all the same, which is what costs.
    await measurePages(`while ${String(known)} entries are known to be damaged`, looks.slice(0, 1), new Map(), 5);
  }
  await ask("DELETE FROM bpmn_platform.action_history_damage");
}

async function measureBare(looks: readonly Look[]): Promise<void> {
  const from = watched(patient);
  const repositories = repositoriesOf(from.runtime);
  const all = async (name: string, diskTurns: number) => {
    for (const look of looks) {
      if (leftMs() < 0) { failures += 1; read(`${name}: ${look.name}: NOT MEASURED, the time of the job is over`); continue; }
      from.sent.length = 0;
      const { disk, memory, answer } = await timesOf(look, repositories, diskTurns, 3);
      const pages = from.sent.slice(0, from.sent.length / (disk.length + memory.length)).filter(({ text }) => /ORDER BY page\.ordinal/u.test(text));
      read(`${name}: ${look.name}: disk ${spread(disk)} ms, memory ${spread(memory)} ms, ${String(answer.shown.length)} entries shown; ${Math.max(...disk) > productLimitMs ? "the product breaks it off after 5 s, so nobody gets an answer" : "the product answers"}`);
      for (const query of pages) read(`${name}: ${look.name}: ${await planOf(query)}`);
    }
  };
  await all("without an index", 2);
  const trials = [
    ["trial_task_process_idx", `${work.sink} (task_process_instance_id, ordinal)`],
    ["trial_incident_idx", `${incident.sink} (incident_process_instance_id, incident_element_id, incident_activation, incident_generation, ordinal)`],
  ] as const;
  for (const [name, on] of trials) {
    const [, ms] = await timed(async () => await ask(`CREATE INDEX ${name} ON ${on}`));
    read(`an index for it, ${on}: built in ${shown(ms / 1_000)} s, ${await sizeOf(`bpmn_platform.${name}`)}`);
  }
  await all("with an index for it", 3);
  for (const [name] of trials) await ask(`DROP INDEX bpmn_platform.${name}`);
}

/** The daily run as the recovery Worker does it: ten seconds for an attempt, of which the check takes half, then a pause of 250 ms. */
async function measureDaily(heads: Readonly<Record<"work" | "incident", number>>, looks: readonly Look[]): Promise<void> {
  const check = new ActionHistoryCheck(database.runtime);
  await evict();
  const beside: number[] = [];
  let isOver = false;
  const looking = (async () => {
    const repositories = repositoriesOf(database.runtime);
    for (let turn = 0; !isOver; turn += 1) {
      beside.push((await timed(async () => await looks[turn % looks.length]!.read(repositories)))[1]);
      await new Promise((resolve) => { setTimeout(resolve, 1_000); });
    }
  })().then(() => null, (error: unknown) => error);
  let together = 0;
  try {
    for (const history of ["work", "incident"] as const) {
      const [cpuBefore, began] = [process.cpuUsage(), performance.now()];
      for (let attempts = 1; ; attempts += 1) {
        const { apply } = await check.step(Buffer.from(history), { deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal });
        await database.runtime.transaction(async (session) => { await apply(session); });
        const [row] = await ask("SELECT through_ordinal, checked_ordinal, result_entries, result_damaged, result_missing, result_compared FROM bpmn_platform.action_history_checks WHERE history = $1", [history]);
        const tookMs = performance.now() - began;
        if (row!.through_ordinal !== null && leftMs() > 0) { await new Promise((resolve) => { setTimeout(resolve, 250); }); continue; }
        if (row!.through_ordinal !== null) {
          failures += 1;
          read(`daily run of ${history}: NOT ENDED, ${String(row!.checked_ordinal)} of ${String(heads[history])} entries in ${shown(tookMs / 1_000)} s`);
          return;
        }
        assert.deepEqual([Number(row!.result_entries), Number(row!.result_damaged), Number(row!.result_missing), row!.result_compared], [heads[history], 0, 0, true]);
        together += tookMs;
        const cpu = process.cpuUsage(cpuBefore);
        read(`daily run of ${history}: ${String(heads[history])} entries in ${shown(tookMs / 1_000)} s and ${String(attempts)} attempts, ${shown(tookMs / heads[history] * 1_000)} s for a million; this process computed ${shown((cpu.user + cpu.system) / 1_000_000)} s`);
        break;
      }
    }
  } finally {
    isOver = true;
    const failure = await looking;
    if (failure !== null) { failures += 1; read(`a look beside the daily run FAILED: ${String(failure)}`); }
    if (beside.length > 0) read(`${String(beside.length)} looks beside the daily run, each from what the cache holds: ${spread(beside)} ms`);
  }
  read(`BAR daily run: ${shown(together / 60_000)} minutes for both histories, bar 15: ${together < barOfTheDailyRunMs ? "KEPT" : "MISSED"}`);
}

type Walked = Readonly<{ name: string; table: string; columns: readonly string[]; begins: string }>;
const walkedIndexes: readonly Walked[] = [
  { name: "audit_work_actor_kind_ordinal_idx", table: work.sink, columns: ["actor_id", "action_kind", "ordinal"], begins: "'\\x'::bytea, ''::text, 0::bigint" },
  { name: "audit_work_actor_ordinal_idx", table: work.sink, columns: ["actor_id", "ordinal"], begins: "'\\x'::bytea, 0::bigint" },
  { name: "audit_work_host_ordinal_idx", table: work.sink, columns: ["hosting_process_instance_id", "ordinal"], begins: "'\\x'::bytea, 0::bigint" },
  { name: "work_audit_outbox_host_ordinal_idx", table: work.source, columns: ["hosting_process_instance_id", "ordinal"], begins: "'\\x'::bytea, 0::bigint" },
];

/** Counts the entries up to `through` in the order of one index, 100,000 at a time, each part behind the last key of the one before. */
async function walked({ table, columns, begins }: Walked, through: number): Promise<Readonly<{ counted: number; slowestMs: number; plan: string }>> {
  const list = columns.join(", ");
  const statement = (from: string) => `WITH part AS MATERIALIZED (SELECT ${list} FROM ${table} WHERE (${list}) > (${from}) ORDER BY ${list} LIMIT 100000)
    SELECT (SELECT count(*) FROM part)::int AS length, (SELECT count(*) FROM part WHERE ordinal <= $1::bigint)::int AS counted, last.*
    FROM (SELECT ${list} FROM part OFFSET (SELECT greatest(count(*) - 1, 0) FROM part)) AS last`;
  const next = columns.map((column, index) => `$${String(index + 2)}::${column === "ordinal" ? "bigint" : column === "action_kind" ? "text" : "bytea"}`).join(", ");
  const plan = await planOf({ text: statement(begins), values: [through] });
  let [counted, slowestMs] = [0, 0];
  for (let key: readonly unknown[] | null = []; key !== null;) {
    const [rows, ms]: readonly [readonly PostgresqlRow[], number] = await timed(async () => await ask(statement(key!.length === 0 ? begins : next), [through, ...key!]));
    slowestMs = Math.max(slowestMs, ms);
    const row = rows[0];
    counted += row === undefined ? 0 : Number(row.counted);
    key = row === undefined || Number(row.length) < 100_000 ? null : columns.map((column) => row[column]);
  }
  return { counted, slowestMs, plan };
}

async function measureIndexComparison(entries: number): Promise<void> {
  for (const index of walkedIndexes) {
    await evict();
    const [{ counted, slowestMs, plan }, ms] = await timed(async () => await walked(index, entries));
    read(`counting by ${index.name}: ${String(counted)} of ${String(entries)} entries in ${shown(ms / 1_000)} s from the disk, the slowest part ${shown(slowestMs)} ms; ${plan}`);
  }
  const portions = Math.ceil(entries / 1_000);
  for (const { name, table, columns } of walkedIndexes) {
    const of = (row: string) => columns.map((column) => `${row}.${column}`).join(", ");
    const text = `SELECT count(*)::int AS found FROM (SELECT ${columns.join(", ")} FROM ${table} WHERE ordinal BETWEEN $1::bigint AND $2::bigint OFFSET 0) AS entry
      CROSS JOIN LATERAL (SELECT indexed.ordinal FROM ${table} AS indexed WHERE (${of("indexed")}) >= (${of("entry")}) ORDER BY ${of("indexed")} LIMIT 1) AS found
      WHERE found.ordinal = entry.ordinal`;
    await evict();
    const taken: number[] = [];
    for (let turn = 0; turn < 60; turn += 1) {
      const first = Math.floor(turn * portions / 60) * 1_000 + 1;
      const [[row], ms] = await timed(async () => await ask(text, [first, first + 999]));
      assert.equal(row!.found, Math.min(1_000, entries - first + 1));
      taken.push(ms);
    }
    const mean = taken.reduce((sum, ms) => sum + ms, 0) / taken.length;
    read(`looking up each entry of a portion in ${name}: ${spread(taken)} ms for 1,000 entries, the first from the disk, so about ${shown(mean * portions / 1_000)} s for all; ${await planOf({ text, values: [1, 1_000] })}`);
  }
  await ask("CREATE EXTENSION IF NOT EXISTS amcheck");
  for (const { name } of walkedIndexes) {
    await evict();
    const [, ms] = await timed(async () => await ask("SELECT bt_index_check($1::regclass, true)", [`bpmn_platform.${name}`]));
    read(`PostgreSQL's own check of ${name} against its table (amcheck): ${shown(ms / 1_000)} s from the disk`);
  }
}

/** The entries behind `head` one after the other, three for each task. */
function* laterEntries(head: number): Generator<Readonly<{ ordinal: number; event: WorkAuditEvent }>, never> {
  for (let ordinal = head + 1; ;) {
    const instance = `start:36:${randomUUID()}:2:17:18:StartEvent_Invoice`;
    for (const elementId of ["Activity_CheckInvoice", "Activity_ApproveInvoice"]) {
      const [actorId, claim, completion] = [workPerson(Math.floor(2_000 ** Math.random())), randomUUID(), randomUUID()];
      for (const action of [{ kind: "claim", actionId: claim, outcome: "claimed" }, { kind: "completion", actionId: completion, outcome: "reserved" }, { kind: "completion", actionId: completion, outcome: "committed" }] as const) {
        yield workItem(ordinal, {
          eventId: randomUUID(), actorId, recordedAt: new Date().toISOString(), hostingProcessInstanceId: instance,
          taskId: { processInstanceId: instance, elementId, activation: 1 }, action: action as WorkAuditEvent["action"],
        });
        ordinal += 1;
      }
    }
  }
}

/**
 * An entry is written in two transactions: the producer stores it, and the recovery Worker copies it and marks it as delivered. The action that it
 * belongs to writes more than that, so the share of an action is smaller than what is told here. An index that is not ready is not written to, so
 * the same table takes turns with and without the new ones.
 */
async function measureWrites(entries: number): Promise<void> {
  const repository = new PostgresqlAuditRepository(database.runtime);
  const later = laterEntries(entries);
  const write = async () => {
    const item = later.next().value;
    const bytes = (value: string) => Buffer.from(value);
    await database.runtime.transaction(async (session) => {
      await session.query({ text: `UPDATE ${work.sourceHead} SET head = head + 1 WHERE singleton = true RETURNING head AS ordinal` });
      await session.query({
        text: `INSERT INTO ${work.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id) VALUES ($1, $2, $3, $4, $5, false, $6)`,
        values: [item.ordinal, bytes(item.event.eventId), bytes(item.event.action.actionId), item.event.action.outcome, JSON.stringify(item.event), bytes(item.event.hostingProcessInstanceId)],
      });
    });
    await database.runtime.transaction(async (session) => {
      await repository.applyAuditRecord(session, item);
      await session.query({ text: `UPDATE ${work.source} SET delivered = true WHERE ordinal = $1 AND event_id = $2`, values: [item.ordinal, bytes(item.event.eventId)] });
    });
  };
  const partial = "bpmn_platform.work_audit_outbox_instance_idx";
  const states = {
    "without the new indexes": { [newIndexes.workPerson]: false, [newIndexes.workInstance]: false, [partial]: true },
    "with them": { [newIndexes.workPerson]: true, [newIndexes.workInstance]: true, [partial]: true },
    "with them, without the smaller one by instance that they make unnecessary": { [newIndexes.workPerson]: true, [newIndexes.workInstance]: true, [partial]: false },
  } as const;
  type State = keyof typeof states;
  const names = Object.keys(states) as State[];
  const setReady = async (ready: Readonly<Record<string, boolean>>) => {
    for (const [name, isReady] of Object.entries(ready)) await ask("UPDATE pg_index SET indisready = $1 WHERE indexrelid = $2::regclass", [isReady, name]);
  };
  const [rounds, length] = [16, 150] as const;
  let unindexed = 0;
  let written = 0;
  for (const commit of ["on", "off"] as const) {
    await ask(`ALTER SYSTEM SET synchronous_commit = ${commit}`);
    await ask("SELECT pg_reload_conf()");
    await new Promise((resolve) => { setTimeout(resolve, 1_000); });
    for (let count = 0; count < 300; count += 1) await write();
    written += 300;
    const taken = new Map<State, number[]>(names.map((name) => [name, []]));
    const logged = new Map<State, number[]>(names.map((name) => [name, []]));
    for (let round = 0; round < rounds; round += 1) for (let place = 0; place < names.length; place += 1) {
      const name = names[(round + place) % names.length]!;
      await setReady(states[name]);
      // The first ones read the changed catalog.
      for (let count = 0; count < 5; count += 1) await write();
      const before = await one("SELECT pg_current_wal_insert_lsn()");
      const [, ms] = await timed(async () => { for (let count = 0; count < length; count += 1) await write(); });
      taken.get(name)!.push(ms / length);
      logged.get(name)!.push(Number(await one("SELECT pg_wal_lsn_diff(pg_current_wal_insert_lsn(), $1::pg_lsn)", [before])) / length);
      written += length + 5;
      if (name === names[0]) unindexed += length + 5;
    }
    const without = taken.get(names[0]!)!;
    const what = commit === "on" ? "as an installation commits" : "without waiting for the disk";
    for (const name of names) read(`a write, ${what}, ${name}: ${spread(taken.get(name)!)} ms, ${shown(middle(logged.get(name)!))} bytes of write-ahead log`);
    for (const name of names.slice(1)) {
      const ratio = middle(taken.get(name)!.map((ms, round) => ms / without[round]!));
      read(`BAR a write, ${what}, ${name}: ${ratio.toFixed(3)} times, bar ${String(barOfAWrite)}: ${ratio <= barOfAWrite ? "KEPT" : "MISSED"}`);
    }
  }
  await setReady(states["with them"]);
  await ask("ALTER SYSTEM RESET synchronous_commit");
  await ask("SELECT pg_reload_conf()");
  const { counted } = await walked(walkedIndexes[0]!, entries + written);
  read(`the index by person and kind lacks the ${String(unindexed)} entries that were written while it was not ready: counting by it finds ${String(entries + written - counted)} missing (${entries + written - counted === unindexed ? "RIGHT" : "WRONG"})`);
}

async function main(): Promise<void> {
  const asked = Number(process.argv[2]);
  assert.ok(Number.isSafeInteger(asked) && asked >= 15_000 && parts.size > 0, "usage: history-scale.measure.ts <entries> <part>...");
  const freeBytes = statfsSync("/").bavail * statfsSync("/").bsize;
  // 2.2 KB for an entry in both records with their indexes, a little for the new ones, and 12 GB for the log and for building.
  const fits = Math.floor((freeBytes - 12e9) / 2_600);
  const entries = asked <= fits ? asked : Math.floor(fits / 100_000) * 100_000;
  const ofOperators = Math.floor(entries / 20) * 2;
  read(`${String(asked)} entries asked for, ${String(entries)} stored${entries < asked ? ": THE DISK HOLDS NO MORE" : ""}; ${megabytes(freeBytes)} free, ${String(availableParallelism())} processors, parts ${[...parts].join(", ")}`);
  await database.create();
  await database.migrate(schemaBefore);
  await ask("CREATE EXTENSION IF NOT EXISTS pg_buffercache");
  await ask("ALTER SYSTEM SET max_wal_size = '6GB'");
  await ask("SELECT pg_reload_conf()");
  read(`PostgreSQL ${await one("SHOW server_version")}, shared_buffers ${await one("SHOW shared_buffers")}, maintenance_work_mem ${await one("SHOW maintenance_work_mem")}`);
  await load(entries, ofOperators);
  for (const { source, sink } of [work, incident]) {
    for (const table of [source, sink]) read(`${table}: ${megabytes(await one("SELECT pg_table_size($1::regclass)", [table]))}, its indexes ${megabytes(await one("SELECT pg_indexes_size($1::regclass)", [table]))}`);
  }
  const { indexed, bare } = await looksAt(entries, ofOperators);
  const before = new Map<string, string>();
  if (parts.has("old")) await guarded("the version before", async () => {
    const old = await import(pathToFileURL(join(String(process.env.OLD_CHECKOUT), "platform/foundation/audit/dist/index.js")).href) as Module;
    const repositories = repositoriesOf(patient, old);
    // At great length one look of each history tells enough.
    const isLong = entries > 2_000_000;
    for (const look of isLong ? [indexed[0]!, indexed[10]!] : indexed) {
      const { disk, memory, answer } = await timesOf(look, repositories, isLong ? 1 : 3, isLong ? 1 : 5);
      before.set(look.name, JSON.stringify(answer.shown));
      read(`the version before: ${look.name}: disk ${spread(disk)} ms, memory ${spread(memory)} ms${Math.max(...disk) > productLimitMs ? "; the product breaks it off after 5 s" : ""}`);
    }
  });
  await guarded("the migration", async () => {
    const [, ms] = await timed(async () => { await database.migrate(); });
    read(`the migration took ${shown(ms / 1_000)} s; the limit for one statement is 300 s`);
    for (const name of Object.values(newIndexes)) {
      const entriesOfIt = name.includes("incident") ? ofOperators : entries;
      read(`${name}: ${await sizeOf(name)}, ${shown(Number(await one("SELECT pg_relation_size($1::regclass)", [name])) / entriesOfIt)} bytes an entry`);
    }
  });
  if (parts.has("pages")) await guarded("pages", async () => { await measurePages("pages", indexed, before, 5); });
  if (parts.has("known")) await guarded("known damage", async () => { await measureKnown(entries, indexed); });
  if (parts.has("daily")) await guarded("daily run", async () => { await measureDaily({ work: entries, incident: ofOperators }, [indexed[0]!, indexed[7]!, indexed[10]!]); });
  if (parts.has("bare")) await guarded("filters without an index", async () => { await measureBare(bare); });
  if (parts.has("index")) await guarded("comparing by the index", async () => { await measureIndexComparison(entries); });
  if (parts.has("writes")) await guarded("writes", async () => { await measureWrites(entries); });
}

try {
  await main();
} finally {
  await patient.close();
  await database.drop();
}
read(`${String(failures)} parts failed or were not measured (0 is wanted)`);
process.exitCode = failures === 0 ? 0 : 1;
