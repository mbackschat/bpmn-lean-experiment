/**
 * Measures the action history at a length. It belongs to one decision and never to the main branch. Each line of a result begins with READING.
 *
 *   node history-scale.measure.ts <entries> <part>...
 *
 * pages   each look, also by the process of a task or an incident and in an instance with 150,000 entries, from the disk and from memory
 * known   looks while the daily check knows damaged entries
 * person  the looks of a person without the smaller index by person, as the larger one may make it unnecessary
 * daily   the daily run as the recovery Worker does it, with the counting through each index at its end and with looks beside it
 * counting the counting through each index by itself, from the disk and with nothing cleaned after the storing, as in a database that was just put
 *         back: PostgreSQL then has to look up every entry in its table. Not with other parts, since these are measured after a cleaning
 * writes  what an entry of either history costs to write with the new indexes and without them
 *
 * Bars, set before the first run: each page of `pages` below 200 ms from the disk, the slowest of its turns; the daily run of both histories
 * below 15 minutes; a write at most a tenth slower than without the new indexes.
 *
 * Expected, written before the first run, all guessed: a page 35 to 60 ms from the disk, also by the process of a task or an incident; a person
 * with few entries in an instance with 150,000 takes 0.5 to 3 s, which MISSES the bar, since the outbox knows no person and each text of the
 * instance is read; with 1,000 damaged entries a page that is filled takes 60 to 150 ms, and the page of one instance, which reads to the end of
 * the history, still about 0.9 s and MISSES; without the smaller index by person the busiest one waits 2 to 20 s as the product asks, and below
 * 200 ms with each kind asked for by itself; the daily run 5 to 6 minutes, of which the counting 0.7 to 1.5; a write of a task entry 3 to 8 %
 * slower and one of an operator 5 to 15 %, as four of its nine indexes are new; the migration 1.5 to 2.5 minutes.
 * The counting alone, not cleaned: bar 10 minutes for both histories, with which a whole daily run stays below 15. Expected, guessed: 6 to 30
 * minutes, with parts halved one to four times by the indexes of instances, which lead to the table in no order, and no attempt that fails.
 *
 * The history is that of tasks with `entries` entries and that of operators with a tenth of them. 2,000 people act, person k about 1 / k as often
 * as the first, so that the first does about 9 of 100. Each instance has two tasks, each claimed and completed, so six entries that lie up to
 * 3,000 numbers apart; 1 task in 500 is given back instead. One instance has 150,000 entries in a row, a fifth of a short history.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { statfsSync } from "node:fs";
import { availableParallelism } from "node:os";

import { ActionHistoryCheck, PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";
import type { HistoryCompleteness, IncidentAuditEvent, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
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
const { work, incident } = storedStreams;
const newIndexes = {
  workPerson: "bpmn_platform.audit_work_actor_kind_ordinal_idx",
  incidentPerson: "bpmn_platform.audit_incident_actor_kind_ordinal_idx",
  incidentKind: "bpmn_platform.audit_incident_kind_ordinal_idx",
  workInstance: "bpmn_platform.work_audit_outbox_host_ordinal_idx",
  workProcess: "bpmn_platform.audit_work_task_process_ordinal_idx",
  incidentProcess: "bpmn_platform.audit_incident_process_ordinal_idx",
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

/** The tasks of the one large instance, by their number. */
const large = { first: Math.floor(Number(process.argv[2]) / 12), count: Math.min(50_000, Math.floor(Number(process.argv[2]) / 15)) };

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
      'start:36:' || ${uuidSql(`CASE WHEN task BETWEEN ${String(large.first)} AND ${String(large.first + large.count - 1)} THEN 'large instance' ELSE 'instance' || (task / 2 - (task % 2) * 500) END`)} || ':2:17:18:StartEvent_Invoice' AS instance,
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
  const [, cleanedMs] = await timed(async () => { for (const table of tables) await ask(`${parts.has("counting") ? "ANALYZE" : "VACUUM (ANALYZE)"} ${table}`); });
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

const repositoriesOf = (runtime: PostgresqlRuntime): Repositories =>
  ({ work: new PostgresqlAuditRepository(runtime), incident: new PostgresqlIncidentAuditRepository(runtime) });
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

async function looksAt(entries: number, ofOperators: number): Promise<Readonly<{ indexed: readonly Look[]; ofPerson: readonly Look[] }>> {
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
  const largeInstance = await text("hosting_process_instance_id", work.sink, "ordinal = $1", [large.first * 3 + 1]);
  const fewThere = await one(`SELECT convert_from(actor_id, 'UTF8') FROM ${work.sink} WHERE hosting_process_instance_id = convert_to($1, 'UTF8') GROUP BY actor_id ORDER BY count(*), actor_id LIMIT 1`, [largeInstance]);
  read(`the large instance has ${await one(`SELECT count(*) FROM ${work.sink} WHERE hosting_process_instance_id = convert_to($1, 'UTF8')`, [largeInstance])} entries, ${await one(`SELECT count(*) FROM ${work.sink} WHERE hosting_process_instance_id = convert_to($1, 'UTF8') AND actor_id = convert_to($2, 'UTF8')`, [largeInstance, fewThere])} of them by the person with the fewest`);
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
      { name: "tasks, busiest person, process of the task, the person's oldest", read: ofWork({ taskProcessInstanceId: oldest }) },
      { name: "tasks, busiest person, process of the task, where the person did nothing", read: ofWork({ taskProcessInstanceId: "start:36:no-such-instance" }) },
      { name: "tasks, quiet person, process of the task, where the person did nothing", read: ofWork({ actorId: quiet, taskProcessInstanceId: "start:36:no-such-instance" }) },
      { name: "operators, one old incident without its instance", read: ofOperator({ incidentId: oldestIncident }) },
      { name: "operators, busiest operator, one old incident without its instance", read: ofOperator({ actorId: busyOperator, incidentId: oldestIncident }) },
      { name: "tasks, a person with few entries in the large instance", read: ofWork({ actorId: fewThere, hostingProcessInstanceId: largeInstance }) },
      { name: "tasks, somebody without any entry in the large instance", read: ofWork({ actorId: "nobody@example.org", hostingProcessInstanceId: largeInstance }) },
      { name: "tasks, busiest person in the large instance", read: ofWork({ hostingProcessInstanceId: largeInstance }) },
      { name: "tasks, a person with few entries, process of the task is the large instance", read: ofWork({ actorId: fewThere, taskProcessInstanceId: largeInstance }) },
    ],
    ofPerson: [
      { name: "tasks, busiest person, newest", read: ofWork({}) },
      { name: "tasks, busiest person, from the middle", read: ofWork({ afterOrdinal: half }) },
      { name: "tasks, quiet person, newest", read: ofWork({ actorId: quiet }) },
      { name: "operators, busiest operator, newest", read: ofOperator({ actorId: busyOperator }) },
    ],
  };
}

/** How many entries the daily check is told to have found damaged. They are whole, so a look counts those alone that it does not read again. */
let knownDamage = 0;
const requireWhole = ({ completeness }: Answer, name: string) => {
  assert.deepEqual([completeness.comparison, completeness.missing, completeness.notCopied, completeness.incompleteIndexes], ["compared", 0, 0, undefined], name);
  assert.ok(completeness.damaged <= knownDamage, name);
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

async function measurePages(name: string, looks: readonly Look[], diskTurns: number): Promise<void> {
  const missed: string[] = [];
  for (const look of looks) {
    if (leftMs() < 0) { failures += 1; read(`${name}: ${look.name}: NOT MEASURED, the time of the job is over`); continue; }
    const from = watched(database.runtime);
    const repositories = repositoriesOf(from.runtime);
    const times = await timesOf(look, repositories, diskTurns, 11).catch((error: unknown) => error instanceof Error ? error : new Error(String(error)));
    if (times instanceof Error) {
      // One that the product breaks off misses its bar; another answer than wanted is a fault of the measurement or the product.
      if (times instanceof assert.AssertionError) failures += 1;
      missed.push(look.name);
      read(`${name}: ${look.name} FAILED after ${String(from.sent.length)} statements: ${String(times)}`);
      continue;
    }
    const { disk, memory, answer } = times;
    const isKept = Math.max(...disk) < barOfAPageMs;
    if (!isKept) missed.push(look.name);
    read(`${name}: ${look.name}: disk ${spread(disk)} ms, memory ${spread(memory)} ms, ${String(answer.shown.length)} entries shown, ${String(from.sent.length / (disk.length + memory.length))} statements, ${String(answer.completeness.damaged)} damaged counted; bar ${String(barOfAPageMs)} ms from the disk: ${isKept ? "KEPT" : "MISSED"}`);
    if (!isKept) for (const query of from.sent.slice(0, from.sent.length / (disk.length + memory.length))) read(`${name}: ${look.name}: plan ${await planOf(query)}`);
  }
  read(`BAR ${name}: ${missed.length === 0 ? "KEPT by every look" : `MISSED by ${missed.join("; ")}`}`);
}

async function measureKnown(entries: number, looks: readonly Look[]): Promise<void> {
  for (const known of [100, 1_000]) {
    await ask("DELETE FROM bpmn_platform.action_history_damage");
    await ask(`INSERT INTO bpmn_platform.action_history_damage (history, ordinal, kind)
      SELECT 'work', number * $1::bigint, 'damaged' FROM generate_series(1, $2::bigint) AS number`, [Math.max(1, Math.floor((entries - 10_000) / known)), Math.min(known, entries - 10_000)]);
    // These entries are whole. A look reads those again that its page reaches, which is what costs.
    knownDamage = known;
    await measurePages(`while ${String(known)} entries are known to be damaged`, looks, 5);
  }
  knownDamage = 0;
  await ask("DELETE FROM bpmn_platform.action_history_damage");
}

/** What the looks of a person cost where only the index by person and kind is left, as the product asks today and with each kind asked for by itself. */
async function measurePerson(looks: readonly Look[]): Promise<void> {
  const smaller = ["bpmn_platform.audit_work_actor_ordinal_idx", "bpmn_platform.audit_incident_actor_ordinal_idx"];
  const setValid = async (isValid: boolean) => { for (const name of smaller) await ask("UPDATE pg_index SET indisvalid = $1 WHERE indexrelid = $2::regclass", [isValid, name]); };
  await setValid(false);
  try {
    await measurePages("without the smaller index by person, as the product asks", looks, 2);
    for (const [name, table, person, kinds] of [
      ["busiest person", work.sink, workPerson(1), ["claim", "release", "completion"]], ["quiet person", work.sink, workPerson(1_900), ["claim", "release", "completion"]],
      ["busiest operator", incident.sink, operator(1), ["retryIncident", "cancelIncidentProcess", "cancelInstance", "releaseHeldStep"]],
    ] as const) {
      const text = `SELECT found.ordinal::text AS number FROM unnest($2::text[]) AS asked (kind) CROSS JOIN LATERAL (
        SELECT page.ordinal FROM ${table} AS page WHERE page.actor_id = convert_to($1, 'UTF8') AND page.action_kind = asked.kind ORDER BY page.ordinal DESC LIMIT 51) AS found
        ORDER BY found.ordinal DESC LIMIT 51`;
      const values = [person, kinds];
      const [disk, memory]: [number[], number[]] = [[], []];
      for (let turn = 0; turn < 5; turn += 1) { await evict(); disk.push((await timed(async () => await ask(text, values)))[1]); }
      for (let turn = 0; turn < 11; turn += 1) memory.push((await timed(async () => await ask(text, values)))[1]);
      const found = (await ask(text, values)).map(({ number }) => String(number));
      await setValid(true);
      const expected = (await ask(`SELECT page.ordinal::text AS number FROM ${table} AS page WHERE page.actor_id = convert_to($1, 'UTF8') ORDER BY page.ordinal DESC LIMIT 51`, [person])).map(({ number }) => String(number));
      await setValid(false);
      assert.deepEqual(found, expected, name);
      read(`without the smaller index by person, each kind by itself, the numbers of a page alone: ${name}: disk ${spread(disk)} ms, memory ${spread(memory)} ms; ${await planOf({ text, values })}`);
    }
  } finally { await setValid(true); }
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
      let comparedMs: number | null = null;
      for (let attempts = 1; ; attempts += 1) {
        const { apply } = await check.step(Buffer.from(history), { deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal });
        await database.runtime.transaction(async (session) => { await apply(session); });
        const [row] = await ask("SELECT through_ordinal, checked_ordinal, counting, result_entries, result_damaged, result_missing, result_compared, result_index_losses FROM bpmn_platform.action_history_checks WHERE history = $1", [history]);
        const tookMs = performance.now() - began;
        // The counting can begin in the attempt that compares the last entries, so it takes up to half an attempt more than what is told.
        if (comparedMs === null && row!.checked_ordinal !== null && row!.checked_ordinal === row!.through_ordinal) comparedMs = tookMs;
        if (row!.through_ordinal !== null && leftMs() > 0) { await new Promise((resolve) => { setTimeout(resolve, 250); }); continue; }
        if (row!.through_ordinal !== null) {
          failures += 1;
          read(`daily run of ${history}: NOT ENDED, ${String(row!.checked_ordinal)} of ${String(heads[history])} entries in ${shown(tookMs / 1_000)} s`);
          return;
        }
        assert.deepEqual([Number(row!.result_entries), Number(row!.result_damaged), Number(row!.result_missing), row!.result_compared, row!.result_index_losses], [heads[history], 0, 0, true, []]);
        together += tookMs;
        const cpu = process.cpuUsage(cpuBefore);
        read(`daily run of ${history}: ${String(heads[history])} entries in ${shown(tookMs / 1_000)} s and ${String(attempts)} attempts, ${shown(tookMs / heads[history] * 1_000)} s for a million; this process computed ${shown((cpu.user + cpu.system) / 1_000_000)} s; the counting through the indexes ${comparedMs === null ? "fitted into the last attempt" : `took ${shown((tookMs - comparedMs) / 1_000)} s`}`);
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

/** The counting of a daily run that has compared all entries. Told as it goes, since it may take longer than the job. */
async function measureCounting(heads: Readonly<Record<"work" | "incident", number>>, looks: readonly Look[]): Promise<void> {
  const check = new ActionHistoryCheck(database.runtime);
  const beside: number[] = [];
  let isOver = false;
  let together = 0;
  const step = async (history: string, deadlineEpochMs: number) => {
    const { apply } = await check.step(Buffer.from(history), { deadlineEpochMs, signal: new AbortController().signal });
    await database.runtime.transaction(async (session) => { await apply(session); });
  };
  for (const history of ["work", "incident"] as const) {
    await step(history, Date.now());
    await ask("UPDATE bpmn_platform.action_history_checks SET checked_ordinal = through_ordinal WHERE history = $1", [history]);
  }
  await evict();
  const looking = (async () => {
    const repositories = repositoriesOf(database.runtime);
    for (let turn = 0; !isOver; turn += 1) {
      beside.push((await timed(async () => await looks[turn % looks.length]!.read(repositories)))[1]);
      await new Promise((resolve) => { setTimeout(resolve, 1_000); });
    }
  })().then(() => null, (error: unknown) => error);
  try {
    for (const history of ["work", "incident"] as const) {
      const began = performance.now();
      const told = new Set<string>();
      let [shortest, longestMs, lastTold] = [Number.POSITIVE_INFINITY, 0, 0];
      for (let attempts = 1; ; attempts += 1) {
        const [, attemptMs] = await timed(async () => { await step(history, Date.now() + 10_000); });
        longestMs = Math.max(longestMs, attemptMs);
        const [row] = await ask("SELECT through_ordinal, counting, result_entries, result_compared, result_index_losses FROM bpmn_platform.action_history_checks WHERE history = $1", [history]);
        const tookMs = performance.now() - began;
        const counting = row!.counting as Readonly<{ counted: Readonly<Record<string, number>>; under: Readonly<{ entries: number; length: number }> | null }> | null;
        if (counting?.under != null) shortest = Math.min(shortest, counting.under.length);
        for (const [name, held] of Object.entries(counting?.counted ?? {})) {
          if (told.has(name)) continue;
          told.add(name);
          read(`counting of ${history}: ${name}: ${String(held)} entries, over ${shown(tookMs / 1_000)} s after the beginning`);
        }
        if (row!.through_ordinal === null) {
          assert.deepEqual([Number(row!.result_entries), row!.result_compared, row!.result_index_losses], [heads[history], true, []]);
          together += tookMs;
          read(`counting of ${history}: ended after ${shown(tookMs / 1_000)} s and ${String(attempts)} attempts, the longest ${shown(longestMs / 1_000)} s, the smallest part between two attempts ${String(shortest)} entries`);
          break;
        }
        if (tookMs - lastTold > 60_000) { lastTold = tookMs; read(`counting of ${history}: after ${shown(tookMs / 1_000)} s ${JSON.stringify(counting?.under)}`); }
        if (leftMs() < 60_000) {
          read(`BAR counting: MISSED, NOT ENDED: ${history} after ${shown(tookMs / 1_000)} s and ${String(attempts)} attempts, the longest ${shown(longestMs / 1_000)} s, the smallest part ${String(shortest)} entries, ${JSON.stringify(counting)}`);
          return;
        }
        await new Promise((resolve) => { setTimeout(resolve, 250); });
      }
    }
  } finally {
    isOver = true;
    const failure = await looking;
    if (failure !== null) { failures += 1; read(`a look beside the counting FAILED: ${String(failure)}`); }
    if (beside.length > 0) read(`${String(beside.length)} looks beside the counting: ${spread(beside)} ms`);
  }
  read(`BAR counting: ${shown(together / 60_000)} minutes for both histories, bar 10: ${together < 10 * 60_000 ? "KEPT" : "MISSED"}`);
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

/** The entries behind `head`, two for each action, in some of the instances that the store knows. */
function* laterOperatorEntries(head: number, instances: readonly string[]): Generator<Readonly<{ ordinal: number; event: IncidentAuditEvent }>, never> {
  for (let ordinal = head + 1; ;) {
    const [instance, actorId, actionId] = [instances[Math.floor(Math.random() * instances.length)]!, operator(Math.floor(50 ** Math.random())), randomUUID()];
    for (const outcome of ["reserved", "committed"] as const) {
      yield incidentItem(ordinal, {
        eventId: randomUUID(), actorId, recordedAt: new Date().toISOString(), hostingProcessInstanceId: instance,
        incidentId: { effectId: { processInstanceId: instance, elementId: "Activity_BookInvoice", activation: 1 }, generation: 1 }, actionId, actionKind: "retryIncident", outcome,
      });
      ordinal += 1;
    }
  }
}

type Written = Readonly<{
  entries: number;
  /** The entry to come: what its producer does beside storing it, its values, and how the recovery Worker copies it. */
  next: () => Readonly<{
    prepare: (session: PostgresqlSession) => Promise<unknown>; ordinal: number; eventId: string; actionId: string; outcome: string; json: string; instance: string;
    copy: (session: PostgresqlSession) => Promise<unknown>;
  }>;
  stream: typeof work | typeof incident;
  added: readonly string[];
  /** The one of them by the process of a task or an incident. */
  byProcess: string;
  smallerByPerson: string;
}>;

function ofTasks(entries: number): Written {
  const repository = new PostgresqlAuditRepository(database.runtime);
  const later = laterEntries(entries);
  return {
    entries, stream: work, added: [newIndexes.workPerson, newIndexes.workInstance, newIndexes.workProcess], byProcess: newIndexes.workProcess, smallerByPerson: "bpmn_platform.audit_work_actor_ordinal_idx",
    next: () => {
      const item = later.next().value;
      const { eventId, action, hostingProcessInstanceId } = item.event;
      return {
        prepare: async () => undefined, ordinal: item.ordinal, eventId, actionId: action.actionId, outcome: action.outcome, json: JSON.stringify(item.event), instance: hostingProcessInstanceId,
        copy: async (session) => await repository.applyAuditRecord(session, item),
      };
    },
  };
}

async function ofOperatorActions(entries: number): Promise<Written> {
  const repository = new PostgresqlIncidentAuditRepository(database.runtime);
  const instances = (await ask("SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.operate_process_instances ORDER BY ordinal LIMIT 1000")).map(({ id }) => String(id));
  const later = laterOperatorEntries(entries, instances);
  return {
    entries, stream: incident, added: [newIndexes.incidentPerson, newIndexes.incidentKind, newIndexes.incidentInstance, newIndexes.incidentProcess], byProcess: newIndexes.incidentProcess,
    smallerByPerson: "bpmn_platform.audit_incident_actor_ordinal_idx",
    next: () => {
      const item = later.next().value;
      const { eventId, actorId, actionId, outcome, hostingProcessInstanceId } = item.event;
      return {
        // The action itself is stored with its first entry.
        prepare: async (session) => outcome !== "reserved" ? undefined : await session.query({
          text: `INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
            incident_activation, incident_generation, action_kind, binding_json, state, result_json) VALUES ($1, $2, $3, $3, $4, 1, 1, 'retryIncident', '{}', 'committed', '{}')`,
          values: [actionId, actorId, hostingProcessInstanceId, "Activity_BookInvoice"].map((value) => Buffer.from(value)),
        }),
        ordinal: item.ordinal, eventId, actionId, outcome, json: JSON.stringify(item.event), instance: hostingProcessInstanceId,
        copy: async (session) => await repository.applyAuditRecord(session, item),
      };
    },
  };
}

/**
 * An entry is written in two transactions: the producer stores it, and the recovery Worker copies it and marks it as delivered. Completing a task
 * writes more than that, so the share of an action is smaller than what is told here. An index that is not ready is not written to, so the same
 * table takes turns with and without the new ones.
 */
async function measureWrites(whose: string, { entries, next, stream, added, byProcess, smallerByPerson }: Written): Promise<void> {
  const write = async () => {
    const item = next();
    const bytes = (value: string) => Buffer.from(value);
    await database.runtime.transaction(async (session) => {
      await item.prepare(session);
      await session.query({ text: `UPDATE ${stream.sourceHead} SET head = head + 1 WHERE singleton = true RETURNING head` });
      await session.query({
        text: `INSERT INTO ${stream.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id) VALUES ($1, $2, $3, $4, $5, false, $6)`,
        values: [item.ordinal, bytes(item.eventId), bytes(item.actionId), item.outcome, item.json, bytes(item.instance)],
      });
    });
    await database.runtime.transaction(async (session) => {
      await item.copy(session);
      await session.query({ text: `UPDATE ${stream.source} SET delivered = true WHERE ordinal = $1 AND event_id = $2`, values: [item.ordinal, bytes(item.eventId)] });
    });
  };
  const state = (isReady: (name: string) => boolean) => Object.fromEntries([...added, smallerByPerson].map((name) => [name, isReady(name)]));
  const states = {
    "without the new indexes": state((name) => !added.includes(name)),
    "with all new ones": state(() => true),
    "with the new ones but the one by process": state((name) => name !== byProcess),
    "with all new ones, without the smaller one by person": state((name) => name !== smallerByPerson),
  };
  const names = Object.keys(states) as (keyof typeof states)[];
  const setReady = async (ready: Readonly<Record<string, boolean>>) => {
    for (const [name, isReady] of Object.entries(ready)) await ask("UPDATE pg_index SET indisready = $1 WHERE indexrelid = $2::regclass", [isReady, name]);
  };
  const [rounds, length] = [16, 150] as const;
  for (const commit of ["on", "off"] as const) {
    await ask(`ALTER SYSTEM SET synchronous_commit = ${commit}`);
    await ask("SELECT pg_reload_conf()");
    await new Promise((resolve) => { setTimeout(resolve, 1_000); });
    for (let count = 0; count < 300; count += 1) await write();
    const taken = new Map(names.map((name) => [name, [] as number[]]));
    const logged = new Map(names.map((name) => [name, [] as number[]]));
    for (let round = 0; round < rounds; round += 1) for (let place = 0; place < names.length; place += 1) {
      const name = names[(round + place) % names.length]!;
      await setReady(states[name]);
      // The first ones read the changed catalog.
      for (let count = 0; count < 6; count += 1) await write();
      const before = await one("SELECT pg_current_wal_insert_lsn()");
      const [, ms] = await timed(async () => { for (let count = 0; count < length; count += 1) await write(); });
      taken.get(name)!.push(ms / length);
      logged.get(name)!.push(Number(await one("SELECT pg_wal_lsn_diff(pg_current_wal_insert_lsn(), $1::pg_lsn)", [before])) / length);
    }
    const without = taken.get(names[0]!)!;
    const what = `${whose}, from ${String(entries)} entries on, ${commit === "on" ? "as an installation commits" : "without waiting for the disk"}`;
    for (const name of names) read(`a write, ${what}, ${name}: ${spread(taken.get(name)!)} ms, ${shown(middle(logged.get(name)!))} bytes of write-ahead log`);
    for (const name of names.slice(1)) {
      const ratio = middle(taken.get(name)!.map((ms, round) => ms / without[round]!));
      read(`BAR a write, ${what}, ${name}: ${ratio.toFixed(3)} times, bar ${String(barOfAWrite)}: ${ratio <= barOfAWrite ? "KEPT" : "MISSED"}`);
    }
  }
  await setReady(states["with all new ones"]);
  await ask("ALTER SYSTEM RESET synchronous_commit");
  await ask("SELECT pg_reload_conf()");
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
  const { indexed, ofPerson } = await looksAt(entries, ofOperators);
  await guarded("the migration", async () => {
    const [, ms] = await timed(async () => { await database.migrate(); });
    read(`the migration took ${shown(ms / 1_000)} s; the limit for one statement is 300 s`);
    for (const name of Object.values(newIndexes)) {
      const entriesOfIt = name.includes("incident") ? ofOperators : entries;
      read(`${name}: ${await sizeOf(name)}, ${shown(Number(await one("SELECT pg_relation_size($1::regclass)", [name])) / entriesOfIt)} bytes an entry`);
    }
  });
  if (parts.has("pages")) await guarded("pages", async () => { await measurePages("pages", indexed, 5); });
  if (parts.has("known")) await guarded("known damage", async () => { await measureKnown(entries, [indexed[0]!, indexed[1]!, indexed[5]!, indexed[7]!]); });
  if (parts.has("daily")) await guarded("daily run", async () => { await measureDaily({ work: entries, incident: ofOperators }, [indexed[0]!, indexed[7]!, indexed[10]!]); });
  if (parts.has("counting")) await guarded("counting", async () => { await measureCounting({ work: entries, incident: ofOperators }, [indexed[0]!, indexed[7]!, indexed[10]!]); });
  if (parts.has("person")) await guarded("without the smaller index by person", async () => { await measurePerson(ofPerson); });
  if (parts.has("writes")) {
    await guarded("writes of tasks", async () => { await measureWrites("tasks", ofTasks(entries)); });
    await guarded("writes of operators", async () => { await measureWrites("operators", await ofOperatorActions(ofOperators)); });
  }
}

try {
  await main();
} finally {
  await patient.close();
  await database.drop();
}
read(`${String(failures)} parts failed or were not measured (0 is wanted)`);
process.exitCode = failures === 0 ? 0 : 1;
