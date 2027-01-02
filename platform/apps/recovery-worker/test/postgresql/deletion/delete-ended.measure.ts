/**
 * Lets two Workers delete ended instances beside 300 new ones a minute (`.github/deletion-trial.md` has the question, the parts and the bars).
 * usage: node delete-ended.measure.ts <rehearse|try|large|migrate|causes> <sample database> <ended> <open> <seconds of the whole>. `migrate` only times migration 0067 on the stock, and `causes` runs only what the two bars of the pause and of the large instance need. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { statfsSync } from "node:fs";
import { cpus, loadavg } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";

import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { databaseNow, deletionStore, letItBeTurnedOn } from "../../support/deletion-store.ts";
import { openLists } from "../../support/open-lists.ts";
import { copyInstance, tablesOfOne } from "../../support/statement-plans.ts";
import type { ReadingRole } from "./delete-ended.reading.ts";
import type { Beat, Report, Role, StoredStep } from "./delete-ended.role.ts";
import { timeMigration } from "./migration.ts";
import { partMark, ProcessorUse } from "./processors.ts";
import type { Use } from "./processors.ts";
import { copySql, freshNameSql, nameSql, noteTable, nowSql, tables, takeTemplate } from "./rows.ts";
import type { Template } from "./rows.ts";

const dist = async (name: string) => await import(new URL(`../../../dist/${name}.js`, import.meta.url).href) as unknown;
const { clearDeletions } = await dist("deletion-clearing") as typeof import("../../../src/deletion-clearing.ts");
const { decideDeletions } = await dist("deletion-decision") as typeof import("../../../src/deletion-decision.ts");

const [kind, sampleName, endedText, openText, secondsText] = process.argv.slice(2);
const [wanted, open] = [Number(endedText), Number(openText)];
const dayMs = 86_400_000;
assert.ok((kind === "rehearse" || kind === "try" || kind === "large" || kind === "migrate" || kind === "causes") && /^[a-z_]+$/u.test(sampleName ?? "") && wanted % 1_000 === 0 && wanted > 0 && open >= 100);
const isCauses = kind === "causes";
const isTry = kind !== "large" && !isCauses;
/** With a thousand instances every step runs once, and one that fails is told and does not stop the next, so that one run shows all that is wrong. */
const isRehearsal = kind === "rehearse";
/** Every fifth instance ended an hour ago, so its days are not over and nothing of it may change. A Message names some of the others: of two in each fifty one that Temporal forgot, and one that it still knows, which keeps the instance. */
const staysSql = (number: string) => `${number} % 5 = 0`;
const [forgottenSql, keptSql] = [(number: string) => `${number} % 50 IN (3, 28)`, (number: string) => `${number} % 50 = 7`] as const;
const began = Date.now();
const endsAt = began + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
const at = (database: string) => Object.assign(new URL(baseUrl), { pathname: `/${database}` }).toString();
const targetName = `${sampleName!}_${kind}_copy`;
const target = at(targetName);

const label = `${kind}`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
/** `null` where nothing can be said of it. */
const bar = (name: string, holds: boolean | null, figures: string) => { console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds === null ? "CANNOT BE JUDGED" : holds ? "HOLDS" : "FALLS"}: ${figures}`); };
const share = (times: readonly number[], part: number): number => {
  const sorted = times.toSorted((a, b) => a - b);
  return sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * part))] ?? 0;
};
const shown = (times: readonly number[]): string => times.length === 0 ? "none"
  : `half under ${share(times, 0.5).toFixed(1)} ms, 95 % under ${share(times, 0.95).toFixed(1)} ms, longest ${share(times, 1).toFixed(1)} ms (${String(times.length)})`;
const mb = (bytes: number) => `${(bytes / 1_048_576).toFixed(1)} MB`;
const freeBytes = (): number => { const { bavail, bsize } = statfsSync("/"); return bavail * bsize; };

const connect = (connectionString: string, applicationName: string, maxConnections: number, limitMs: number): PostgresqlRuntime => createPostgresqlRuntime({
  connectionString, applicationName, maxConnections, connectionTimeoutMs: 5_000, idleTimeoutMs: 600_000, queryTimeoutMs: limitMs, statementTimeoutMs: limitMs,
  lockTimeoutMs: Math.min(limitMs, 60_000), idleInTransactionSessionTimeoutMs: Math.max(5_000, limitMs),
});
const admin = connect(baseUrl, "deletion-admin", 1, 600_000);
// One that a smaller run left.
await admin.query({ text: `DROP DATABASE IF EXISTS ${targetName} WITH (FORCE)` });
await admin.query({ text: `CREATE DATABASE ${targetName} TEMPLATE ${sampleName!}` });
/** The product ends a statement after 5 seconds. Filling in and building the indexes takes longer. */
const patient = connect(target, "deletion-patient", 6, 7_200_000);
/** What the servers and the recovery Worker ask with, under the limits of the product. */
const product = connect(target, "deletion-product", 8, 5_000);
const store = deletionStore(patient);
const value = async (text: string, values: readonly unknown[] = []): Promise<number> => Number(Object.values((await patient.query({ text, values })).rows[0] ?? {})[0]);

/** Why instances are held back, by the reason that the program stored, and how many of each. */
async function heldBack(key: Buffer | null = null): Promise<string> {
  const { rows } = await patient.query({ text: "SELECT obstacle, count(*)::int AS held FROM bpmn_platform.operate_history_deletion_held_back WHERE $1::bytea IS NULL OR process_instance_id = $1 GROUP BY obstacle ORDER BY obstacle", values: [key] });
  return rows.map(({ obstacle, held }) => `${String(obstacle)} ${String(held)}`).toString() || "none";
}
/** What the program looks at to decide on an instance, as it is stored. */
async function seenOf(key: Buffer): Promise<string> {
  const { rows: [row] } = await patient.query({
    text: `SELECT to_jsonb(each)::text AS seen FROM (SELECT
      (SELECT observation || CASE WHEN counted THEN ', counted' ELSE ', NOT counted' END FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1) AS operate,
      (SELECT observation FROM bpmn_platform.work_processes WHERE process_instance_id = $1) AS work,
      (SELECT state || ', pending ' || operate_pending || ' ' || work_pending FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = $1) AS start,
      (SELECT count(*) FROM bpmn_platform.instance_readings WHERE process_instance_id = $1) AS readings,
      (SELECT count(*) FROM bpmn_platform.work_audit_outbox WHERE hosting_process_instance_id = $1 AND NOT delivered) AS task_entries_not_copied,
      (SELECT count(*) FROM bpmn_platform.operate_incident_action_audit_outbox WHERE hosting_process_instance_id = $1 AND NOT delivered) AS action_entries_not_copied,
      (SELECT count(*) FROM bpmn_platform.work_completions WHERE hosting_process_instance_id = $1 AND state NOT IN ('committed', 'rejected')) AS completions_undecided,
      (SELECT count(*) FROM bpmn_platform.operate_incident_actions WHERE hosting_process_instance_id = $1 AND state IN ('reserved', 'submitting', 'indeterminate')) AS actions_undecided,
      (SELECT count(*) FROM bpmn_platform.operate_sent_commands WHERE named_process_instance_id = $1) AS messages
    ) AS each`,
    values: [key],
  });
  return `held back by ${await heldBack(key)}; stored: ${String(row!.seen)}`;
}

/** The steps that failed, which only the rehearsal outlives. */
const failed: string[] = [];
let stepsDone = 0;
async function step<Result>(name: string, run: () => Promise<Result>): Promise<Result | undefined> {
  const from = Date.now();
  stepsDone += 1;
  const number = stepsDone;
  try {
    const result = await run();
    tell(`step ${String(number)}, ${name}: done in ${((Date.now() - from) / 1_000).toFixed(1)} s`);
    return result;
  } catch (error) {
    failed.push(`${String(number)} ${name}`);
    tell(`STEP ${String(number)} FAILED, ${name}: ${String(error instanceof Error ? error.stack : error).slice(0, 1_500)}`);
    if (!isRehearsal) throw error;
    return undefined;
  }
}

// ---- The fill

const p = openLists(product, () => performance.now());
const lists = p.lists({ sharedForMs: 1 });
const look = new PostgresqlInstanceLookRepository(product);
let lookBegan = 0;
/** A whole look a moment ago, so that the turn through all instances goes at its usual pace and the lists count as fresh. */
async function keepLook(): Promise<void> {
  lookBegan = Date.now() - 500;
  await product.query({
    text: `INSERT INTO bpmn_platform.instance_look AS stored (began_at_epoch_ms, rests_until_epoch_ms) VALUES ($1::bigint, $1::bigint + 60000)
      ON CONFLICT (singleton) DO UPDATE SET began_at_epoch_ms = excluded.began_at_epoch_ms, rests_until_epoch_ms = excluded.rests_until_epoch_ms, unshown_since_epoch_ms = NULL`,
    values: [lookBegan],
  });
}

type Samples = Readonly<Record<"straight" | "rework", Readonly<{ id: string; startId: string }>>>;
async function readSamples(): Promise<Samples> {
  const { rows } = await patient.query({ text: "SELECT kind, process_instance_id AS id, start_id FROM bpmn_trial.samples" });
  const samples = Object.fromEntries(rows.map(({ kind: name, id, start_id: startId }) => [String(name), { id: String(id), startId: String(startId) }]));
  assert.ok(samples.straight !== undefined && samples.rework !== undefined, "THE FILL IS WRONG, nothing was measured: the sample has not both instances");
  return samples as Samples;
}

/** Tells the rows and bytes of an instance by table, as the product wrote them. */
async function tellOfRows(name: string, id: string): Promise<void> {
  let [rows, bytes] = [0, 0];
  const each: string[] = [];
  for (const { name: table, key } of tables) {
    const { rows: [row] } = await patient.query({ text: `SELECT count(*)::int AS rows, COALESCE(sum(pg_column_size(stored.*)), 0)::int AS bytes FROM bpmn_platform.${table} AS stored WHERE ${key} = $1::bytea`, values: [Buffer.from(id)] });
    if (Number(row!.rows) === 0) continue;
    rows += Number(row!.rows);
    bytes += Number(row!.bytes);
    each.push(`${table} ${String(row!.rows)} (${(Number(row!.bytes) / 1_024).toFixed(1)} KB)`);
  }
  tell(`rows that the product wrote for the instance "${name}": ${String(rows)} with ${(bytes / 1_024).toFixed(1)} KB without indexes: ${each.toString()}`);
}

type Kept = Readonly<{ table: string; name: string; text: string; isForeign: boolean }>;
/** Takes the indexes and the constraints that need one away, since each would be written at a random place for every row, and returns how to make them again. */
async function dropIndexes(): Promise<readonly Kept[]> {
  const named = tables.map(({ name }) => `'bpmn_platform.${name}'::regclass`).toString();
  const { rows: constraints } = await patient.query({
    text: `SELECT conrelid::regclass::text AS table, conname::text AS name, pg_get_constraintdef(oid) AS text, contype = 'f' AS is_foreign FROM pg_constraint
      WHERE (conrelid IN (${named}) AND contype IN ('p', 'u', 'f')) OR (confrelid IN (${named}) AND contype = 'f') ORDER BY contype = 'f' DESC`,
  });
  const keys = constraints.map(({ table, name, text, is_foreign: isForeign }): Kept => ({
    table: String(table), name: String(name), isForeign: isForeign === true,
    text: `ALTER TABLE ${String(table)} ADD CONSTRAINT "${String(name)}" ${isForeign === true ? `${String(text).replace(/ NOT VALID$/u, "")} NOT VALID` : `${String(text)} WITH (fillfactor = 70)`}`,
  }));
  for (const { table, name } of keys) await patient.query({ text: `ALTER TABLE ${table} DROP CONSTRAINT "${name}"` });
  const { rows: indexes } = await patient.query({
    text: `SELECT indexrelid::regclass::text AS name, indrelid::regclass::text AS table, pg_get_indexdef(indexrelid) AS text FROM pg_index WHERE indrelid IN (${named})`,
  });
  const others = indexes.map(({ name, table, text }): Kept => {
    const [head, ...condition] = String(text).split(" WHERE ");
    return { table: String(table), name: String(name), isForeign: false, text: `${head!} WITH (fillfactor = 70)${condition.length === 0 ? "" : ` WHERE ${condition.reduce((all, one) => `${all} WHERE ${one}`)}`}` };
  });
  for (const { name } of others) await patient.query({ text: `DROP INDEX ${name}` });
  return [...keys.filter(({ isForeign }) => !isForeign), ...others, ...keys.filter(({ isForeign }) => isForeign)];
}

const settings = async (text: string) => { await patient.query({ text }); };

const bigNumber = 9_000_000;
/** How many records the large instance has, and as many steps, two in each of its batches. An ordinary one has some dozens. */
const bigRecords = isRehearsal ? 6_000 : isTry ? 10_000 : 100_000;
/** And entries of the action history, each in both records, beside those of an ordinary one. */
const bigEntries = isRehearsal ? 2_000 : isTry ? 5_000 : 50_000;
/** One more ended instance, with very many records, steps and entries. It ended after all others, so that its turn comes when the trial says so. `behind` is the last number of an entry of the others, by table. */
async function fillBig(template: Template, id: string, place: number, behind: Readonly<Record<string, number>>): Promise<string> {
  const { rows: [named] } = await patient.query({ text: nameSql(template, id), values: [bigNumber] });
  const bigId = String(named!.id);
  const own: Readonly<Record<string, Readonly<Record<string, string>>>> = {
    operate_process_instances: { ordinal: "1999999999", population_ordinal: String(place), ended_at_epoch_ms: `${nowSql} - 86500000` }, work_processes: { population_ordinal: String(place) },
    ...Object.fromEntries(Object.entries(behind).map(([table, last]) => [table, { ordinal: `${String(last)} + stored.trial_seq` }])),
  };
  await patient.withDedicatedSession(async (session) => {
    await session.query({ text: "SET session_replication_role = replica" });
    for (const { name } of template.tables) await session.query({ text: copySql(template, name, own[name] ?? {}), values: [bigNumber, bigNumber] });
    for (const table of ["work_audit_outbox", "audit_work_events"]) {
      const { columns, rows } = template.tables.find(({ name }) => name === table)!;
      const fresh: Readonly<Record<string, string>> = { ordinal: `${String(behind[table]! + rows)} + number`, event_id: "convert_to('large-event-' || number, 'UTF8')", action_id: "convert_to('large-action-' || number, 'UTF8')" };
      await session.query({
        text: `INSERT INTO bpmn_platform.${table} (${columns.map(({ name }) => name).toString()}) OVERRIDING SYSTEM VALUE SELECT ${columns.map(({ name }) => fresh[name] ?? `one.${name}`).toString()}
          FROM (SELECT * FROM bpmn_platform.${table} WHERE hosting_process_instance_id = $1 ORDER BY ordinal LIMIT 1) AS one, generate_series(1, $2::bigint) AS number`,
        values: [Buffer.from(bigId), bigEntries],
      });
    }
    const batches = (table: string) => `INSERT INTO bpmn_platform.${table} (process_instance_id, from_revision, through_revision, command_id, batch_json)
      SELECT one.process_instance_id, 1000000 + number * 2, 1000002 + number * 2, one.command_id, one.batch_json FROM (SELECT * FROM bpmn_platform.${table} WHERE process_instance_id = $1 LIMIT 1) AS one, generate_series(1, $2::bigint / 2) AS number`;
    const each = (table: string, key: string, columns: string, numbers: string, rest: string, own = `one.${rest}`) => `INSERT INTO bpmn_platform.${table} (${key}, ${columns}, ${rest})
      SELECT one.${key}, ${numbers}, ${own} FROM (SELECT * FROM bpmn_platform.${table} WHERE ${key} = $1 LIMIT 1) AS one, generate_series(3, $2::bigint + 2) AS number`;
    const values = [Buffer.from(bigId), bigRecords];
    await session.query({ text: batches("operate_execution_publication_batches"), values });
    await session.query({ text: each("operate_execution_publication_records", "process_instance_id", "revision, batch_from_revision", "1000000 + number, 1000000 + (number - 1) / 2 * 2", "record_json"), values });
    await session.query({ text: batches("operate_flow_node_occurrence_batches"), values });
    await session.query({ text: each("operate_flow_node_occurrences", "hosting_process_instance_id", "start_revision, start_index", "1000000 + number, 1", "occurrence_json", `'{"step":' || number || ',' || substr(one.occurrence_json, 2)`), values });
    await session.query({ text: "RESET session_replication_role" });
  });
  return bigId;
}

async function fill({ straight, rework }: Samples): Promise<Readonly<{ template: Template; ended: number; bigId: string; entriesOfBig: number }>> {
  await settings(letItBeTurnedOn);
  const template = await takeTemplate(patient, rework.id, rework.startId);
  assert.ok(!template.tables.some(({ name }) => name === "instance_readings"), "THE FILL IS WRONG, nothing was measured: the instance that is copied is still read, which holds every copy back");
  for (const { id } of [straight, rework]) p.engine.states.set(id, "closed");
  await p.start("open-0");
  await p.turn();
  assert.equal(await p.look(), null);
  await p.turn();
  assert.deepEqual(await p.turn(), [], "THE FILL IS WRONG, nothing was measured: the instance that is copied has to be at rest");
  await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(patient, "open-0", first, last); });
  const registered = await value("SELECT max(population_ordinal) FROM bpmn_platform.operate_process_instances");

  const entries = (name: string) => template.tables.find((each) => each.name === name)?.rows ?? 0;
  const heads = { work: await value("SELECT head FROM bpmn_platform.work_audit_source_head"), incident: await value("SELECT head FROM bpmn_platform.operate_incident_action_audit_source_head") };
  /** An entry's number lies among those of the other instances of its portion. */
  const ordinalAfter = (head: number, each: number) => `${String(head)} + ($1::bigint - 1) * ${String(each)} + (stored.trial_seq - 1) * ($2::bigint - $1::bigint + 1) + (fresh.number - $1::bigint) + 1`;
  const own: Readonly<Record<string, Readonly<Record<string, string>>>> = {
    operate_process_instances: {
      ordinal: "1000000000 + fresh.number", population_ordinal: `${String(registered)} + fresh.number`,
      // Ended two days ago and before, 300 a minute, the oldest with the lowest number, and those that stay one to three hours ago.
      ended_at_epoch_ms: `${nowSql} - CASE WHEN ${staysSql("fresh.number")} THEN 3600000 + (${String(wanted)} - fresh.number) * 7200000 / ${String(wanted)} ELSE 172800000 + (${String(wanted)} - fresh.number) * 200 END`,
    },
    work_processes: { population_ordinal: `${String(registered)} + fresh.number` },
    work_audit_outbox: { ordinal: ordinalAfter(heads.work, entries("work_audit_outbox")) },
    audit_work_events: { ordinal: ordinalAfter(heads.work, entries("audit_work_events")) },
    operate_incident_action_audit_outbox: { ordinal: ordinalAfter(heads.incident, entries("operate_incident_action_audit_outbox")) },
    audit_incident_events: { ordinal: ordinalAfter(heads.incident, entries("audit_incident_events")) },
  };
  const kept = await dropIndexes();
  for (const text of ["fsync = off", "full_page_writes = off", "synchronous_commit = off", "max_wal_size = '3GB'", "autovacuum = off"]) await settings(`ALTER SYSTEM SET ${text}`);
  await settings("SELECT pg_reload_conf()");
  const freeBefore = freeBytes();
  // Indexes and what sorting them takes need about half of what the rows take, and 10 GB stay for the trial itself.
  const hasRoom = () => freeBytes() > (freeBefore - freeBytes()) * 0.5 + 10 * 1_073_741_824;
  const stopsAt = began + (endsAt - began) * 0.3;
  const filling = Date.now();
  let [next, ended] = [0, 0];
  await Promise.all(Array.from({ length: 4 }, async () => {
    await patient.withDedicatedSession(async (session) => {
      await session.query({ text: "SET session_replication_role = replica" });
      await session.query({ text: "SET work_mem = '256MB'" });
      while (next < wanted && hasRoom() && Date.now() < stopsAt) {
        const first = next + 1;
        next += 1_000;
        ended = next;
        for (const { name } of template.tables) await session.query({ text: copySql(template, name, own[name] ?? {}), values: [first, first + 999] });
      }
      await session.query({ text: "RESET session_replication_role" });
      await session.query({ text: "RESET work_mem" });
    });
  }));
  tell(`filled ${String(ended)} of ${String(wanted)} wanted ended instances in ${((Date.now() - filling) / 60_000).toFixed(1)} minutes${ended < wanted ? ": MORE DID NOT FIT into the disk or the time, so everything below is about this number" : ""}; ${mb(freeBytes())} free`);
  const building = Date.now();
  await patient.query({
    text: `CREATE TABLE bpmn_trial.messages AS SELECT convert_to(${freshNameSql(template, rework.id)}, 'UTF8') AS id, ${keptSql("number")} AS is_known FROM generate_series(1, ${String(ended)}) AS number WHERE ${forgottenSql("number")} OR ${keptSql("number")}`,
  });
  await patient.query({
    text: `INSERT INTO bpmn_platform.operate_sent_commands (kind, command_id, actor_id, sent_at_epoch_ms, asks_at_epoch_ms, content_sha256, engine_sha256, name, receivers, value_names_json, result_json, answered_at_epoch_ms, named_process_instance_id)
      SELECT 'message', convert_to('to ', 'UTF8') || id, 'shop'::bytea, answered, answered, repeat('ab', 32), repeat('12', 32), 'Payment received'::bytea, 'waiting', '["amount"]', '{"kind":"noReceiver"}', answered, id
      FROM (SELECT id, ${nowSql} - CASE WHEN is_known THEN 60000 ELSE 259200000 END AS answered FROM bpmn_trial.messages) AS each`,
  });
  await patient.withDedicatedSession(async (session) => {
    await session.query({ text: "SET maintenance_work_mem = '1GB'" });
    for (const { text } of kept) await session.query({ text });
    await session.query({ text: "RESET maintenance_work_mem" });
  });
  // The large instance has the last place.
  const total = registered + ended + 1;
  for (const [control, head] of [["operate_incident_snapshot_control", "population_head"], ["work_snapshot_control", "population_head"]] as const) await patient.query({ text: `UPDATE bpmn_platform.${control} SET ${head} = $1`, values: [total] });
  const behind: Record<string, number> = {};
  for (const [head, table, before, more] of [
    ["work_audit_source_head", "work_audit_outbox", heads.work, bigEntries], ["audit_work_sink_head", "audit_work_events", heads.work, bigEntries],
    ["operate_incident_action_audit_source_head", "operate_incident_action_audit_outbox", heads.incident, 0], ["audit_incident_sink_head", "audit_incident_events", heads.incident, 0],
  ] as const) {
    behind[table] = before + entries(table) * ended;
    await patient.query({ text: `UPDATE bpmn_platform.${head} SET head = $1`, values: [behind[table] + entries(table) + more] });
  }
  await settings("SELECT setval(pg_get_serial_sequence('bpmn_platform.operate_process_instances', 'ordinal'), 2000000000)");
  await store.keep("days", 1);
  await store.set(true);
  const bigId = await fillBig(template, rework.id, total, behind);
  const entriesOfBig = await entriesOf(bigId);
  await settings("ALTER SYSTEM RESET ALL");
  // Each cleaning stands in the log of PostgreSQL, which the workflow reads at the end.
  await settings("ALTER SYSTEM SET log_autovacuum_min_duration = 0");
  await settings("SELECT pg_reload_conf()");
  for (const name of new Set([...tables.map((each) => each.name), ...tablesOfOne])) await settings(`VACUUM (ANALYZE) bpmn_platform.${name}`);
  await settings("CHECKPOINT");
  tell(`indexes, statistics and a checkpoint took ${((Date.now() - building) / 60_000).toFixed(1)} minutes; the database has ${mb(await value("SELECT pg_database_size(current_database())"))}, ${mb(freeBytes())} are free`);
  return { template, ended, bigId, entriesOfBig };
}
/** How many entries of the two action histories name the instance, in the record that people read. */
const entriesOf = async (id: string): Promise<number> =>
  await value("SELECT (SELECT count(*) FROM bpmn_platform.audit_work_events WHERE hosting_process_instance_id = $1) + (SELECT count(*) FROM bpmn_platform.audit_incident_events WHERE hosting_process_instance_id = $1)", [Buffer.from(id)]);

/** Counts what was filled, and lets the program under test decide on three instances and clear them: one alone, and two that a Message names. */
async function confirm({ template, ended, bigId, entriesOfBig }: Awaited<ReturnType<typeof fill>>, id: string): Promise<void> {
  const wrong = "THE FILL IS WRONG, nothing was measured";
  const bigKey = Buffer.from(bigId);
  await step("count every table", async () => {
    for (const { name, rows } of template.tables) {
      const { key } = tables.find((each) => each.name === name)!;
      // The two samples, the open instances and the large one have rows of their own.
      const others = await value(`SELECT count(*) FROM bpmn_platform.${name} WHERE convert_from(${key}, 'UTF8') LIKE 'open-%' OR ${key} = $1 OR convert_from(${key}, 'UTF8') IN (SELECT process_instance_id FROM bpmn_trial.samples)`, [bigKey]);
      assert.equal(await value(`SELECT count(*) FROM bpmn_platform.${name}`) - others, rows * ended, `${wrong}: ${name}`);
    }
    assert.equal(await value("SELECT count(*) FROM bpmn_platform.operate_execution_publication_records WHERE process_instance_id = $1 AND revision > 1000000", [bigKey]), bigRecords, `${wrong}: the large instance`);
    for (const table of ["work_audit_outbox", "audit_work_events"]) {
      const { rows } = template.tables.find(({ name }) => name === table)!;
      assert.equal(await value(`SELECT count(*) FROM bpmn_platform.${table} WHERE hosting_process_instance_id = $1`, [bigKey]), rows + bigEntries, `${wrong}: entries of the large instance in ${table}`);
    }
    assert.ok(entriesOfBig > bigEntries, `${wrong}: entries of the large instance`);
    assert.equal(await value("SELECT count(*) FROM bpmn_platform.open_instances"), open, `${wrong}: open instances`);
    assert.equal(await value("SELECT count(*) FROM bpmn_platform.operate_sent_commands"), ended * 3 / 50, `${wrong}: Messages`);
  });
  await step("read both lists", async () => {
    await keepLook();
    for (const list of lists) {
      const { told, lost } = await list.read();
      assert.ok(told.length > 0 && lost === 0, `${wrong}: the list ${list.name} tells ${String(told.length)} and lacks ${String(lost)} records`);
    }
  });
  await step("count the instances whose days are over", async () => {
    assert.equal(await value(`SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE observation = 'closed' AND ended_at_epoch_ms <= ${nowSql} - ${String(dayMs)}`), ended * 4 / 5 + 1, `${wrong}: due instances`);
  });
  await step("note what has to stay", async () => {
    await patient.query({
      text: `CREATE TABLE bpmn_trial.before AS SELECT process_instance_id AS id, CASE WHEN observation = 'closed' THEN 'stays' ELSE 'open' END AS class FROM bpmn_platform.operate_process_instances
        WHERE observation <> 'closed' OR ended_at_epoch_ms > ${nowSql} - 43200000`,
    });
    await settings("ANALYZE bpmn_trial.before");
    const of = async (name: string) => await value("SELECT count(*) FROM bpmn_trial.before WHERE class = $1", [name]);
    // The samples ended just now, so their days are not over either.
    assert.deepEqual([await of("stays"), await of("open")], [ended / 5 + 2, open], `${wrong}: what has to stay`);
    before = await rowsByClass("before");
    tell(`what has to stay: ${String(ended / 5 + 2)} ended instances with ${String([...before.values()].reduce((all, classes) => all + (classes.get("stays")?.rows ?? 0), 0))} rows`);
  });
  for (const [number, name, expected] of [[2, "without a Message", [1, 0]], [3, "with a Message that Temporal forgot", [1, 0]], [7, "with a Message that Temporal still knows", [0, 1]]] as const) {
    const key = Buffer.from(String((await patient.query({ text: nameSql(template, id), values: [number] })).rows[0]!.id));
    const pick = { only: key.toString("hex"), onPicked: () => undefined };
    await step(`decide on one ${name}`, async () => {
      const decided = await product.transaction(async (session) => await decideDeletions(session, pick));
      assert.ok(decided.deleted === 1 && decided.heldBack === 0, `${wrong}: nothing can be decided, ${JSON.stringify(decided)}, ${await seenOf(key)}`);
    });
    await step(`clear the one ${name}`, async () => {
      await patient.query({ text: "UPDATE bpmn_platform.operate_process_instances SET deleted_at_epoch_ms = deleted_at_epoch_ms - 3700000 WHERE process_instance_id = $1", values: [key] });
      const cleared = await product.transaction(async (session) => await clearDeletions(session, { ...pick, retentionMs: dayMs }));
      assert.ok(cleared.cleared === expected[0] && cleared.heldBack === expected[1], `${wrong}: one instance cannot be cleared, ${JSON.stringify(cleared)}, ${await seenOf(key)}`);
      const stay = expected[0] === 1 ? [noteTable] : [noteTable, "operate_process_instances", "operate_history_deletion_held_back", "work_processes", "operate_sent_commands"];
      for (const { name: table, key: column } of tables) assert.equal(await value(`SELECT count(*) FROM bpmn_platform.${table} WHERE ${column} = $1`, [key]), stay.includes(table) ? 1 : 0, `${wrong}: rows in ${table}`);
      if (expected[1] === 1) assert.equal(await heldBack(key), "messageKept 1");
      tell(`the note that stays of one has ${String(await value(`SELECT pg_column_size(stored.*) + 4 FROM bpmn_platform.${noteTable} AS stored WHERE process_instance_id = $1`, [key]))} bytes, before its index; ${String(cleared.rows)} rows went`);
    });
  }
}

type Counted = ReadonlyMap<string, ReadonlyMap<string, Readonly<{ rows: number; content: string }>>>;
let before: Counted = new Map();
/** The rows of each table by the class that `bpmn_trial.<name>` gives their instances, and a sum over the content of those that have to stay. Each table is read once. */
async function rowsByClass(name: string): Promise<Counted> {
  const found = new Map<string, Map<string, Readonly<{ rows: number; content: string }>>>();
  for (const { name: table, key } of tables) {
    const { rows } = await patient.query({
      text: `SELECT own.class, count(*)::float8 AS rows, COALESCE(sum(CASE WHEN own.class = 'stays' THEN hashtextextended(stored::text, 0)::numeric END), 0)::text AS content
        FROM bpmn_platform.${table} AS stored JOIN bpmn_trial.${name} AS own ON own.id = stored.${key} GROUP BY own.class`,
    });
    found.set(table, new Map(rows.map(({ class: own, rows: count, content }) => [String(own), { rows: Number(count), content: String(content) }])));
  }
  return found;
}

/** What the readings of an open instance replace with each step. */
const ofReadings = ["instance_readings", "operate_instance_readings", "operate_open_incidents", "work_instance_readings", "work_open_tasks"];
/** Counts, table by table, what is there of every instance after all parts: of those that had to stay, of the open and the new ones, and of those that were decided on or not. */
async function compareAll({ template, ended, bigId }: Awaited<ReturnType<typeof fill>>, armsBegan: number, written: number): Promise<Readonly<{ isRight: boolean; kept: number }>> {
  await patient.query({
    text: `CREATE TABLE bpmn_trial.after AS SELECT every.id, CASE
        WHEN earlier.class IS NOT NULL THEN earlier.class
        WHEN every.id = $1 THEN 'large'
        WHEN stored.observation IS NULL THEN CASE WHEN note.state = 'deleted' THEN 'gone' ELSE 'lost' END
        WHEN stored.observation = 'deleted' AND held.obstacle = 'messageKept' THEN 'kept'
        WHEN stored.observation = 'deleted' AND stored.clearing_began THEN 'begun'
        WHEN stored.observation = 'deleted' THEN 'decided'
        WHEN stored.ended_at_epoch_ms >= $2::bigint THEN 'new' ELSE 'rest' END AS class
      FROM (SELECT process_instance_id AS id FROM bpmn_platform.${noteTable} UNION SELECT process_instance_id FROM bpmn_platform.operate_process_instances UNION SELECT id FROM bpmn_trial.before) AS every
      LEFT JOIN bpmn_trial.before AS earlier ON earlier.id = every.id LEFT JOIN bpmn_platform.${noteTable} AS note ON note.process_instance_id = every.id
      LEFT JOIN bpmn_platform.operate_process_instances AS stored ON stored.process_instance_id = every.id
      LEFT JOIN bpmn_platform.operate_history_deletion_held_back AS held ON held.process_instance_id = every.id`,
    values: [Buffer.from(bigId), armsBegan],
  });
  await settings("ANALYZE bpmn_trial.after");
  const of = new Map((await patient.query({ text: "SELECT class, count(*)::float8 AS instances FROM bpmn_trial.after GROUP BY class" })).rows.map(({ class: own, instances }) => [String(own), Number(instances)]));
  const number = (name: string) => of.get(name) ?? 0;
  tell(`the instances after all parts: ${[...of].map(([name, instances]) => `${name} ${String(instances)}`).toString()}`);
  const after = await rowsByClass("after");
  const wrong: string[] = [];
  const same = (what: string, found: number | string, expected: number | string) => { if (found !== expected) wrong.push(`${what}: ${String(found)} and not ${String(expected)}`); };
  let compared = 0;
  for (const { name: table } of tables) {
    const rows = (name: string) => after.get(table)?.get(name)?.rows ?? 0;
    const earlier = (name: string) => before.get(table)?.get(name)?.rows ?? 0;
    const each = template.tables.find((known) => known.name === table)?.rows ?? 0;
    compared += rows("stays");
    same(`${table}, rows of those that had to stay`, rows("stays"), earlier("stays"));
    same(`${table}, content of those that had to stay`, after.get(table)?.get("stays")?.content ?? "0", before.get(table)?.get("stays")?.content ?? "0");
    if (!ofReadings.includes(table) && rows("open") < earlier("open")) wrong.push(`${table}, rows of the open ones: ${String(rows("open"))} and no longer ${String(earlier("open"))}`);
    same(`${table}, rows of those that are gone`, rows("gone"), table === noteTable ? number("gone") : 0);
    if (table === "operate_sent_commands") continue;
    for (const name of ["rest", "decided", "new"]) same(`${table}, rows of the class ${name}`, rows(name), each * number(name));
    same(`${table}, rows of those that a Message keeps`, rows("kept"), [noteTable, "operate_process_instances", "operate_history_deletion_held_back", "work_processes"].includes(table) ? number("kept") : 0);
  }
  same("instances that are neither stored nor noted as deleted", number("lost"), 0);
  same("new instances", number("new"), written);
  same("open instances in the list", await value("SELECT count(*) FROM bpmn_platform.open_instances"), open);
  same("all that were filled", ["rest", "decided", "begun", "gone", "kept", "stays"].reduce((all, name) => all + number(name), 0) - 2, ended);
  const messages = "FROM bpmn_trial.messages AS sent JOIN bpmn_trial.after AS own ON own.id = sent.id LEFT JOIN bpmn_platform.operate_sent_commands AS stored ON stored.named_process_instance_id = sent.id";
  same("Messages that went before their instance", await value(`SELECT count(*) ${messages} WHERE stored.kind IS NULL AND own.class NOT IN ('gone', 'begun')`), 0);
  same("Messages that Temporal still knows and that went", await value(`SELECT count(*) ${messages} WHERE stored.kind IS NULL AND sent.is_known`), 0);
  bar("nothing of an instance that had to stay was deleted or changed, and every other one is whole or gone, table by table", wrong.length === 0 && compared > 0,
    `${String(compared)} rows of those that had to stay compared in ${String(tables.length)} tables; ${wrong.length === 0 ? "no difference" : `${String(wrong.length)} DIFFERENCES: ${wrong.slice(0, 12).reduce((all, one) => `${all}; ${one}`)}`}`);
  return { isRight: wrong.length === 0 && compared > 0, kept: number("kept") };
}

/** Decides on `count` instances by the program under test, as fast as it can, as the hour between deciding and clearing would take too long here. */
async function decideStock(count: number): Promise<void> {
  const times: number[] = [];
  for (let decided = 0; decided < count;) {
    const from = performance.now();
    const { deleted, heldBack: held } = await product.transaction(async (session) => await decideDeletions(session));
    times.push(performance.now() - from);
    assert.ok(deleted > 0 && held === 0, `NOTHING WAS MEASURED: after ${String(decided)} decisions ${String(deleted)} went and ${String(held)} were held back: ${await heldBack()}`);
    decided += deleted;
  }
  tell(`decided on ${String(count)} instances beforehand, a transaction ${shown(times)}`);
}
/** What the trial changes of very many instances at once. */
const changedAtOnce = ["operate_process_instances", "work_processes", noteTable, "operate_incident_snapshot_control", "work_snapshot_control"];
/**
 * Cleans up what the trial's own changes of very many rows left, so that no part begins with it. PostgreSQL counts the dead rows of a connection up to ten seconds after
 * its transaction. Where a VACUUM went in between, they are gone and are counted all the same: the parts of trial 4 began with 27 % that way.
 */
async function cleanUp(): Promise<void> {
  await pause(12_000);
  const of = (seen: readonly Dead[]) => seen.filter(({ table }) => changedAtOnce.includes(table)).map((each) => `${each.table} ${deadShare(each).toFixed(2)} %`).toString();
  const earlier = of(await deadRows());
  for (const table of changedAtOnce) await settings(`VACUUM (ANALYZE) bpmn_platform.${table}`);
  await settings("CHECKPOINT");
  await pause(2_000);
  tell(`dead rows from the trial's own changes before cleaning up: ${earlier}; after it: ${of(await deadRows())}`);
}
/** Gives the decided instances moments an hour ago, so that from now on 50 become due in each second, and the first 3,000 are due already. So the clearing has as much to do as the deciding leaves behind it. In the rehearsal three become due in a second, since it has so few. */
async function letThemComeDue(): Promise<void> {
  await patient.query({
    text: `UPDATE bpmn_platform.operate_process_instances AS stored SET deleted_at_epoch_ms = ${databaseNow} - ${isRehearsal ? "3600000 + each.place * 400" : "3660000 + each.place * 20"}
      FROM (SELECT process_instance_id, row_number() OVER (ORDER BY ended_at_epoch_ms) AS place FROM bpmn_platform.operate_process_instances WHERE observation = 'deleted' AND NOT clearing_began) AS each
      WHERE stored.process_instance_id = each.process_instance_id`,
  });
  await cleanUp();
}
/** The large instance becomes the next. */
async function letBigComeDue(bigId: string): Promise<void> {
  const key = Buffer.from(bigId);
  // In the rehearsal the Workers have decided on all others by now, and so on this one, too.
  if (await value("SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1 AND observation = 'deleted'", [key]) === 0) {
    const from = performance.now();
    const decided = await product.transaction(async (session) => await decideDeletions(session, { only: key.toString("hex"), onPicked: () => undefined }));
    assert.equal(decided.deleted, 1, `the large instance was not decided: ${await seenOf(key)}`);
    tell(`the decision on the large instance with its ${String(await entriesOf(bigId))} entries took ${(performance.now() - from).toFixed(0)} ms`);
  }
  await patient.query({
    text: `UPDATE bpmn_platform.operate_process_instances SET deleted_at_epoch_ms = LEAST((SELECT min(deleted_at_epoch_ms) FROM bpmn_platform.operate_process_instances WHERE observation = 'deleted' AND NOT clearing_began), ${databaseNow} - 3600000) - 1 WHERE process_instance_id = $1`,
    values: [key],
  });
}
const clearedSoFar = async () => await value("SELECT COALESCE(sum(deleted), 0) FROM bpmn_platform.operate_deleted_instances");

// ---- The arms

type Totals = { beats: Beat[]; halts: NonNullable<Report["isHalted"]>[]; insides: number[]; written: number; startMs: number[]; lateMs: number[]; askedMs: number[]; steps: StoredStep[]; others: number; givenBack: number; failures: Map<string, number> };
const noTotals = (): Totals => ({ beats: [], halts: [], insides: [], written: 0, startMs: [], lateMs: [], askedMs: [], steps: [], others: 0, givenBack: 0, failures: new Map() });
const children = new Set<ChildProcess>();
/** What each program of the trial is for, by its number. */
const purposes = new Map<number, string>([[process.pid, "the trial itself"]]);
const purposeOf = { clear: "a Worker that deletes", write: "the writer of new instances", read: "a recovery Worker with its engine stand-in" } as const;

type Running = Readonly<{ name: string; child: ChildProcess; stop: () => Promise<void> }>;
async function startRole(role: Role | ReadingRole, totals: Totals): Promise<Running> {
  const child = fork(fileURLToPath(new URL(role.kind === "read" ? "delete-ended.reading.ts" : "delete-ended.role.ts", import.meta.url)), [JSON.stringify(role)]);
  children.add(child);
  if (child.pid !== undefined) purposes.set(child.pid, purposeOf[role.kind]);
  let isOver = false;
  const ended = new Promise<void>((resolve) => { child.once("exit", () => { children.delete(child); resolve(); }); });
  await new Promise<void>((resolve, reject) => {
    child.on("message", (report: Report) => {
      totals.written += report.written;
      totals.beats.push(...report.beats);
      if (report.isHalted !== undefined) totals.halts.push(report.isHalted);
      if (report.isInside !== undefined) totals.insides.push(report.isInside);
      totals.steps.push(...report.steps);
      totals.others += report.others;
      totals.givenBack += report.givenBack;
      for (const key of ["startMs", "lateMs", "askedMs"] as const) totals[key].push(...report[key]);
      for (const failure of report.failures) totals.failures.set(failure, (totals.failures.get(failure) ?? 0) + 1);
      if (report.isReady === true) resolve();
      if (report.isOver === true) isOver = true;
    });
    child.once("exit", () => { reject(new Error(`${role.name} ended before it began`)); });
  });
  const stop = async () => {
    if (child.connected) child.send("stop");
    await Promise.race([ended, pause(60_000)]);
    if (!isOver) totals.failures.set(`${role.name} did not end by itself`, 1);
    child.kill("SIGKILL");
  };
  return { name: role.name, child, stop };
}

type Arm = Readonly<{ name: string; seconds: number; pace: number; use: Use; /** Those that were told and stored in the part. */ steps: readonly StoredStep[]; told: number; failures: Map<string, number>; totals: Totals; walOfStarts: number; walOfClearing: number; walOfAll: number; cleared: number; dead: readonly Readonly<{ atSecond: number; tables: readonly Dead[] }>[] }>;
type Dead = Readonly<{ table: string; live: number; dead: number; removed: number; vacuums: number }>;

/** The write-ahead log of the sessions that are named so. */
const walOf = async (name: string): Promise<number> => await value("SELECT COALESCE(sum(wal.wal_bytes), 0)::bigint FROM pg_stat_activity AS session, LATERAL pg_stat_get_backend_wal(session.pid) AS wal WHERE session.application_name LIKE $1 || '%'", [name]);

const deadRows = async (): Promise<readonly Dead[]> => (await patient.query({
  text: `SELECT relname::text AS table, n_live_tup::float8 AS live, n_dead_tup::float8 AS dead, n_tup_del::float8 AS removed, autovacuum_count::int AS vacuums FROM pg_stat_user_tables
    WHERE schemaname = 'bpmn_platform' AND relname IN (${[...tables.map(({ name }) => name), "action_history_marks", "operate_deleted_instances"].map((name) => `'${name}'`).toString()}) ORDER BY n_dead_tup DESC`,
})).rows as unknown as readonly Dead[];

let nextWritten = 0;
let steps = 0;
/**
 * 300 instances a minute of the sample make 20 to 30 steps a second, as each has four to six readings. 80 with today's two lists beside them were too much for four processors
 * without any clearing, and 40 with the lists used 91 % of them (trial 5, a million).
 */
const [fullPace, lowerPace, toldAtOnce] = [30, 20, 10] as const;
/** As many as the recovery Workers of trial 5 of the lists. */
const recoveryWorkers = 3;
/** The engine's list tells `pace` steps a second, each of another instance, until `until`. The recovery Workers read and store them. */
async function tellSteps(pace: number, until: number, failures: Map<string, number>): Promise<number> {
  let [told, lookedAt] = [0, 0];
  for (const from = Date.now(); Date.now() < until; await pause(Math.max(1, Math.min(until, from + told / pace * 1_000) - Date.now()))) {
    try {
      if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
      const now = Date.now();
      const listed = Array.from({ length: toldAtOnce }, () => {
        const [index, made] = [steps % open, Math.floor(steps / open) + 2];
        steps += 1;
        return { processInstanceId: `open-${String(index * 7_919 % open)}`, mark: `run:${String(made)}`, listedAtEpochMs: now };
      });
      // One that could not be told counts as not stored.
      told += listed.length;
      await look.writePage(lookBegan, { beganAtEpochMs: now, endedAtEpochMs: now + 1, listed });
    } catch (error) { const text = String(error instanceof Error ? error.message : error).slice(0, 200); failures.set(text, (failures.get(text) ?? 0) + 1); }
  }
  return told;
}
/** Who uses the processors from now on, until it is stopped. */
const watchProcessors = (): ProcessorUse => new ProcessorUse(() => purposes, async () => {
  const { rows } = await patient.query({ text: "SELECT pid, COALESCE(NULLIF(application_name, ''), backend_type) AS name FROM pg_stat_activity" });
  return new Map(rows.map(({ pid, name }) => [Number(pid), String(name).replace(/-\d+(?:-p\d+)?$/u, "")]));
});
const busyOf = ({ share: used, steal }: Use): number => used + steal;
/** From so much on a time may be that of a computer on which more programs had to do than it has processors. */
const fullFrom = 0.6;
const [queued, taken, own, whole] = [
  ({ queuedMs }: StoredStep) => queuedMs, ({ tookMs }: StoredStep) => tookMs, ({ tookMs, waitedMs }: StoredStep) => tookMs - waitedMs, ({ toldAt, storedAt }: StoredStep) => storedAt - toldAt,
] as const;
const dueNow = async (): Promise<number> => await value("SELECT count(*) FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL");

const deadShare = ({ live, dead }: Readonly<{ live: number; dead: number }>): number => 100 * dead / Math.max(1, live + dead);
let nextWorker = 1;
type During = (workers: readonly Running[], totals: Totals, start: () => Promise<Running>) => Promise<void>;

async function runArm(name: string, seconds: number, pace: number, { template, id }: Readonly<{ template: Template; id: string }>, clearing: number, during: During = async () => undefined): Promise<Arm> {
  const [totals, failures] = [noTotals(), new Map<string, number>()];
  await settings(`DO $part$ BEGIN RAISE LOG '${partMark}${name}'; END $part$`);
  const first = 10_000_000 + nextWritten;
  nextWritten += seconds * 5 + 10_000;
  const [walFrom, clearedFrom] = [await value("SELECT pg_wal_lsn_diff(pg_current_wal_lsn(), '0/0')::bigint"), await clearedSoFar()];
  const writer = await startRole({ kind: "write", name: "deletion-write", connectionString: target, template, id, first, perSecond: 5 }, totals);
  await keepLook();
  const readers = await Promise.all(Array.from({ length: recoveryWorkers }, async (_, index) => await startRole({ kind: "read", name: `deletion-read-${String(index + 1)}`, connectionString: target, since: Date.now() }, totals)));
  const clearers: Running[] = [];
  const start = async () => {
    const one = await startRole({ kind: "clear", name: `deletion-clear-${String(nextWorker)}`, connectionString: target }, totals);
    nextWorker += 1;
    clearers.push(one);
    return one;
  };
  for (let each = 0; each < clearing; each += 1) await start();
  const beganAt = Date.now();
  const until = beganAt + seconds * 1_000;
  const processors = watchProcessors();
  let isOver = false;
  const wal = { starts: 0, clearing: 0 };
  const dead: { atSecond: number; tables: readonly Dead[] }[] = [];
  // The numbers of a session go with it, so they are read while it lasts.
  const watching = (async () => {
    while (!isOver) {
      await pause(2_000);
      [wal.starts, wal.clearing] = [await walOf("deletion-write"), await walOf("deletion-clear")];
      if (dead.length * 30 <= (Date.now() - beganAt) / 1_000) dead.push({ atSecond: Math.round((Date.now() - beganAt) / 1_000), tables: await deadRows() });
    }
  })();
  // With so few instances the Workers rest for a minute after most turns, in which nothing could go wrong.
  const waking = (async () => {
    for (; isRehearsal && !isOver; await pause(300)) await patient.query({ text: `DELETE FROM bpmn_platform.operate_history_deletion_rest WHERE rests_until_epoch_ms > ${nowSql} + 2000` });
  })();
  const extra = during(clearers, totals, start).catch((error: unknown) => { totals.failures.set(`the part itself: ${String(error instanceof Error ? error.message : error).slice(0, 300)}`, 1); });
  const told = await tellSteps(pace, until, failures);
  // That nobody could watch the processors must not cost the part, whose other results stand.
  const use = await processors.stop().catch((error: unknown): Use => {
    tell(`${name}: THE PROCESSORS WERE NOT WATCHED: ${String(error instanceof Error ? error.cause ?? error : error).slice(0, 300)}`);
    return { share: NaN, steal: NaN, processors: NaN, programs: [] };
  });
  const [cleared, walOfAll] = [await clearedSoFar() - clearedFrom, await value("SELECT pg_wal_lsn_diff(pg_current_wal_lsn(), '0/0')::bigint") - walFrom];
  isOver = true;
  await Promise.all([watching, waking, extra]);
  await Promise.all([writer, ...clearers].map(async ({ stop }) => { await stop(); }));
  dead.push({ atSecond: seconds, tables: await deadRows() });
  // What is left would stand in the queue of the next part.
  const overAt = Date.now();
  let left = await dueNow();
  const leftAtEnd = left;
  for (; left > 0 && Date.now() - overAt < 60_000; left = await dueNow()) await pause(500);
  const tidyMs = Date.now() - overAt;
  await Promise.all(readers.map(async ({ stop }) => { await stop(); }));
  const arm: Arm = { name, seconds, pace, use, steps: totals.steps.filter(({ storedAt }) => storedAt <= until), told, failures, totals, cleared, walOfStarts: wal.starts, walOfClearing: wal.clearing, walOfAll, dead };
  const of = (step: Beat["step"]) => totals.beats.filter((beat) => beat.step === step);
  const took = (step: Beat["step"]) => of(step).map(({ beganAt: from, endedAt }) => endedAt - from);
  tell(`${name}, ${String(seconds)} s: cleared ${String(cleared)} instances by the count of the database, ${(cleared / seconds).toFixed(1)} a second, by ${String(new Set(totals.beats.map(({ worker }) => worker)).size)} Workers in turns`);
  tell(`${name}: a clearing transaction ${shown(took("clear"))}, its rows: half under ${String(share(of("clear").map(({ rows }) => rows), 0.5))}, most ${String(share(of("clear").map(({ rows }) => rows), 1))}; a deciding one ${shown(took("decide"))}`);
  tell(`${name}: written ${String(totals.written)} instances; recording a start in one list ${shown(totals.startMs)}; a start was in both lists after its moment ${shown(totals.lateMs)}`);
  tell(`${name}: the question whether the instance was deleted, before each of the two records of a start ${shown(totals.askedMs)}`);
  tell(`${name}: held back by now: ${await heldBack()}`);
  tell(`${name}: told ${String(told)} steps, ${String(pace)} a second; ${String(arm.steps.length)} were stored in the part; from told to stored ${shown(arm.steps.map(whole))}`);
  tell(`${name}: of that waiting in the queue ${shown(arm.steps.map(queued))}; from taken to stored ${shown(arm.steps.map(taken))}; that without waiting for a processor ${shown(arm.steps.map(own))}`);
  tell(`${name}: waiting for a processor for sure ${shown(arm.steps.map(({ waitedMs }) => waitedMs))}, and beside a statement at most ${shown(arm.steps.map(({ besideMs }) => besideMs))} more; not known of ${String(arm.steps.filter(({ isWaitKnown }) => !isWaitKnown).length)} steps`);
  tell(`${name}: the Workers read ${String(totals.others)} times what was not told in this part and gave ${String(totals.givenBack)} readings back; at the end ${String(leftAtEnd)} instances were still to be read, ${String(left)} after ${(tidyMs / 1_000).toFixed(0)} s more`);
  tell(`${name}: of ${String(use.processors)} processors ${(100 * use.share).toFixed(0)} % were used, which is ${(use.share * use.processors).toFixed(2)}, and ${(100 * use.steal).toFixed(1)} % were taken from the computer; in parts of one processor: ${use.programs.filter(([, used]) => used >= 0.005).map(([program, used]) => `${program} ${used.toFixed(2)}`).toString()}`);
  tell(`${name}: write-ahead log ${mb(arm.walOfAll)} in all, ${mb(arm.walOfStarts)} of the new instances, ${mb(arm.walOfClearing)} of deciding and clearing${cleared === 0 ? "" : `, ${(arm.walOfClearing / cleared / 1_024).toFixed(1)} KB for a cleared instance`}`);
  for (const { atSecond, tables: seen } of dead) {
    tell(`${name}, dead rows after ${String(atSecond)} s in the tables with more than 10,000 rows: ${seen.filter(({ live, dead: rows }) => live > 10_000 && rows > 0).toSorted((one, other) => deadShare(other) - deadShare(one)).slice(0, 8).map(({ table, live, dead: rows, vacuums }) => `${table} ${deadShare({ live, dead: rows }).toFixed(2)} % of ${String(live + rows)}, cleaned ${String(vacuums)} times`).toString() || "none"}`);
  }
  for (const [failure, times] of [...arm.failures, ...totals.failures]) tell(`${name}: FAILED ${String(times)} times: ${failure}`);
  return arm;
}

/** Holds the count of deleted instances as soon as nobody has it, and lets go 1.5 seconds after a clearing transaction began to wait for it. */
async function lockOut(): Promise<number> {
  const from = Date.now();
  await patient.transaction(async (session) => {
    await session.query({ text: "LOCK TABLE bpmn_platform.operate_deleted_instances IN SHARE MODE" });
    for (const until = Date.now() + 20_000; Date.now() < until; await pause(20)) {
      const { rows: [waiting] } = await session.query({ text: "SELECT count(*)::integer AS waiting FROM pg_locks WHERE relation = 'bpmn_platform.operate_deleted_instances'::regclass AND NOT granted" });
      if (Number(waiting!.waiting) > 0) break;
    }
    await pause(1_500);
  });
  return from;
}

/** What goes wrong in an installation, one thing after the other, while two Workers clear. */
const [firstAfterMs, locks, betweenMs] = isRehearsal ? [2_000, 2, 3_000] as const : [10_000, 6, 6_000] as const;
const faults: During = async (workers, totals, start) => {
  const nextBy = async (name: string, after: number): Promise<number> => {
    for (const until = Date.now() + 90_000; Date.now() < until; await pause(200)) {
      const beat = totals.beats.find(({ worker, step, beganAt, instances }) => worker === name && step === "clear" && beganAt > after && instances > 0);
      if (beat !== undefined) return beat.beganAt - after;
    }
    return Infinity;
  };
  await pause(firstAfterMs);
  const firstLock = Date.now();
  for (let each = 0; each < locks; each += 1) {
    await lockOut();
    await pause(betweenMs);
  }
  const during = totals.beats.filter(({ beganAt }) => beganAt >= firstLock);
  const gaps = gapsOf(during);
  const slow = during.filter(({ step, beganAt, endedAt }) => step === "clear" && endedAt - beganAt > 1_400).length;
  bar("a clearing transaction that a lock of 1.5 seconds holds up is followed by a pause at least as long as it took", slow >= locks - 1 && gaps.every(({ gap, took }) => gap >= took - 50), `${String(slow)} of ${String(locks)} locks held one up; the shortest pause was ${Math.min(...gaps.map(({ gap, took }) => gap / Math.max(1, took))).toFixed(2)} times as long as what was before it, the longest ${String(Math.max(...gaps.map(({ gap }) => gap)))} ms`);

  const [one, two] = workers as readonly [Running, Running];
  const gone = new Promise<void>((resolve) => { one.child.once("exit", () => { resolve(); }); });
  one.child.send("end yourself");
  await Promise.race([gone, pause(90_000)]);
  const diedAt = totals.insides.at(-1);
  assert.ok(diedAt !== undefined, "the Worker never ended itself");
  const taken = await nextBy(two.name, diedAt);
  bar("a Worker that ends in the middle of a clearing transaction is followed by the other within 45 seconds", taken <= 45_000, `${(taken / 1_000).toFixed(1)} s`);

  const three = await start();
  await pause(5_000);
  two.child.send("halt");
  for (const until = Date.now() + 90_000; totals.halts.length === 0 && Date.now() < until;) await pause(100);
  const halt = totals.halts.at(-1);
  assert.ok(halt !== undefined, "the Worker never halted");
  const byOther = await nextBy(three.name, halt.at);
  await pause(Math.max(0, halt.at + 50_000 - Date.now()));
  two.child.kill("SIGCONT");
  await pause(20_000);
  const ofTwo = totals.beats.filter(({ worker, beganAt }) => worker === two.name && beganAt > halt.at);
  bar("a Worker that was halted for longer than its lease writes nothing more in that turn, and the other goes on within 45 seconds", ofTwo.every(({ turn }) => turn > halt.turn) && byOther <= 45_000, `${String(ofTwo.filter(({ turn }) => turn <= halt.turn).length)} transactions in the old turn, ${String(ofTwo.filter(({ turn }) => turn > halt.turn).length)} in later ones of its own; the other began after ${(byOther / 1_000).toFixed(1)} s`);
};

/** One lock after the other, as in a database in trouble, so that nearly every turn has a single slow transaction and its pause lies between two turns. */
const manyLocks: During = async (_workers, totals) => {
  const from = Date.now();
  let set = 0;
  for (const until = from + 270_000; Date.now() < until; await pause(1_000)) { await lockOut(); set += 1; }
  const during = totals.beats.filter(({ beganAt }) => beganAt >= from);
  const gaps = gapsOf(during);
  const slow = during.filter(({ step, beganAt, endedAt }) => step === "clear" && endedAt - beganAt > 1_400).length;
  bar(`each of ${String(set)} locks of 1.5 seconds, one after the other: the clearing transaction that it holds up is followed by a pause at least as long as it took`, slow >= set - 1 && gaps.every(({ gap, took }) => gap >= took - 50), `${String(slow)} held one up; ${pausesOf(gaps)}`);
};

/** The shortest pauses, and how many were too short, by who made the next transaction. */
function pausesOf(gaps: ReturnType<typeof gapsOf>): string {
  return [false, true].map((isByOther) => {
    const of = gaps.filter((gap) => gap.isByOther === isByOther);
    const short = of.filter(({ gap, took }) => gap < took - 50);
    return `${isByOther ? "the other" : "the same"} Worker followed ${String(of.length)} times, ${String(short.length)} times too soon, the shortest pause ${of.length === 0 ? "none" : Math.min(...of.map(({ gap, took }) => gap / Math.max(1, took))).toFixed(2)} times as long as what was before it${short.slice(0, 5).map(({ gap, took }) => ` (${String(gap)} ms after ${String(took)} ms)`).toString()}`;
  }).toString();
}

/** Only what the two bars need that fell with a million: the pauses, and the large instance. */
async function measureCauses(filled: Readonly<{ bigId: string }>, given: Parameters<typeof runArm>[3]): Promise<boolean> {
  const lengths = { warm: 60, faults: 330, locks: 300, big: 720 };
  const needed = Object.values(lengths).reduce((all, one) => all + one, 0) + 600;
  assert.ok(endsAt - Date.now() > needed * 1_000, `NOTHING WAS MEASURED: the arms need ${String(needed)} s and ${((endsAt - Date.now()) / 1_000).toFixed(0)} s are left`);
  await step("decide on the stock", async () => { await decideStock(Math.ceil((lengths.faults + lengths.locks + lengths.big) * 55 / 1_000) * 1_000 + 3_000); });
  await step("clean up after that", cleanUp);
  await step("the part that warms up", async () => await runArm("warming up, counts for nothing", lengths.warm, lowerPace, given, 0));
  await step("let the stock come due", letThemComeDue);
  const arms = [
    await step("the part with faults", async () => await runArm("with faults", lengths.faults, lowerPace, given, 2, faults)),
    await step("the part with one lock after the other", async () => await runArm("with one lock after the other", lengths.locks, lowerPace, given, 2, manyLocks)),
  ];
  await step("let the large instance come due", async () => { await letBigComeDue(filled.bigId); });
  const key = Buffer.from(filled.bigId);
  let isOver = false;
  const watching = (async () => {
    for (const from = Date.now(); !isOver; await pause(30_000)) {
      const left = await Promise.all([["audit_work_events", "hosting_process_instance_id"], ["operate_execution_publication_records", "process_instance_id"], ["operate_execution_publication_batches", "process_instance_id"], ["operate_flow_node_occurrences", "hosting_process_instance_id"], ["operate_flow_node_occurrence_batches", "process_instance_id"]]
        .map(async ([table, column]) => `${table!} ${String(await value(`SELECT count(*) FROM bpmn_platform.${table!} WHERE ${column!} = $1`, [key]))}`));
      tell(`the large instance after ${((Date.now() - from) / 1_000).toFixed(0)} s still has: ${left.toString()}`);
    }
  })();
  const big = await step("the part with a large instance", async () => await runArm("with a large instance", lengths.big, lowerPace, given, 2));
  isOver = true;
  await watching;
  const bigLeft = await value("SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1", [key]);
  if (big !== undefined) {
    const longest = share(big.totals.beats.filter(({ step: done }) => done === "clear").map(({ beganAt, endedAt }) => endedAt - beganAt), 1);
    bar(`an instance with ${String(bigRecords)} records, as many steps and ${String(bigEntries)} entries of the action history goes in parts, and the others beside it go at 40 a second or more`, bigLeft === 0 && big.cleared / big.seconds >= 40 && big.totals.failures.size === 0,
      `${bigLeft === 0 ? "it is gone" : "it is NOT gone"}, ${(big.cleared / big.seconds).toFixed(1)} a second, the longest clearing transaction ${longest.toFixed(0)} ms`);
  }
  for (const arm of [...arms, big]) {
    if (arm === undefined) continue;
    bar(`${arm.name}: no two transactions overlap`, overlaps(arm.totals.beats) === 0, `${String(overlaps(arm.totals.beats))} of ${String(arm.totals.beats.length)}`);
    tell(`${arm.name}: the pauses between all transactions: ${pausesOf(gapsOf(arm.totals.beats))}`);
  }
  const lost = await value("SELECT work_records + operate_records FROM bpmn_platform.lost_instance_records");
  bar("nothing that was cleared is counted as lost", lost === 0, String(lost));
  return failed.length === 0 && arms.every((arm) => arm !== undefined && arm.cleared > 0) && big !== undefined && big.cleared > 0;
}

// ---- The verdicts

/** For each transaction of clearing what it took, with the decision behind it, and the pause until the next one, whichever Worker made it. */
function gapsOf(beats: readonly Beat[]): readonly Readonly<{ took: number; gap: number; isByOther: boolean }>[] {
  const sorted = beats.toSorted((left, right) => left.beganAt - right.beganAt);
  const found: { took: number; gap: number; isByOther: boolean }[] = [];
  for (let index = 0; index < sorted.length;) {
    const from = sorted[index]!;
    let last = index;
    while (sorted[last + 1]?.step === "decide") last += 1;
    const next = sorted[last + 1];
    if (next !== undefined && from.step === "clear") found.push({ took: sorted[last]!.endedAt - from.beganAt, gap: next.beganAt - sorted[last]!.endedAt, isByOther: next.worker !== from.worker });
    index = last + 1;
  }
  return found;
}
const overlaps = (beats: readonly Beat[]): number => beats.toSorted((left, right) => left.beganAt - right.beganAt).filter((beat, index, sorted) => index > 0 && beat.beganAt < sorted[index - 1]!.endedAt).length;

const p95 = (times: readonly number[]) => share(times, 0.95);
/**
 * How long a step takes to be stored with the clearing and without it, all with the same pace. What is without it is the mean of a part before the clearing and one after
 * it, since the time can also grow with the trial itself. Where these two differ by more than the bar allows, it cannot be judged.
 */
function judgeSteps(before: Arm, after: Arm, both: Arm): void {
  const allowed = (ms: number) => Math.max(ms * 1.5, ms + 250);
  const compare = (of: (step: StoredStep) => number) => {
    const [first, last, now] = [p95(before.steps.map(of)), p95(after.steps.map(of)), p95(both.steps.map(of))];
    const mean = (first + last) / 2;
    const isSteady = Math.max(first, last) <= allowed(Math.min(first, last));
    return {
      holds: isSteady ? now <= allowed(mean) && both.steps.length >= both.told * 0.97 : null,
      figures: `${first.toFixed(0)} ms before the clearing and ${last.toFixed(0)} ms after it, in the mean ${mean.toFixed(0)} ms, ${now.toFixed(0)} ms with it, ${String(both.steps.length)} of ${String(both.told)} stored${isSteady ? "" : "; the two parts without clearing differ by more than the bar allows"}`,
    };
  };
  const at = `at ${String(both.pace)} steps a second`;
  const [old, without] = [compare(whole), compare(own)];
  const busy = Math.max(busyOf(before.use), busyOf(after.use));
  bar(`${at}: a step is stored: 95 % within 1.5 times or 250 ms more`, old.holds, `${old.figures}; without clearing the processors were used to ${(100 * busy).toFixed(0)} %${busy > fullFrom ? ". A FULL COMPUTER ALREADY WITHOUT CLEARING: this is the time of so many processors that had more to do, and not of the clearing alone" : ""}`);
  const all = [before, after, both].flatMap(({ steps: seen }) => seen);
  const unknown = all.filter(({ isWaitKnown }) => !isWaitKnown).length;
  bar(`${at}: from taken to stored, without waiting for a processor: 95 % within 1.5 times or 250 ms more`, unknown > all.length / 100 ? null : without.holds, `${without.figures}; how long it waited is not known of ${String(unknown)} steps`);
  const grown = new Map(both.use.programs);
  for (const { use } of [before, after]) for (const [name, used] of use.programs) grown.set(name, (grown.get(name) ?? 0) - used / 2);
  const cost = (both.use.share - (before.use.share + after.use.share) / 2) * both.use.processors;
  tell(`${at}, no bar: the clearing costs ${cost.toFixed(2)} of ${String(both.use.processors)} processors in all; most of it: ${[...grown].toSorted(([, one], [, other]) => other - one).slice(0, 6).map(([name, more]) => `${name} ${more.toFixed(2)} more`).toString()}`);
  const cleaning = ({ use }: Arm) => use.programs.filter(([name]) => name.includes("autovacuum")).reduce((sum, [, used]) => sum + used, 0).toFixed(3);
  tell(`${at}, no bar: PostgreSQL's cleaning by itself used ${cleaning(before)} of a processor before the clearing, ${cleaning(both)} with it and ${cleaning(after)} after it`);
}

function judge(alone: Arm, both: Arm): void {
  const rate = both.cleared / both.seconds;
  bar("two Workers together clear 45 to 50 instances a second", rate >= 45 && rate <= 50.5, `${rate.toFixed(1)} a second`);
  bar("no two transactions of deciding or clearing overlap", overlaps(both.totals.beats) === 0 && both.totals.beats.length > 0, `${String(overlaps(both.totals.beats))} of ${String(both.totals.beats.length)}`);
  const most = (after: number, until: number) => {
    const found = new Map<string, number>();
    for (const { atSecond, tables: seen } of both.dead) if (atSecond > after && atSecond <= until) for (const each of seen) if (each.live > 10_000) found.set(each.table, Math.max(found.get(each.table) ?? 0, deadShare(each)));
    return found;
  };
  const [all, before, last] = [most(0, both.seconds + 60), most(both.seconds / 3, both.seconds * 2 / 3), most(both.seconds * 2 / 3, both.seconds + 60)];
  const worst = [...all].toSorted(([, left], [, right]) => right - left);
  const grown = [...last].filter(([table, part]) => part > (before.get(table) ?? 0) + 0.5);
  bar("at most 5 % dead rows in every large table, and no more in the last third than in the one before plus 0.5 points", worst.length > 0 && worst[0]![1] <= 5 && grown.length === 0,
    `most: ${worst.slice(0, 5).map(([table, part]) => `${table} ${part.toFixed(2)} %`).toString()}; grown: ${grown.map(([table, part]) => `${table} ${(before.get(table) ?? 0).toFixed(2)} to ${part.toFixed(2)} %`).toString() || "none"}`);
  // PostgreSQL looks for what to clean up once in a minute, so a table has at least the dead rows of that minute before each cleaning, whatever the share from which it cleans.
  const inMinute = (arm: Arm, table: string): number => {
    const seen = arm.dead.map(({ atSecond, tables: found }) => ({ atSecond, ...found.find((each) => each.table === table) ?? { live: 0, dead: 0, vacuums: 0 } }));
    const rises = seen.flatMap((now, index) => {
      const earlier = seen[index - 1];
      return earlier === undefined || earlier.vacuums !== now.vacuums || now.atSecond - earlier.atSecond < 20 ? [] : [100 * (now.dead - earlier.dead) / (now.atSecond - earlier.atSecond) * 60 / Math.max(1, now.live)];
    });
    return rises.length === 0 ? NaN : share(rises, 0.5);
  };
  for (const [table, part] of worst.filter(([, most]) => most > 5)) {
    const [without, now] = [inMinute(alone, table), inMinute(both, table)];
    tell(`dead rows, no bar: ${table} had at most ${part.toFixed(2)} %; in a minute ${now.toFixed(2)} % of its rows die, without clearing ${without.toFixed(2)} %${now > 5 ? ": 5 % CANNOT HOLD HERE, as PostgreSQL looks once in a minute" : ": 5 % can hold here"}`);
  }
  const [start, startNow] = [p95(alone.totals.startMs), p95(both.totals.startMs)];
  bar("a start is recorded: 95 % within twice or 50 ms more, and all 300 a minute are written", startNow <= Math.max(start * 2, start + 50) && both.totals.written >= both.seconds * 5 * 0.99, `${start.toFixed(1)} ms without clearing, ${startNow.toFixed(1)} ms with it, longest ${share(both.totals.startMs, 1).toFixed(0)} ms; ${String(both.totals.written)} written`);
  bar("nothing fails", both.failures.size === 0 && both.totals.failures.size === 0, `${String([...both.failures.values(), ...both.totals.failures.values()].reduce((sum, times) => sum + times, 0))} failures`);
  const extraWal = both.walOfAll / both.seconds - alone.walOfAll / alone.seconds;
  tell(`write-ahead log, no bar: ${(extraWal / 1_048_576).toFixed(2)} MB a second more than without clearing, ${(extraWal / rate / 1_024).toFixed(1)} KB for a cleared instance with everything that follows from it`);
}

let isWhole = false;
/** As long as PostgreSQL gets after all parts to clean up by itself, in every size. */
const laterMs = 180_000;
try {
  const samples = (await step("read the sample", readSamples))!;
  await tellOfRows("straight, two tasks", samples.straight.id);
  await tellOfRows("with one rework, three tasks", samples.rework.id);
  const filled = await step("fill", async () => await fill(samples));
  if (filled === undefined) throw new Error("without the fill there is nothing to go on with");
  bar(`filled: ${String(wanted)} ended instances`, filled.ended === wanted, String(filled.ended));
  if (kind === "migrate") {
    await step("time the migration", async () => { await timeMigration(patient, target, wanted, tell); });
    isWhole = true;
  } else if (isCauses) {
    await confirm(filled, samples.rework.id);
    isWhole = await measureCauses(filled, { ...filled, id: samples.rework.id });
  } else {
    await confirm(filled, samples.rework.id);
    const given = { ...filled, id: samples.rework.id };
    const lengths = isRehearsal ? { warm: 5, alone: 10, halfAlone: 10, both: 20, halfBoth: 10, faults: 150, big: 45 }
      : isTry ? { warm: 30, alone: 60, halfAlone: 60, both: 180, halfBoth: 60, faults: 330, big: 150 } : { warm: 180, alone: 300, halfAlone: 300, both: 1_800, halfBoth: 600, faults: 420, big: 720 };
    // Beside the parts themselves: deciding, cleaning up, what each part has left at its end, comparing, and the three minutes at the end.
    const needed = Object.values(lengths).reduce((all, one) => all + one, 0) + lengths.alone + lengths.halfAlone + laterMs / 1_000 + (isRehearsal ? 240 : isTry ? 900 : 2_400);
    assert.ok(endsAt - Date.now() > needed * 1_000, `NOTHING WAS MEASURED: the arms need ${String(needed)} s and ${((endsAt - Date.now()) / 1_000).toFixed(0)} s are left`);
    const armsBegan = await product.databaseClockEpochMs();
    // Everything that can be cleared in the four parts, and a tenth more.
    await step("decide on the stock", async () => { await decideStock(isRehearsal ? 700 : Math.ceil((lengths.both + lengths.halfBoth + lengths.faults + lengths.big) * 55 / 1_000) * 1_000 + 3_000); });
    await step("clean up after that", cleanUp);
    const warm = await step("the part that warms up", async () => await runArm("warming up, counts for nothing", lengths.warm, fullPace, given, 0));
    const alone = await step("the part without clearing", async () => await runArm("nothing cleared", lengths.alone, fullPace, given, 0));
    const halfAlone = await step("the part without clearing at the lower pace", async () => await runArm("nothing cleared, fewer steps", lengths.halfAlone, lowerPace, given, 0));
    for (const arm of [alone, halfAlone]) if (arm !== undefined && arm.steps.length < arm.told * 0.97) tell(`THE MACHINE IS TOO SLOW for ${String(arm.pace)} readings a second: without any clearing ${String(arm.steps.length)} of ${String(arm.told)} were stored`);
    await step("let the stock come due", letThemComeDue);
    const both = await step("the part with two Workers", async () => await runArm("two Workers", lengths.both, fullPace, given, 2));
    if (alone !== undefined && both !== undefined) await step("judge", async () => { judge(alone, both); });
    const halfBoth = await step("the part with two Workers at the lower pace", async () => await runArm("two Workers, fewer steps", lengths.halfBoth, lowerPace, given, 2));
    const broken = await step("the part with faults", async () => await runArm("with faults", lengths.faults, fullPace, given, 2, faults));
    if (broken !== undefined) bar("with all faults no two transactions overlap", overlaps(broken.totals.beats) === 0, `${String(overlaps(broken.totals.beats))} of ${String(broken.totals.beats.length)}`);
    await step("let the large instance come due", async () => { await letBigComeDue(filled.bigId); });
    const big = await step("the part with a large instance", async () => await runArm("with a large instance", lengths.big, fullPace, given, 2));
    const bigLeft = await value("SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1", [Buffer.from(filled.bigId)]);
    if (big !== undefined) {
      const longest = share(big.totals.beats.filter(({ step: done }) => done === "clear").map(({ beganAt, endedAt }) => endedAt - beganAt), 1);
      bar(`an instance with ${String(bigRecords)} records, as many steps and ${String(bigEntries)} entries of the action history goes in parts, and the others beside it go at 40 a second or more`, bigLeft === 0 && big.cleared / big.seconds >= 40 && big.totals.failures.size === 0,
        `${bigLeft === 0 ? "it is gone" : "it is NOT gone"}, ${(big.cleared / big.seconds).toFixed(1)} a second, the longest clearing transaction ${longest.toFixed(0)} ms`);
    }
    const halfAfter = await step("the last part without clearing at the lower pace", async () => await runArm("nothing cleared any more, fewer steps", lengths.halfAlone, lowerPace, given, 0));
    const after = await step("the last part without clearing", async () => await runArm("nothing cleared any more", lengths.alone, fullPace, given, 0));
    if (alone !== undefined && after !== undefined && both !== undefined) await step("judge the steps", async () => {
      judgeSteps(alone, after, both);
      tell(`a start is recorded, no bar: 95 % within ${p95(alone.totals.startMs).toFixed(1)} ms before the clearing, ${p95(both.totals.startMs).toFixed(1)} ms with it and ${p95(after.totals.startMs).toFixed(1)} ms after it`);
    });
    if (halfAlone !== undefined && halfAfter !== undefined && halfBoth !== undefined) await step("judge the steps at the lower pace", async () => { judgeSteps(halfAlone, halfAfter, halfBoth); });
    const arms = [warm, alone, halfAlone, both, halfBoth, broken, big, halfAfter, after].filter((arm) => arm !== undefined);
    const compared = await step("compare every table with what has to be there", async () => await compareAll(filled, armsBegan, arms.reduce((all, { totals }) => all + totals.written, 0)));

    // What was cleared has to be told as deleted and not as lost, nothing may be half cleared, and every entry needs its mark.
    const gone = await clearedSoFar();
    const withoutRegistration = `FROM bpmn_platform.${noteTable} AS note WHERE note.state = 'deleted' AND NOT EXISTS (SELECT 1 FROM bpmn_platform.operate_process_instances AS stored WHERE stored.process_instance_id = note.process_instance_id)`;
    const noted = await value(`SELECT count(*) ${withoutRegistration} AND direct_start_command IS NULL AND direct_intent_json IS NULL AND starter_kind IS NULL AND started_by IS NULL`);
    const marks = await value("SELECT COALESCE(sum(bit_count(deleted)), 0) FROM bpmn_platform.action_history_marks");
    const entriesEach = filled.template.tables.filter(({ name }) => name.startsWith("audit_")).reduce((all, { rows }) => all + rows, 0);
    // Those that a Message keeps have lost theirs, too, and the large one and those that are half cleared what is no longer there of their own.
    const [begun, leftOfBegun] = [await value("SELECT count(*) FROM bpmn_trial.after WHERE class = 'begun'"), (await Promise.all(["audit_work_events", "audit_incident_events"].map(async (table) =>
      await value(`SELECT count(*) FROM bpmn_platform.${table} AS entry JOIN bpmn_trial.after AS own ON own.id = entry.hosting_process_instance_id WHERE own.class = 'begun'`)))).reduce((all, rows) => all + rows, 0)];
    const entries = (gone - (bigLeft === 0 ? 1 : 0) + (compared?.kept ?? 0) + begun) * entriesEach - leftOfBegun + filled.entriesOfBig - await entriesOf(filled.bigId);
    const lost = await Promise.all(lists.map(async (list) => (await list.read()).lost));
    const isBooked = gone > 0 && noted === gone && marks === entries && compared?.isRight === true && lost.every((count) => count === 0);
    bar("what was cleared is counted once and never as lost, and every entry has its mark", isBooked,
      `${String(gone)} instances cleared, ${String(noted)} empty notes without a registration, ${String(marks)} marks for ${String(entries)} entries that went, ${String(begun)} half cleared with ${String(leftOfBegun)} entries left, ${lost.toString()} lost, held back: ${await heldBack()}`);
    tell(`the marks take ${mb(await value("SELECT pg_total_relation_size('bpmn_platform.action_history_marks')"))} for ${String(marks)} entries`);
    await pause(laterMs);
    tell(`${String(laterMs / 60_000)} minutes later the dead rows are: ${(await deadRows()).filter(({ dead }) => dead > 0).slice(0, 8).map(({ table, live, dead, vacuums }) => `${table} ${String(dead)} beside ${String(live)}, vacuumed ${String(vacuums)} times`).toString() || "none"}`);
    // The small one lets the large one begin only if that would measure something.
    const failures = arms.filter((arm) => arm !== broken).flatMap((arm) => [...arm.failures.values(), ...arm.totals.failures.values()]).reduce((all, times) => all + times, 0);
    const waits = arms.filter((arm) => arm.steps.filter(({ isWaitKnown }) => !isWaitKnown).length > arm.steps.length / 100).length;
    isWhole = isBooked && failed.length === 0 && arms.length === 9 && arms.every((arm) => arm.steps.length > 0) && waits === 0 && both!.cleared > 0 && halfBoth!.cleared > 0 && both!.totals.written > 0 && both!.walOfClearing > 0 && broken!.totals.halts.length > 0 && (!isTry || failures <= 20);
    if (!isWhole) tell(`not taken for whole: the books ${isBooked ? "agree" : "DO NOT AGREE"}, ${String(failures)} failures, ${String(broken?.totals.halts.length ?? 0)} halts, ${String(arms.length)} of 9 parts, in ${String(waits)} of them nobody knows how long the steps waited for a processor`);
  }
} catch (error) {
  tell(`NOT MEASURED TO THE END: ${String(error instanceof Error ? error.stack : error).slice(0, 1_500)}`);
} finally {
  for (const child of children) child.kill("SIGKILL");
  tell(failed.length === 0 ? `all ${String(stepsDone)} steps were done` : `${String(failed.length)} of ${String(stepsDone)} STEPS FAILED: ${failed.toString()}`);
  tell(`the whole took ${((Date.now() - began) / 60_000).toFixed(1)} minutes`);
}
process.exit(isWhole ? 0 : 1);
