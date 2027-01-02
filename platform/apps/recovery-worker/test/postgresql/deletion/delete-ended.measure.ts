/**
 * Clears ended instances beside 300 new ones a minute (`.github/deletion-trial.md` has the question, the parts and the bars).
 * usage: node delete-ended.measure.ts <try|large> <sample database> <ended> <open> <Workers> <seconds of the whole>. A result begins with READING, a verdict with BAR.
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
import { openLists } from "../../support/open-lists.ts";
import { copyInstance, explain, tablesOfOne } from "../../support/statement-plans.ts";
import type { PlanNode } from "../../support/statement-plans.ts";
import type { Report, Role } from "./delete-ended.role.ts";
import { clear, copySql, decide, designSql, noteTable, nowSql, tables, takeTemplate } from "./rows.ts";
import type { Template } from "./rows.ts";

const [kind, sampleName, endedText, openText, workersText, secondsText] = process.argv.slice(2);
const [wanted, open, workers] = [Number(endedText), Number(openText), Number(workersText)];
assert.ok((kind === "try" || kind === "large") && /^[a-z_]+$/u.test(sampleName ?? "") && wanted % 1_000 === 0 && wanted > 0 && open >= 100 && (workers === 1 || workers === 2));
const isTry = kind === "try";
const began = Date.now();
const endsAt = began + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
const at = (database: string) => Object.assign(new URL(baseUrl), { pathname: `/${database}` }).toString();
const targetName = `${sampleName!}_${String(workers)}`;
const target = at(targetName);

const label = `${kind} ${String(workers)} Worker${workers === 1 ? "" : "s"}`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => { console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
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
await admin.query({ text: `CREATE DATABASE ${targetName} TEMPLATE ${sampleName!}` });
/** The product ends a statement after 5 seconds. Filling in and building the indexes takes longer. */
const patient = connect(target, "deletion-patient", 6, 7_200_000);
/** What the servers and the recovery Worker ask with, under the limits of the product. */
const product = connect(target, "deletion-product", 16, 5_000);
const value = async (text: string, values: readonly unknown[] = []): Promise<number> => Number(Object.values((await patient.query({ text, values })).rows[0] ?? {})[0]);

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

async function fill({ straight, rework }: Samples): Promise<Readonly<{ template: Template; ended: number; processId: string; version: number }>> {
  await settings(designSql);
  const template = await takeTemplate(patient, rework.id, rework.startId);
  for (const { id } of [straight, rework]) p.engine.states.set(id, "closed");
  await p.start("open-0");
  await p.turn();
  assert.equal(await p.look(), null);
  await p.turn();
  assert.deepEqual(await p.turn(), [], "THE FILL IS WRONG, nothing was measured: the instance that is copied has to be at rest");
  const { rows: [definition] } = await patient.query({ text: "SELECT convert_from(process_id, 'UTF8') AS process_id, definition_version::int AS version FROM bpmn_platform.operate_process_instances WHERE process_instance_id = $1", values: [Buffer.from(rework.id)] });
  const [processId, version] = [String(definition!.process_id), Number(definition!.version)];
  await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(patient, "open-0", first, last); });
  const registered = await value("SELECT max(population_ordinal) FROM bpmn_platform.operate_process_instances");

  const entries = (name: string) => template.tables.find((each) => each.name === name)?.rows ?? 0;
  const heads = { work: await value("SELECT head FROM bpmn_platform.work_audit_source_head"), incident: await value("SELECT head FROM bpmn_platform.operate_incident_action_audit_source_head") };
  /** An entry's number lies among those of the other instances of its portion. */
  const ordinalAfter = (head: number, each: number) => `${String(head)} + ($1::bigint - 1) * ${String(each)} + (stored.trial_seq - 1) * ($2::bigint - $1::bigint + 1) + (fresh.number - $1::bigint) + 1`;
  const own: Readonly<Record<string, Readonly<Record<string, string>>>> = {
    operate_process_instances: {
      ordinal: "1000000000 + fresh.number", population_ordinal: `${String(registered)} + fresh.number`,
      // Ended two days ago and before, 300 a minute, the oldest with the lowest number.
      ended_at_epoch_ms: `${nowSql} - 172800000 - (${String(wanted)} - fresh.number) * 200`,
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
  await patient.withDedicatedSession(async (session) => {
    await session.query({ text: "SET maintenance_work_mem = '1GB'" });
    for (const { text } of kept) await session.query({ text });
    await session.query({ text: "RESET maintenance_work_mem" });
  });
  const total = registered + ended;
  for (const [control, head] of [["operate_incident_snapshot_control", "population_head"], ["work_snapshot_control", "population_head"]] as const) await patient.query({ text: `UPDATE bpmn_platform.${control} SET ${head} = $1`, values: [total] });
  for (const [head, last] of [
    ["work_audit_source_head", heads.work + entries("work_audit_outbox") * ended], ["audit_work_sink_head", heads.work + entries("audit_work_events") * ended],
    ["operate_incident_action_audit_source_head", heads.incident + entries("operate_incident_action_audit_outbox") * ended], ["audit_incident_sink_head", heads.incident + entries("audit_incident_events") * ended],
  ] as const) await patient.query({ text: `UPDATE bpmn_platform.${head} SET head = $1`, values: [last] });
  await settings("SELECT setval(pg_get_serial_sequence('bpmn_platform.operate_process_instances', 'ordinal'), 2000000000)");
  await settings("ALTER SYSTEM RESET ALL");
  await settings("SELECT pg_reload_conf()");
  for (const name of new Set([...tables.map((each) => each.name), ...tablesOfOne])) await settings(`VACUUM (ANALYZE) bpmn_platform.${name}`);
  await settings("CHECKPOINT");
  tell(`indexes, statistics and a checkpoint took ${((Date.now() - building) / 60_000).toFixed(1)} minutes; the database has ${mb(await value("SELECT pg_database_size(current_database())"))}, ${mb(freeBytes())} are free`);
  return { template, ended, processId, version };
}

/** Counts what was filled: every table by itself, and the lists and the deciding statement by the program under test. */
async function confirm({ template, ended, processId, version }: Awaited<ReturnType<typeof fill>>): Promise<number> {
  const wrong = "THE FILL IS WRONG, nothing was measured";
  for (const { name, rows } of template.tables) {
    const { key } = tables.find((each) => each.name === name)!;
    // The two samples and the open instances have rows of their own.
    const others = await value(`SELECT count(*) FROM bpmn_platform.${name} WHERE convert_from(${key}, 'UTF8') LIKE 'open-%' OR convert_from(${key}, 'UTF8') IN (SELECT process_instance_id FROM bpmn_trial.samples)`);
    assert.equal(await value(`SELECT count(*) FROM bpmn_platform.${name}`) - others, rows * ended, `${wrong}: ${name}`);
  }
  assert.equal(await value("SELECT count(*) FROM bpmn_platform.open_instances"), open, `${wrong}: open instances`);
  await keepLook();
  for (const list of lists) {
    const { told, lost } = await list.read();
    assert.ok(told.length > 0 && lost === 0, `${wrong}: the list ${list.name} tells ${String(told.length)} and lacks ${String(lost)} records`);
  }
  assert.equal(await value(`SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE process_id = $1 AND definition_version = $2 AND observation = 'closed' AND ended_at_epoch_ms <= ${nowSql} - 86400000`, [Buffer.from(processId), version]), ended, `${wrong}: due instances`);
  const plan = await explain(product, "ANALYZE", { text: "SELECT process_instance_id FROM bpmn_platform.operate_process_instances WHERE process_id = $1 AND definition_version = $2 AND observation = 'closed' AND ended_at_epoch_ms <= $3 ORDER BY ended_at_epoch_ms LIMIT 50", values: [Buffer.from(processId), version, Date.now()] }, "SELECT 1");
  const indexOf = (node: PlanNode): readonly string[] => [...(node["Index Name"] === undefined ? [] : [node["Index Name"]]), ...(node.Plans ?? []).flatMap(indexOf)];
  assert.deepEqual(indexOf(plan.Plan), ["operate_process_instances_ended_idx"], `${wrong}: the oldest are not found by their index`);
  // One instance goes before anything is measured, and nothing of it may be left but its note.
  assert.equal(await product.transaction(async (session) => await decide(session, processId, version, 1)), 1, `${wrong}: nothing can be decided`);
  const { rows: [first] } = await product.query({ text: "SELECT process_instance_id AS id FROM bpmn_platform.operate_process_instances WHERE observation = 'deleted'" });
  const cleared = await product.transaction(async (session) => await clear(session, 1));
  const rowsEach = template.tables.reduce((all, { name, rows }) => all + (name === noteTable ? 0 : rows), 0);
  assert.deepEqual([cleared.instances, cleared.rows], [1, rowsEach], `${wrong}: one instance has not the rows of its template`);
  for (const { name, key } of tables) {
    if (name !== noteTable) assert.equal(await value(`SELECT count(*) FROM bpmn_platform.${name} WHERE ${key} = $1`, [first!.id]), 0, `${wrong}: rows are left in ${name}`);
  }
  tell(`filled and counted by the program under test: ${String(ended)} ended with ${String(rowsEach)} rows each and a note, ${String(open)} open, no record lost; one was cleared whole as a test`);
  return rowsEach;
}

// ---- The arms

type Totals = { instances: number; rows: number; entries: number; written: number; ranOut: number; decideMs: number[]; clearMs: number[]; startMs: number[]; lateMs: number[]; failures: Map<string, number> };
const noTotals = (): Totals => ({ instances: 0, rows: 0, entries: 0, written: 0, ranOut: 0, decideMs: [], clearMs: [], startMs: [], lateMs: [], failures: new Map() });
const children = new Set<ChildProcess>();

async function startRole(role: Role, totals: Totals): Promise<() => Promise<void>> {
  const child = fork(fileURLToPath(new URL("delete-ended.role.ts", import.meta.url)), [JSON.stringify(role)]);
  children.add(child);
  let isOver = false;
  const ended = new Promise<void>((resolve) => { child.once("exit", () => { children.delete(child); resolve(); }); });
  await new Promise<void>((resolve, reject) => {
    child.on("message", (report: Report) => {
      for (const key of ["instances", "rows", "entries", "written", "ranOut"] as const) totals[key] += report[key];
      for (const key of ["decideMs", "clearMs", "startMs", "lateMs"] as const) totals[key].push(...report[key]);
      for (const failure of report.failures) totals.failures.set(failure, (totals.failures.get(failure) ?? 0) + 1);
      if (report.isReady === true) resolve();
      if (report.isOver === true) isOver = true;
    });
    child.once("exit", () => { reject(new Error(`${role.name} ended before it began`)); });
  });
  return async () => {
    if (child.connected) child.send("stop");
    await Promise.race([ended, pause(60_000)]);
    if (!isOver) totals.failures.set(`${role.name} did not end by itself`, 1);
    child.kill("SIGKILL");
  };
}

type Arm = Readonly<{ name: string; seconds: number; lists: Readonly<Record<string, number[]>>; recovery: Readonly<Record<string, number[]>>; toldToStoredMs: number[]; told: number; failures: Map<string, number>; totals: Totals; walOfStarts: number; walOfClearing: number; walOfAll: number; dead: readonly Dead[] }>;
type Dead = Readonly<{ table: string; live: number; dead: number; removed: number; vacuums: number }>;

/** The write-ahead log of the sessions that are named so. */
const walOf = async (name: string): Promise<number> => await value("SELECT COALESCE(sum(wal.wal_bytes), 0)::bigint FROM pg_stat_activity AS session, LATERAL pg_stat_get_backend_wal(session.pid) AS wal WHERE session.application_name LIKE $1 || '%'", [name]);

const deadRows = async (): Promise<readonly Dead[]> => (await patient.query({
  text: `SELECT relname::text AS table, n_live_tup::float8 AS live, n_dead_tup::float8 AS dead, n_tup_del::float8 AS removed, autovacuum_count::int AS vacuums FROM pg_stat_user_tables
    WHERE schemaname = 'bpmn_platform' AND relname IN (${[...tables.map(({ name }) => name), "instance_readings", "action_history_marks", "deleted_instances"].map((name) => `'${name}'`).toString()}) ORDER BY n_dead_tup DESC`,
})).rows as unknown as readonly Dead[];

let nextWritten = 0;
let steps = 0;
/** 30 instances a second make a step that is told, read and stored by the product's own code, over an engine that answers at once. */
async function readOn(until: () => boolean, arm: Arm): Promise<number> {
  const toldAt = new Map<string, number>();
  const count = (error: unknown) => { const text = String(error instanceof Error ? error.message : error).slice(0, 200); arm.failures.set(text, (arm.failures.get(text) ?? 0) + 1); };
  let [told, lookedAt] = [0, 0];
  const telling = (async () => {
    for (const from = Date.now(); !until(); await pause(Math.max(1, from + told / 30 * 1_000 - Date.now()))) {
      try {
        if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
        const now = Date.now();
        const listed = Array.from({ length: 15 }, () => {
          const index = steps % open;
          const made = Math.floor(steps / open) + 2;
          steps += 1;
          const processInstanceId = `open-${String(index * 7_919 % open)}`;
          p.engine.stepsMade(processInstanceId, made);
          return { processInstanceId, mark: `run:${String(made)}`, listedAtEpochMs: now };
        });
        for (const { processInstanceId } of listed) toldAt.set(processInstanceId, performance.now());
        told += listed.length;
        await look.writePage(lookBegan, { beganAtEpochMs: now, endedAtEpochMs: now + 1, listed });
      } catch (error) { count(error); }
    }
  })();
  const reading = (async () => {
    while (!until()) {
      try {
        const from = performance.now();
        const keys = [...await p.due()];
        arm.recovery.due!.push(performance.now() - from);
        await Promise.all(Array.from({ length: 8 }, async () => {
          for (let key = keys.pop(); key !== undefined; key = keys.pop()) {
            const id = Buffer.from(key).toString();
            const since = toldAt.get(id);
            await p.store(await p.prepare(key));
            if (since !== undefined && toldAt.get(id) === since) { arm.toldToStoredMs.push(performance.now() - since); toldAt.delete(id); }
          }
        }));
      } catch (error) { count(error); }
      await pause(100);
    }
  })();
  const asking = async (into: Readonly<Record<string, number[]>>, questions: Readonly<Record<string, () => Promise<unknown>>>, everyMs: number) => {
    while (!until()) {
      for (const [name, ask] of Object.entries(questions)) {
        const from = performance.now();
        try { await ask(); into[name]!.push(performance.now() - from); } catch (error) { count(error); }
      }
      await pause(everyMs);
    }
  };
  await Promise.all([
    telling, reading,
    asking(arm.lists, Object.fromEntries(lists.map((list) => [list.name, async () => { const { lost } = await list.read(); if (lost !== 0) throw new Error(`the list ${list.name} says that ${String(lost)} records are lost`); }])), 2_000),
    asking(arm.recovery, { wished: async () => await p.reading.listWished(), histories: async () => await p.reading.listHistories() }, 1_000),
  ]);
  return told;
}

async function runArm(name: string, seconds: number, { processId, version, template, id, rowsEach }: Readonly<{ processId: string; version: number; template: Template; id: string; rowsEach: number }>, clearing: Readonly<{ pace: number | null }> | null): Promise<Arm> {
  const empty: Arm = { name, seconds, lists: { incidents: [], work: [] }, recovery: { due: [], wished: [], histories: [] }, toldToStoredMs: [], told: 0, failures: new Map(), totals: noTotals(), walOfStarts: 0, walOfClearing: 0, walOfAll: 0, dead: [] };
  const first = 10_000_000 + nextWritten;
  nextWritten += seconds * 5 + 10_000;
  const walFrom = await value("SELECT pg_wal_lsn_diff(pg_current_wal_lsn(), '0/0')::bigint");
  const stops = [await startRole({ kind: "write", name: "deletion-write", connectionString: target, template, id, first, perSecond: 5 }, empty.totals)];
  if (clearing !== null) for (let worker = 1; worker <= workers; worker += 1) {
    stops.push(await startRole({ kind: "clear", name: `deletion-clear-${String(worker)}`, connectionString: target, processId, version, rowsEach, pace: clearing.pace === null ? null : clearing.pace / workers }, empty.totals));
  }
  const until = Date.now() + seconds * 1_000;
  let isOver = false;
  const wal = { starts: 0, clearing: 0 };
  // The numbers of a session go with it, so they are read while it lasts.
  const watching = (async () => { while (!isOver) { await pause(2_000); [wal.starts, wal.clearing] = [await walOf("deletion-write"), await walOf("deletion-clear")]; } })();
  const told = await readOn(() => Date.now() >= until, empty);
  isOver = true;
  await watching;
  await Promise.all(stops.map(async (stop) => { await stop(); }));
  const arm: Arm = { ...empty, told, walOfStarts: wal.starts, walOfClearing: wal.clearing, walOfAll: await value("SELECT pg_wal_lsn_diff(pg_current_wal_lsn(), '0/0')::bigint") - walFrom, dead: await deadRows() };
  const { totals } = arm;
  tell(`${name}, ${String(seconds)} s: cleared ${String(totals.instances)} instances, ${(totals.instances / seconds).toFixed(1)} a second, ${String(totals.rows)} rows, ${(totals.rows / seconds).toFixed(0)} a second, ${String(totals.entries)} entries marked; ran out of decided ones ${String(totals.ranOut)} times`);
  tell(`${name}: a clearing transaction ${shown(totals.clearMs)}; a deciding one ${shown(totals.decideMs)}`);
  tell(`${name}: written ${String(totals.written)} instances; recording a start in one list ${shown(totals.startMs)}; a start was in both lists after its moment ${shown(totals.lateMs)}`);
  for (const [kindOf, times] of Object.entries({ ...arm.lists, ...arm.recovery })) tell(`${name}: reading ${kindOf} ${shown(times)}`);
  tell(`${name}: told ${String(told)} steps, from told to stored ${shown(arm.toldToStoredMs)}`);
  tell(`${name}: write-ahead log ${mb(arm.walOfAll)} in all, ${mb(arm.walOfStarts)} of the new instances, ${mb(arm.walOfClearing)} of clearing${totals.instances === 0 ? "" : `, ${(arm.walOfClearing / totals.instances / 1_024).toFixed(1)} KB for a cleared instance`}${totals.written === 0 ? "" : ` and ${(arm.walOfStarts / totals.written / 1_024).toFixed(1)} KB for a new one`}; load ${loadavg()[0]!.toFixed(1)} on ${String(cpus().length)} processors`);
  tell(`${name}: dead rows: ${arm.dead.filter(({ dead }) => dead > 0).slice(0, 12).map(({ table, live, dead, vacuums }) => `${table} ${String(dead)} beside ${String(live)} (${(100 * dead / Math.max(1, live + dead)).toFixed(2)} %, vacuumed ${String(vacuums)} times)`).toString() || "none"}`);
  for (const [failure, times] of [...arm.failures, ...totals.failures]) tell(`${name}: FAILED ${String(times)} times: ${failure}`);
  return arm;
}

// ---- The verdicts

function judge(alone: Arm, paced: Arm, full: Arm): void {
  const p95 = (times: readonly number[]) => share(times, 0.95);
  const rate = (arm: Arm) => arm.totals.instances / arm.seconds;
  bar(workers === 1 ? "one Worker clears at least 5 instances a second, 10 with room to spare" : "two Workers clear at least 7.5 instances a second; whether that is 1.5 times one Worker says the other job", rate(full) >= (workers === 1 ? 5 : 7.5), `${rate(full).toFixed(1)} instances and ${(full.totals.rows / full.seconds).toFixed(0)} rows a second for ${String(full.seconds)} s`);
  bar("at the pace that is needed, 5 a second, it keeps up", rate(paced) >= 4.9, `${rate(paced).toFixed(2)} a second`);
  for (const [arm, name] of [[paced, "at 5 a second"], [full, "at full speed"]] as const) {
    for (const [list, times] of Object.entries(alone.lists)) {
      const [before, now] = [p95(times), p95(arm.lists[list]!)];
      bar(`the list ${list} ${name}: 95 % within 1.5 times or 50 ms more, and none above 5 s`, now <= Math.max(before * 1.5, before + 50) && share(arm.lists[list]!, 1) < 5_000, `${before.toFixed(0)} ms before, ${now.toFixed(0)} ms now, longest ${share(arm.lists[list]!, 1).toFixed(0)} ms`);
    }
    const [told, toldNow] = [p95(alone.toldToStoredMs), p95(arm.toldToStoredMs)];
    bar(`a step is stored ${name}: 95 % within 1.5 times or 250 ms more`, toldNow <= Math.max(told * 1.5, told + 250) && arm.toldToStoredMs.length >= arm.told * 0.97, `${told.toFixed(0)} ms before, ${toldNow.toFixed(0)} ms now, ${String(arm.toldToStoredMs.length)} of ${String(arm.told)} stored`);
    const [start, startNow] = [p95(alone.totals.startMs), p95(arm.totals.startMs)];
    bar(`a start is recorded ${name}: 95 % within twice or 50 ms more, none above 1 s, and all 300 a minute are written`, startNow <= Math.max(start * 2, start + 50) && share(arm.totals.startMs, 1) < 1_000 && arm.totals.written >= arm.seconds * 5 * 0.99, `${start.toFixed(1)} ms before, ${startNow.toFixed(1)} ms now, longest ${share(arm.totals.startMs, 1).toFixed(0)} ms, ${String(arm.totals.written)} of ${String(arm.seconds * 5)} written`);
    bar(`nothing fails ${name}`, arm.failures.size === 0 && arm.totals.failures.size === 0, `${String([...arm.failures.values(), ...arm.totals.failures.values()].reduce((all, times) => all + times, 0))} failures`);
  }
  const perCleared = paced.walOfClearing / Math.max(1, paced.totals.instances);
  const perWritten = paced.walOfStarts / Math.max(1, paced.totals.written);
  bar("clearing an instance makes no more write-ahead log than writing one", perCleared > 0 && perCleared <= perWritten, `${(perCleared / 1_024).toFixed(1)} KB to clear, ${(perWritten / 1_024).toFixed(1)} KB to write`);
  const late = full.dead.filter(({ live, dead, removed, vacuums }) => dead / Math.max(1, live + dead) > 0.05 && dead > 1_000 || removed > (live + dead) * 0.02 + 1_000 && vacuums === 0);
  bar("after full speed no table has more than 5 % dead rows, and autovacuum came to each that lost over 2 %", late.length === 0, late.length === 0 ? "every table" : late.map(({ table, dead, live, vacuums }) => `${table}: ${String(dead)} dead beside ${String(live)}, vacuumed ${String(vacuums)} times`).toString());
}

let isWhole = false;
try {
  const samples = await readSamples();
  await tellOfRows("straight, two tasks", samples.straight.id);
  await tellOfRows("with one rework, three tasks", samples.rework.id);
  const filled = await fill(samples);
  const rowsEach = await confirm(filled);
  const given = { ...filled, id: samples.rework.id, rowsEach };
  const lengths = isTry ? { warm: 30, alone: 60, paced: 90, full: 150 } : { warm: 180, alone: 300, paced: 600, full: 1_800 };
  const needed = Object.values(lengths).reduce((all, one) => all + one, 0) + 300;
  assert.ok(endsAt - Date.now() > needed * 1_000, `NOTHING WAS MEASURED: the arms need ${String(needed)} s and ${((endsAt - Date.now()) / 1_000).toFixed(0)} s are left`);
  await runArm("warming up, counts for nothing", lengths.warm, given, { pace: 5 });
  const alone = await runArm("nothing cleared", lengths.alone, given, null);
  const paced = await runArm("5 a second", lengths.paced, given, { pace: 5 });
  const full = await runArm("full speed", lengths.full, given, { pace: null });
  judge(alone, paced, full);

  // What was cleared has to be told as deleted and not as lost, and every entry needs its mark.
  const gone = await value("SELECT sum(deleted) FROM bpmn_platform.deleted_instances");
  const noted = await value(`SELECT count(*) FROM bpmn_platform.${noteTable} WHERE state = 'deleted' AND direct_start_command IS NULL`);
  const decided = await value("SELECT count(*) FROM bpmn_platform.operate_process_instances WHERE observation = 'deleted'");
  const marks = await value("SELECT COALESCE(sum(bit_count(bits)), 0) FROM bpmn_platform.action_history_marks");
  const entriesEach = filled.template.tables.filter(({ name }) => name.startsWith("audit_")).reduce((all, { rows }) => all + rows, 0);
  const lost = await Promise.all(lists.map(async (list) => (await list.read()).lost));
  const isBooked = gone > 0 && noted === gone && marks === gone * entriesEach && lost.every((count) => count === 0);
  bar("what was cleared is counted as deleted and never as lost, and every entry has its mark", isBooked,
    `${String(gone)} instances cleared, ${String(decided)} decided and not yet cleared, ${String(noted)} empty notes, ${String(marks)} marks for ${String(gone * entriesEach)} entries, ${lost.toString()} lost`);
  tell(`the marks take ${mb(await value("SELECT pg_total_relation_size('bpmn_platform.action_history_marks')"))} for ${String(marks)} entries`);
  await pause(isTry ? 5_000 : 180_000);
  tell(`three minutes later the dead rows are: ${(await deadRows()).filter(({ dead }) => dead > 0).slice(0, 8).map(({ table, live, dead, vacuums }) => `${table} ${String(dead)} beside ${String(live)}, vacuumed ${String(vacuums)} times`).toString() || "none"}`);
  // The small job lets the large ones begin only if they would measure something.
  const failures = [alone, paced, full].flatMap((arm) => [...arm.failures.values(), ...arm.totals.failures.values()]).reduce((all, times) => all + times, 0);
  isWhole = isBooked && alone.toldToStoredMs.length > 0 && full.totals.instances > 0 && full.totals.written > 0 && paced.walOfClearing > 0 && (!isTry || failures <= 20);
  if (!isWhole) tell(`not taken for whole: the books ${isBooked ? "agree" : "DO NOT AGREE"}, ${String(failures)} failures`);
} catch (error) {
  tell(`NOT MEASURED TO THE END: ${String(error instanceof Error ? error.stack : error).slice(0, 1_500)}`);
} finally {
  for (const child of children) child.kill("SIGKILL");
  tell(`the whole took ${((Date.now() - began) / 60_000).toFixed(1)} minutes`);
}
process.exit(isWhole ? 0 : 1);
