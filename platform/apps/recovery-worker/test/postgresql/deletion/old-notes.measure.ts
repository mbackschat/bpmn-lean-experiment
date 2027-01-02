/**
 * Two measurements beside the suites (`.github/deletion-trial.md` has the questions and the bars).
 * usage: node old-notes.measure.ts <migration|notes> <sample database> <how many> <seconds of the longest part>. Fewer than a million is a rehearsal, whose bars decide nothing. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { seedInPortions } from "../../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { deletionStore, letItBeTurnedOn } from "../../support/deletion-store.ts";
import { timeMigration } from "./migration.ts";
import type { Removal, Report, Role, Started } from "./old-notes.role.ts";
import { partMark } from "./processors.ts";
import { copySql, nowSql, takeTemplate } from "./rows.ts";
import type { Template } from "./rows.ts";

const [kind, sampleName, manyText, secondsText] = process.argv.slice(2);
const [many, longest] = [Number(manyText), Number(secondsText)];
assert.ok((kind === "migration" || kind === "notes") && /^[a-z_]+$/u.test(sampleName ?? "") && many >= 1_000 && many % 1_000 === 0 && longest >= 20);
const isRehearsal = many < 1_000_000;
const label = `${kind}${isRehearsal ? " rehearsal" : ""}`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => { console.log(`BAR ${label}${isRehearsal ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
const share = (times: readonly number[], part: number): number => {
  const sorted = times.toSorted((a, b) => a - b);
  return sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * part))] ?? 0;
};
const shown = (times: readonly number[]): string => times.length === 0 ? "none"
  : `half under ${share(times, 0.5).toFixed(1)} ms, 95 % under ${share(times, 0.95).toFixed(1)} ms, longest ${share(times, 1).toFixed(1)} ms (${String(times.length)})`;
const mb = (bytes: number) => `${(bytes / 1_048_576).toFixed(1)} MB`;

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
/** By its end, `cleanings.ts` knows the tables of the trial in the log of PostgreSQL. */
const targetName = `${sampleName!}_${kind}_${isRehearsal ? "small" : "large"}_copy`;
const target = Object.assign(new URL(baseUrl), { pathname: `/${targetName}` }).toString();
const connect = (connectionString: string, applicationName: string, maxConnections: number): PostgresqlRuntime => createPostgresqlRuntime({
  connectionString, applicationName, maxConnections, connectionTimeoutMs: 5_000, idleTimeoutMs: 600_000, queryTimeoutMs: 1_200_000, statementTimeoutMs: 1_200_000, lockTimeoutMs: 60_000, idleInTransactionSessionTimeoutMs: 1_200_000,
});
const admin = connect(baseUrl, "notes-admin", 1);
await admin.query({ text: `DROP DATABASE IF EXISTS ${targetName} WITH (FORCE)` });
await admin.query({ text: `CREATE DATABASE ${targetName} TEMPLATE ${sampleName!}` });
/** The product ends a statement after 5 seconds. Filling in and building the indexes takes longer. */
const patient = connect(target, "notes-patient", 6);
const store = deletionStore(patient);
const value = async (text: string, values: readonly unknown[] = []): Promise<number> => Number(Object.values((await patient.query({ text, values })).rows[0] ?? {})[0]);
/** A line in PostgreSQL's log, by which its cleanings are told apart. */
const mark = async (part: string) => { await patient.query({ text: `DO $part$ BEGIN RAISE LOG '${partMark}${part}'; END $part$` }); };
const walAt = async () => await value("SELECT pg_wal_lsn_diff(pg_current_wal_insert_lsn(), '0/0')::bigint");
/** The write-ahead log of the sessions that are named so, while they are open. */
const walOf = async (name: string): Promise<number> => await value("SELECT COALESCE(sum(wal.wal_bytes), 0)::bigint FROM pg_stat_activity AS session, LATERAL pg_stat_get_backend_wal(session.pid) AS wal WHERE session.application_name = $1", [name]);

// ---- The fill

const { rows: samples } = await patient.query({ text: "SELECT process_instance_id AS id, start_id FROM bpmn_trial.samples WHERE kind = 'rework'" });
const { id, start_id: startId } = samples[0] as Readonly<{ id: string; start_id: string }>;
const template = await takeTemplate(patient, id, startId);
assert.ok(!template.tables.some(({ name }) => name === "instance_readings"), "NOT MEASURED: the instance that is copied is still read");

/** Gives the instances `1` to `many` the rows of `tables`, each table by itself. */
async function fill(tables: readonly string[], own: Readonly<Record<string, Readonly<Record<string, string>>>>): Promise<void> {
  const from = Date.now();
  await Promise.all(tables.map(async (table) => {
    await patient.withDedicatedSession(async (session) => {
      await session.query({ text: "SET session_replication_role = replica" });
      await session.query({ text: "SET synchronous_commit = off" });
      const text = copySql(template, table, own[table] ?? {});
      await seedInPortions({ first: 1, last: many }, async (first, last) => { await session.query({ text, values: [first, last] }); });
      await session.query({ text: "RESET synchronous_commit" });
      await session.query({ text: "RESET session_replication_role" });
    });
  }));
  for (const table of [...tables, "operate_sent_commands"]) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  await patient.query({ text: "CHECKPOINT" });
  tell(`filled ${tables.toString()} for ${String(many)} instances in ${((Date.now() - from) / 1_000).toFixed(0)} s; the database has ${mb(await value("SELECT pg_database_size(current_database())"))}`);
}
async function counted(what: string, text: string, wanted: number): Promise<void> {
  const found = await value(text);
  assert.equal(found, wanted, `NOT MEASURED: there are ${String(found)} ${what} and not ${String(wanted)}`);
  tell(`counted ${String(found)} ${what}, as wanted`);
}

// ---- The programs

type Totals = { wanted: number; written: number; starts: Started[]; removals: Removal[]; failures: Map<string, number> };
const children = new Set<ChildProcess>();
async function begin(role: Role): Promise<Readonly<{ totals: Totals; stop: () => Promise<void> }>> {
  const totals: Totals = { wanted: 0, written: 0, starts: [], removals: [], failures: new Map() };
  const child = fork(fileURLToPath(new URL("old-notes.role.ts", import.meta.url)), [JSON.stringify(role)]);
  children.add(child);
  let isOver = false;
  const ended = new Promise<void>((resolve) => { child.once("exit", () => { children.delete(child); resolve(); }); });
  await new Promise<void>((resolve, reject) => {
    child.on("message", (report: Report) => {
      totals.wanted += report.wanted;
      totals.written += report.written;
      totals.starts.push(...report.starts);
      totals.removals.push(...report.removals);
      for (const failure of report.failures) totals.failures.set(failure, (totals.failures.get(failure) ?? 0) + 1);
      if (report.isReady === true) resolve();
      if (report.isOver === true) isOver = true;
    });
    child.once("exit", () => { reject(new Error(`NOT MEASURED: ${role.name} ended before it began`)); });
  });
  return {
    totals,
    stop: async () => {
      if (child.connected) child.send("stop");
      await Promise.race([ended, pause(90_000)]);
      if (!isOver) totals.failures.set(`${role.name} did not end by itself`, 1);
      child.kill("SIGKILL");
    },
  };
}
process.on("exit", () => { for (const child of children) child.kill("SIGKILL"); });
const failuresOf = (totals: Totals) => [...totals.failures].map(([failure, times]) => `${String(times)} times ${failure}`).toString() || "none";
/** Whose number is beyond that of every filled one. */
const firstNew = 2_000_000;

// ---- Migration 0067 beside starts

/** What migration 0067 adds. A program of the version before does not name it. */
const addedColumns = ["deleted_at_epoch_ms", "clearing_began"];
const before: Template = { ...template, tables: template.tables.map((table) => table.name !== "operate_process_instances" ? table : { ...table, columns: table.columns.filter(({ name }) => !addedColumns.includes(name)) }) };

async function measureMigration(): Promise<void> {
  const registered = await value("SELECT max(population_ordinal) FROM bpmn_platform.operate_process_instances");
  const lists = { population_ordinal: `${String(registered)} + fresh.number` };
  const [starts, hands] = ["confirmed_process_instances", "definition_starts_by_hand"];
  const had = await value(`SELECT count(*) FROM bpmn_platform.${starts}`);
  await fill([starts, "operate_process_instances", "work_processes", ...template.tables.some(({ name }) => name === hands) ? [hands] : []], { operate_process_instances: { ...lists, ordinal: "1000000000 + fresh.number" }, work_processes: lists });
  await counted("starts", `SELECT count(*) FROM bpmn_platform.${starts}`, had + many);
  await counted("registered instances", "SELECT count(*) FROM bpmn_platform.operate_process_instances", had + many);
  for (const control of ["operate_incident_snapshot_control", "work_snapshot_control"]) await patient.query({ text: `UPDATE bpmn_platform.${control} SET population_head = $1`, values: [registered + many] });
  await patient.query({ text: "SELECT setval(pg_get_serial_sequence('bpmn_platform.operate_process_instances', 'ordinal'), 2000000000)" });

  let writer: Awaited<ReturnType<typeof begin>> | undefined;
  let [beganAt, endedAt] = [0, 0];
  await timeMigration(patient, target, many / 10, tell, async (run) => {
    // The writer begins on the schema of before, as every program does that an update meets. It waits for as long as it takes, so that the wait itself is seen.
    writer = await begin({ kind: "write", name: "notes-write", connectionString: target, limitMs: 120_000, lockMs: 120_000, template: before, id, first: firstNew, perSecond: 30, onlyStarts: true });
    await pause(longest * 1_000);
    beganAt = Date.now();
    await run();
    endedAt = Date.now();
    await pause(longest * 1_000);
    await writer.stop();
  });
  const { totals } = writer!;
  const [calm, during] = [totals.starts.filter(({ wantedAt, storedMs }) => wantedAt + storedMs < beganAt), totals.starts.filter(({ wantedAt, storedMs }) => wantedAt + storedMs >= beganAt && wantedAt <= endedAt)];
  const stored = (of: readonly Started[]) => of.map(({ storedMs }) => storedMs);
  const listed = (of: readonly Started[]) => of.flatMap(({ listedMs }) => listedMs);
  tell(`${String(totals.wanted)} starts were wanted at 30 a second, ${String(totals.written)} written; failures: ${failuresOf(totals)}`);
  tell(`a start is stored, from the moment in which it was wanted, before the migration: ${shown(stored(calm))}; while it ran: ${shown(stored(during))}`);
  tell(`one of both lists takes it up, before: ${shown(listed(calm))}; while it ran: ${shown(listed(during))}`);
  const held = during.filter(({ storedMs }) => storedMs > 1_000);
  tell(`held up for more than a second were ${String(held.length)} starts, the first wanted ${held.length === 0 ? "-" : ((Math.min(...held.map(({ wantedAt }) => wantedAt)) - beganAt) / 1_000).toFixed(1)} s after the migration began, which took ${((endedAt - beganAt) / 1_000).toFixed(1)} s`);
  for (const limit of [2_000, 5_000]) tell(`longer than the ${String(limit / 1_000)} s after which the server gives up ${limit === 2_000 ? "a wait for a lock" : "a statement"} waited ${String(during.filter(({ storedMs }) => storedMs > limit).length)} starts. Whoever sent one of these reads that the platform cannot answer now, and sends it again`);
  const most = share(stored(during), 1);
  bar("no start waits longer than 10 seconds", during.length > 0 && most <= 10_000, `the longest waited ${(most / 1_000).toFixed(1)} s, of ${String(during.length)}`);
  bar("no start is lost", totals.failures.size === 0 && totals.wanted === totals.written && await value(`SELECT count(*) FROM bpmn_platform.${starts}`) === had + many + totals.written, `${String(totals.written)} of ${String(totals.wanted)}, failures: ${failuresOf(totals)}`);
}

// ---- The removal of old notes

async function measureNotes(): Promise<void> {
  const starts = "confirmed_process_instances";
  const empty = (column: string) => `NULLIF(stored.${column}, stored.${column})`;
  const had = await value(`SELECT count(*) FROM bpmn_platform.${starts}`);
  // Deleted 500 days ago, one a second. What the clearing takes out of a note is out.
  await fill([starts], { [starts]: {
    state: "'deleted'", deleted_at_epoch_ms: `${nowSql} - 43200000000 + fresh.number * 1000`, deleted_after_days: "90",
    direct_intent_json: empty("direct_intent_json"), direct_start_command: empty("direct_start_command"), starter_kind: empty("starter_kind"), started_by: empty("started_by"),
  } });
  const noted = async () => await value(`SELECT count(*) FROM bpmn_platform.${starts} WHERE state = 'deleted'`);
  await counted("notes that are due", `SELECT count(*) FROM bpmn_platform.${starts} WHERE state = 'deleted'`, many);
  await counted("starts that are no notes", `SELECT count(*) FROM bpmn_platform.${starts} WHERE state <> 'deleted'`, had);
  await patient.query({ text: letItBeTurnedOn });
  await store.keep("days", 1);
  await store.set(true, 90);
  // Each cleaning stands in the log of PostgreSQL, which the workflow reads at the end.
  await patient.query({ text: "ALTER SYSTEM SET log_autovacuum_min_duration = 0" });
  await patient.query({ text: "SELECT pg_reload_conf()" });

  const limits = { connectionString: target, limitMs: 5_000, lockMs: 2_000 } as const;
  const writer = await begin({ kind: "write", name: "notes-write", ...limits, template, id, first: firstNew, perSecond: 5, onlyStarts: false });
  /** Without any removal, before and after it. Each part begins just after a checkpoint, as PostgreSQL writes each page whole that is changed for the first time since one. */
  const calmSeconds = longest / 3;
  type Part = Readonly<{ starts: readonly Started[]; wanted: number; written: number; wal: number; walOfNew: number; seconds: number }>;
  async function part(name: string, seconds: number, each: () => Promise<void> = async () => undefined): Promise<Part> {
    await patient.query({ text: "CHECKPOINT" });
    await mark(name);
    const { totals } = writer;
    const from = { at: Date.now(), starts: totals.starts.length, wanted: totals.wanted, written: totals.written, wal: await walAt(), walOfNew: await walOf("notes-write") };
    while (Date.now() - from.at < seconds * 1_000) {
      await pause(Math.min(60_000, Math.max(0, from.at + seconds * 1_000 - Date.now())));
      await each();
    }
    const seen: Part = {
      starts: totals.starts.slice(from.starts), wanted: totals.wanted - from.wanted, written: totals.written - from.written, wal: await walAt() - from.wal, walOfNew: await walOf("notes-write") - from.walOfNew, seconds: (Date.now() - from.at) / 1_000,
    };
    const stored = seen.starts.map(({ storedMs }) => storedMs);
    tell(`${name}, ${seen.seconds.toFixed(0)} s: ${String(seen.written)} instances written of ${String(seen.wanted)} wanted; a start is stored: ${shown(stored)}; a list takes it up: ${shown(seen.starts.flatMap(({ listedMs }) => listedMs))}; write-ahead log ${mb(seen.wal)}, ${mb(seen.walOfNew)} of it by the writer, ${(seen.walOfNew / Math.max(1, seen.written) / 1_024).toFixed(1)} KB for a new instance`);
    return seen;
  }
  await part("warming up, counts for nothing", Math.min(60, calmSeconds));
  const calm = await part("nothing removed", calmSeconds);

  const workers = [await begin({ kind: "clear", name: "notes-clear-1", ...limits }), await begin({ kind: "clear", name: "notes-clear-2", ...limits })];
  const removals = () => workers.flatMap(({ totals }) => totals.removals);
  let [told, lastLeft] = [0, many];
  let walOfRemoval = 0;
  const beganAt = Date.now();
  const busy = await part("two Workers remove notes", longest, async () => {
    const [left, all] = [await noted(), removals()];
    const minute = all.slice(told);
    told = all.length;
    walOfRemoval = await walOf("notes-clear-1") + await walOf("notes-clear-2");
    tell(`after ${((Date.now() - beganAt) / 1_000).toFixed(0)} s: ${String(lastLeft - left)} notes gone since the last line, ${String(left)} left; a transaction: ${shown(minute.map(({ tookMs }) => tookMs))}`);
    lastLeft = left;
  });
  const during = removals();
  for (const { stop } of workers) await stop();
  const left = await noted();
  const calmAfter = await part("nothing removed any more", calmSeconds);
  await writer.stop();

  const gone = many - lastLeft;
  const perSecond = gone / busy.seconds;
  const times = during.map(({ tookMs }) => tookMs);
  const sorted = during.toSorted((one, other) => one.at - other.at);
  const overlaps = sorted.filter(({ at }, index) => index > 0 && at < sorted[index - 1]!.at + Math.floor(sorted[index - 1]!.tookMs)).length;
  const removedByAll = removals().reduce((sum, { notes }) => sum + notes, 0);
  const walOfOne = walOfRemoval / Math.max(1, gone);
  /** With what PostgreSQL itself wrote for it, as when it cleans up: all that was written beyond what the writer wrote, less the same without any removal. */
  const beyond = (each: Part) => (each.wal - each.walOfNew) / each.seconds;
  const walOfOneInAll = (beyond(busy) - beyond(calm)) * busy.seconds / Math.max(1, gone);
  const failures = [writer, ...workers].map(({ totals }) => failuresOf(totals));
  tell(`removed ${String(gone)} notes in ${busy.seconds.toFixed(0)} s, in ${String(during.length)} transactions: ${shown(times)}; a million would take ${perSecond === 0 ? "for ever" : `${(1_000_000 / perSecond / 60).toFixed(0)} minutes`}`);
  tell(`write-ahead log for a note: ${walOfOne.toFixed(0)} bytes by the Workers, ${walOfOneInAll.toFixed(0)} with what PostgreSQL wrote by itself`);
  const [slow, slowAfter, quick] = [busy, calmAfter, calm].map(({ starts: seen }) => share(seen.map(({ storedMs }) => storedMs), 0.95)) as [number, number, number];
  const longestStart = share(busy.starts.map(({ storedMs }) => storedMs), 1);
  bar("at least 100 notes a second", perSecond >= 100, perSecond.toFixed(1));
  bar("no transaction longer than 2.5 seconds", times.length > 0 && share(times, 1) <= 2_500, shown(times));
  bar("at most 4 KB of write-ahead log for a note", gone > 0 && walOfOneInAll <= 4_096, `${walOfOneInAll.toFixed(0)} bytes`);
  bar("a start is stored as quickly as without", busy.starts.length > 0 && slow <= quick + 50 && longestStart <= 2_000, `95 % under ${slow.toFixed(1)} ms, before under ${quick.toFixed(1)} ms, afterwards under ${slowAfter.toFixed(1)} ms; the longest ${longestStart.toFixed(0)} ms`);
  bar("the new instances are written", busy.written >= busy.wanted * 0.99, `${String(busy.written)} of ${String(busy.wanted)}`);
  bar("one removes at a time", overlaps === 0 && during.length > 1, `${String(overlaps)} of ${String(during.length)} transactions overlap the one before`);
  bar("nothing fails", failures.every((each) => each === "none"), failures.toString());
  const [others, leftAtEnd] = [await value(`SELECT count(*) FROM bpmn_platform.${starts} WHERE state <> 'deleted'`), await noted()];
  bar("only notes went, each once", left === leftAtEnd && removedByAll === many - left && others === had + writer.totals.written, `${String(removedByAll)} removed, ${String(leftAtEnd)} left of ${String(many)}; ${String(others)} other starts, ${String(had)} before and ${String(writer.totals.written)} written`);
}

await (kind === "migration" ? measureMigration() : measureNotes());
tell("all parts were done");
await patient.close();
if (isRehearsal) await admin.query({ text: `DROP DATABASE ${targetName} WITH (FORCE)` });
await admin.close();
process.exit(0);
