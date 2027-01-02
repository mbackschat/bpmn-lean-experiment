/**
 * What holds the readings up at many open instances, and the course of 30 minutes (`.github/recovery-course.md` has the question, the parts and the bars).
 * usage: node recovery-shares.measure.ts try <open> all | cause <open> all | piled <open> all | course <open> <arm>, and the seconds that the whole may take. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork, spawn } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { cpus } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime, platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import { columnKey, dueReadingsSql, longestUnreadSql, PostgresqlInstanceLookRepository, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { openLists, readingFamily } from "../support/open-lists.ts";
import { copyInstance, copyStored, explain, rowsSeen, tablesOfOne } from "../support/statement-plans.ts";
import type { PlanNode } from "../support/statement-plans.ts";
import { asBefore, pauseColumn, sampled, statements, toldColumn, waysToAsk } from "./recovery-shares.forms.ts";
import type { Form, WayToAsk } from "./recovery-shares.forms.ts";
import type { Listed, Stored, WorkerReport, WorkerTask } from "./recovery-shares.worker.ts";

const [kind, openText, which, secondsText] = process.argv.slice(2);
const open = Number(openText);
const arms = ["ordinary", "backup", "backlog", "slow"] as const;
type Arm = typeof arms[number];
assert.ok((kind === "try" || kind === "cause" || kind === "piled" || kind === "course") && open >= 2_000 && open % 7_919 !== 0);
const isTry = kind === "try";
const endsAt = Date.now() + Number(secondsText) * 1_000;
const container = process.env.PG_CONTAINER ?? "";
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
const readings = "bpmn_platform.instance_readings";

const label = `${kind} ${which ?? ""} ${String(open)} open`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => { console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
const at = (sorted: readonly number[], share: number): number => sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? 0;
const ascending = (times: readonly number[]) => times.toSorted((a, b) => a - b);
const shown = (times: readonly number[]): string => {
  const sorted = ascending(times);
  return sorted.length === 0 ? "none" : `half under ${at(sorted, 0.5).toFixed(1)} ms, 95 % under ${at(sorted, 0.95).toFixed(1)} ms, 99 % under ${at(sorted, 0.99).toFixed(1)} ms, longest ${at(sorted, 1).toFixed(1)} ms (${String(sorted.length)})`;
};

const cutOff: string[] = [];
/** What makes a part say nothing. Any of it keeps the small trial from letting the large ones begin. */
const unexpected: string[] = [];
/** What the Workers reported, which a few times is no harm, as two transactions may wait for each other. */
const reported: string[] = [];
function noteFailures(where: string, { failures, stored }: Seen, areWanted = false): void {
  let all = 0;
  for (const [failure, times] of failures) {
    all += times;
    reported.push(`${where}: ${String(times)} times ${failure}`);
  }
  if (!areWanted && all > stored.length / 20) unexpected.push(`${where}: ${String(all)} failures beside ${String(stored.length)} readings`);
}
/** One part under its own limit of time. What it has told stands, and the next one goes on. */
async function part<Result>(name: string, limitMs: number, run: () => Promise<Result>): Promise<Result | undefined> {
  const limit = Math.min(limitMs, endsAt - Date.now() - 15_000);
  if (limit < 20_000) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: no time is left for it`);
    return undefined;
  }
  const began = Date.now();
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([run(), new Promise<never>((_, reject) => { timer = setTimeout(() => { reject(new Error(`cut off after ${(limit / 1_000).toFixed(0)} s`)); }, Math.max(0, limit)); })]);
  } catch (error) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: ${String(error instanceof Error ? error.stack : error).slice(0, 600)}`);
    for (const child of children) child.kill("SIGKILL");
    isLoading = false;
    return undefined;
  } finally {
    clearTimeout(timer);
    tell(`${name} took ${((Date.now() - began) / 1_000).toFixed(0)} s`);
  }
}

const source = migratedDatabase(baseUrl, "shares-source");
const target = migratedDatabase(baseUrl, "shares");
/** The product ends a statement after 5 seconds. Filling in and clearing up may take longer. */
const patient: PostgresqlRuntime = createPostgresqlRuntime({
  connectionString: target.connectionString, applicationName: "shares-patient", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: 310_000,
  statementTimeoutMs: 300_000, lockTimeoutMs: 120_000, idleInTransactionSessionTimeoutMs: 600_000,
});
const number = async (query: PostgresqlQuery): Promise<number> => Number((await patient.query(query)).rows[0]?.count);
/** Lets the program under test count what is due. */
const dueByProgram = async (): Promise<number> => (await new RecoveryCandidatePager().page(patient, { family: "count", text: dueReadingsSql(), key: columnKey("candidate_key") }, 1_000)).length;

// ---- The fill

async function fill(more: readonly string[]): Promise<void> {
  await source.createMigrated();
  const p = openLists(source.runtime);
  await p.start("open-0");
  await p.turn();
  await p.look();
  await p.turn();
  assert.deepEqual(await p.turn(), [], "the instance that is copied has to be at rest");
  await target.createMigrated();
  await copyStored(source.runtime, patient, [...tablesOfOne, "operate_incident_snapshot_control", "work_snapshot_control"]);
  await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(patient, "open-0", first, last); });
  for (const text of [...pauseColumn, ...more]) await patient.query({ text });
  await rested();
  const [stored, listed, atRest] = [
    await number({ text: "SELECT count(*) AS count FROM bpmn_platform.open_instances" }),
    await number({ text: `SELECT count(*) AS count FROM ${readings} WHERE listed_mark = 'run:1' AND read_mark = listed_mark` }), await dueByProgram(),
  ];
  assert.ok(stored === open && listed === open && atRest === 0, `THE FILL IS WRONG, nothing was measured: ${String(stored)} are open and ${String(listed)} show their first step, both should be ${String(open)}, and ${String(atRest)} are due, should be none`);
  await tellOfSteps(await nextIds(50));
  assert.equal(await dueByProgram(), 50, "THE FILL IS WRONG, nothing was measured: 50 made a step, and the program finds another number of them due");
  await rested();
  tell(`filled and counted by the program under test: ${String(stored)} open, none due, and 50 after 50 steps`);
}

/** Brings every instance to rest as if its last step had been read, and clears up, so that no part inherits from the one before. */
async function rested(): Promise<void> {
  await patient.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
  await patient.query({ text: "DELETE FROM bpmn_platform.engine_silence" });
  await patient.query({
    text: `UPDATE ${readings} SET listed_mark = COALESCE(listed_mark, read_mark), read_mark = COALESCE(listed_mark, read_mark), answered_mark = COALESCE(listed_mark, read_mark), behind_since_epoch_ms = NULL, unshown_since_epoch_ms = NULL,
        readings_in_vain = 0, read_again_at_epoch_ms = NULL, look_again_at_epoch_ms = NULL, unsettled_attempts = 0, incomplete_readings = 0, complete_again_at_epoch_ms = NULL,
        history_whole_until_epoch_ms = NULL, history_again_at_epoch_ms = NULL, paused_until_epoch_ms = NULL, schema_epoch = $1
      WHERE due_at_epoch_ms IS NOT NULL OR paused_until_epoch_ms IS NOT NULL OR behind_since_epoch_ms IS NOT NULL OR history_again_at_epoch_ms IS NOT NULL OR schema_epoch <> $1`,
    values: [platformSchemaEpoch],
  });
  for (const table of [...tablesOfOne, "recovery_leases", "instance_look"]) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  await keepLook();
  assert.equal(await dueByProgram(), 0, "not every instance is at rest before the part");
}

// ---- The engine's list, as its pages tell of steps

const look = new PostgresqlInstanceLookRepository(target.runtime);
let lookBegan = 0;
/** A whole look a moment ago, so that the turn through all instances goes at its usual pace. */
async function keepLook(): Promise<void> {
  lookBegan = Date.now() - 500;
  await patient.query({
    text: `INSERT INTO bpmn_platform.instance_look AS stored (began_at_epoch_ms, rests_until_epoch_ms) VALUES ($1::bigint, $1::bigint + 60000)
      ON CONFLICT (singleton) DO UPDATE SET began_at_epoch_ms = excluded.began_at_epoch_ms, rests_until_epoch_ms = excluded.rests_until_epoch_ms, unshown_since_epoch_ms = NULL`,
    values: [lookBegan],
  });
}

const silent = new Set<string>();
let cursor = 0;
/** The next instances to make a step, all others before any comes again, spread over the keys. */
async function nextIds(count: number): Promise<readonly string[]> {
  const ids: string[] = [];
  while (ids.length < count) {
    const id = `open-${String((cursor += 1) * 7_919 % open)}`;
    if (!silent.has(id)) ids.push(id);
  }
  return ids;
}
/** The first `count` instances by key, which every list by key offers first. */
const firstIds = async (count: number): Promise<readonly string[]> =>
  (await patient.query({ text: `SELECT process_instance_id AS id FROM ${readings} ORDER BY process_instance_id LIMIT $1`, values: [count] })).rows.map(({ id }) => Buffer.from(id as Uint8Array).toString());

/** Each of them makes a step, and a page of the list tells it as the near look would. */
async function tellOfSteps(ids: readonly string[]): Promise<void> {
  if (ids.length === 0) return;
  const { rows } = await target.runtime.query({ text: `SELECT process_instance_id AS id, listed_mark AS mark FROM ${readings} WHERE process_instance_id = ANY ($1::bytea[])`, values: [ids.map((id) => Buffer.from(id))] });
  assert.equal(rows.length, ids.length);
  const now = Date.now();
  await look.writePage(lookBegan, {
    beganAtEpochMs: now, endedAtEpochMs: now + 1,
    listed: rows.map(({ id, mark }) => ({ processInstanceId: Buffer.from(id as Uint8Array).toString(), mark: `run:${String(Number(String(mark).slice(4)) + 1)}`, listedAtEpochMs: now })),
  });
}

/** So many instances make a step at once, as far more than one page tells. */
async function pileUp(count: number): Promise<void> {
  await seedInPortions({ first: 1, last: count }, async (first, last) => { await tellOfSteps(await nextIds(last - first + 1)); });
  await patient.query({ text: `VACUUM (ANALYZE) ${readings}` });
  const due = await dueNow();
  assert.ok(due >= count && due <= count + silent.size, `THE BACKLOG IS WRONG, nothing was measured: ${String(due)} are due, and ${String(count)} were wanted`);
}
const dueNow = async (): Promise<number> =>
  await number({ text: `SELECT count(*) AS count FROM ${readings} WHERE due_at_epoch_ms BETWEEN 0 AND floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint` });

/** `full` keeps 600 due at any time, and a number is the steps in a second. */
type Load = "full" | number;
const alwaysDue = 600;
let isLoading = false;
let told = 0;
let latestTellingMs = 0;

/** Tells of steps until `isLoading` ends. Each page counts from when it was wanted, so a late one shows. */
async function load(how: Load, tickMs: number): Promise<void> {
  const began = Date.now();
  let [sent, lookedAt] = [0, began];
  for (let tick = 1; isLoading; tick += 1) {
    const before = performance.now();
    const due = how === "full" ? Number((await target.runtime.query({ text: `SELECT count(*) AS count FROM ${readings} WHERE due_at_epoch_ms BETWEEN 0 AND floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint` })).rows[0]?.count) - silent.size : 0;
    const count = how === "full" ? Math.max(0, alwaysDue - due) : Math.floor((Date.now() - began) / 1_000 * how) - sent;
    await tellOfSteps(await nextIds(count));
    sent += count;
    told += count;
    if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
    latestTellingMs = Math.max(latestTellingMs, performance.now() - before);
    await pause(Math.max(1, began + tick * tickMs - Date.now()));
  }
}

// ---- The recovery Workers

const children = new Set<ChildProcess>();
type Seen = { stored: Stored[]; listed: Listed[]; unanswered: number; endedForNothing: { at: number; times: number }[]; most: { at: number; asked: number }[]; cpuMs: number; memoryMb: number; failures: Map<string, number> };
const nothingSeen = (): Seen => ({ stored: [], listed: [], unanswered: 0, endedForNothing: [], most: [], cpuMs: 0, memoryMb: 0, failures: new Map() });
const mostAskedOf = ({ most }: Seen): number => Math.max(0, ...most.map(({ asked }) => asked));

async function startWorkers(form: Form, ask: WayToAsk, workers: number, places: number, seen: Seen): Promise<Readonly<{ tell: (message: object) => void; end: () => Promise<void> }>> {
  const own = await Promise.all(Array.from({ length: workers }, async (_, index) => {
    const task: WorkerTask = { connectionString: target.connectionString, form, ask, places, allPlaces: workers * places, number: index + 1 };
    const child = fork(fileURLToPath(new URL("recovery-shares.worker.ts", import.meta.url)), [JSON.stringify(task)]);
    children.add(child);
    const ended = new Promise<void>((resolve) => { child.once("exit", () => { children.delete(child); resolve(); }); });
    await new Promise<void>((resolve, reject) => {
      child.on("message", (report: WorkerReport) => {
        seen.stored.push(...report.stored);
        seen.listed.push(...report.listed);
        seen.unanswered += report.unanswered;
        if (report.endedForNothing > 0) seen.endedForNothing.push({ at: Date.now(), times: report.endedForNothing });
        seen.most.push({ at: Date.now(), asked: report.mostAsked });
        for (const failure of report.failures) seen.failures.set(failure, (seen.failures.get(failure) ?? 0) + 1);
        if (report.last !== undefined) [seen.cpuMs, seen.memoryMb] = [seen.cpuMs + report.last.cpuMs, Math.max(seen.memoryMb, report.last.memoryMb)];
        if (report.isReady === true) resolve();
      });
      void ended.then(() => { reject(new Error("a recovery Worker ended before it began")); });
    });
    return { child, ended };
  }));
  return {
    tell: (message) => { for (const { child } of own) child.send(message); },
    end: async () => {
      for (const { child } of own) if (child.connected) child.send({ stop: true });
      // An attempt has 10 seconds, and the stop waits for it.
      const timer = setTimeout(() => { for (const { child } of own) child.kill("SIGKILL"); unexpected.push("a recovery Worker did not stop by itself"); }, 20_000);
      await Promise.all(own.map(async ({ ended }) => { await ended; }));
      clearTimeout(timer);
    },
  };
}

const busy = () => cpus().reduce(({ used, all }, { times }) => {
  const sum = Object.values(times).reduce((total, each) => total + each, 0);
  return { used: used + sum - times.idle, all: all + sum };
}, { used: 0, all: 0 });

/** How long each step has waited by now that was told from `from` on and is not read yet, without the silent ones. */
async function stillWaiting(from: number): Promise<readonly number[]> {
  const to = Date.now();
  const { rows } = await patient.query({
    text: `SELECT listed_at_epoch_ms AS told_at FROM ${readings} WHERE due_at_epoch_ms IS NOT NULL AND listed_at_epoch_ms BETWEEN $1 AND $2 AND process_instance_id <> ALL ($3::bytea[])`,
    values: [from, to, [...silent].map((id) => Buffer.from(id))],
  });
  return rows.map(({ told_at: toldAt }) => to - Number(toldAt));
}

type Part = Readonly<{
  name: string; form: Form; ask: WayToAsk; load: Load; seconds: number;
  /** So many are due already when the Workers begin. */
  piled?: number;
  /** So many are to be read again after an update. */
  again?: number;
}>;
type Result = Readonly<{ perSecond: number; waits: readonly number[] }>;
const warmMs = isTry ? 3_000 : 8_000;

async function measure({ name: plainName, form, ask, load: how, seconds, piled = 0, again = 0 }: Part): Promise<Result | undefined> {
  const name = ask === "asBefore" ? `RED IS WANTED HERE, ${plainName}` : plainName;
  const result = await part(name, (seconds + 240) * 1_000, async (): Promise<Result> => {
    silent.clear();
    await rested();
    if (piled > 0) await pileUp(piled);
    if (again > 0) {
      await patient.query({ text: `UPDATE ${readings} SET schema_epoch = schema_epoch - 1 WHERE process_instance_id IN (SELECT process_instance_id FROM ${readings} ORDER BY process_instance_id LIMIT $1)`, values: [again] });
    }
    const seen = nothingSeen();
    const own = await startWorkers(form, ask, 4, 4, seen);
    [isLoading, latestTellingMs] = [true, 0];
    // What the load breaks off with is thrown where it is awaited, and until then it counts as handled.
    const loading = load(how, how === "full" ? 100 : 250);
    loading.catch(() => undefined);
    await pause(warmMs);
    const [from, before] = [Date.now(), busy()];
    await pause(seconds * 1_000);
    const [to, after] = [Date.now(), busy()];
    const unread = await stillWaiting(from);
    isLoading = false;
    await loading;
    await own.end();
    // Reports come once a second, so the last ones of the window came after its end.
    const inWindow = seen.stored.filter(({ at: storedAt }) => storedAt >= from && storedAt <= to);
    const waits = [...inWindow.flatMap(({ toldAt, at: storedAt }) => toldAt === null || toldAt < from ? [] : [storedAt - toldAt]), ...unread];
    const others = inWindow.filter(({ toldAt, isAgain }) => toldAt !== null || isAgain);
    const perSecond = others.length / ((to - from) / 1_000);
    const busyShare = (after.used - before.used) / (after.all - before.all);
    const lists = Object.entries(Object.groupBy(seen.listed.filter(({ at: listedAt }) => listedAt >= from && listedAt <= to), ({ what }) => what)).map(([what, each = []]) => `${what} ${String(each.length)} times, ${shown(each.map(({ ms }) => ms))}`);
    tell(`${name}: ${perSecond.toFixed(1)} readings a second of the others (${String(others.filter(({ isAgain }) => isAgain).length)} of them again after the update), and ${String(inWindow.length - others.length)} of the turn at rest`);
    tell(`${name}: from told to stored: ${shown(waits)}, of which ${String(unread.length)} still waited at the end`);
    tell(`${name}: ${String(seen.unanswered)} attempts unanswered in all, at most ${String(mostAskedOf(seen))} questions of one Worker at once; processors ${(100 * busyShare).toFixed(0)} % busy; the Workers used ${(seen.cpuMs / 1_000).toFixed(0)} s of them and ${seen.memoryMb.toFixed(0)} MB; the load came at most ${latestTellingMs.toFixed(0)} ms at a time`);
    for (const list of lists) tell(`${name}: list of ${list}`);
    tell(`${name}: ${String(await dueNow())} were due after the Workers had stopped`);
    noteFailures(name, seen, ask === "asBefore");
    if (others.length === 0 && ask === "byKey") unexpected.push(`${name}: nothing was read`);
    return { perSecond, waits };
  });
  return result;
}

// ---- The cause

/** The two statements with one action and one open page to find, each in both ways, explained and timed; what is stored for it is undone. */
async function askings(): Promise<void> {
  await part("the turn and what somebody waits for", 240_000, async () => {
    await rested();
    await patient.withDedicatedSession(async (session) => {
      await session.query({ text: "BEGIN" });
      try {
        await session.query({ text: "SET LOCAL session_replication_role = replica" });
        await session.query({
          text: `INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
            VALUES (1, 'event', 'action', 'committed', '{}', true, 'open-1', true)`,
        });
        await session.query({ text: "INSERT INTO bpmn_platform.work_audit_source_head (singleton, head) VALUES (true, 1) ON CONFLICT (singleton) DO UPDATE SET head = excluded.head" });
        // A wish counts for a minute, and the askings may take longer than that.
        await session.query({ text: "INSERT INTO bpmn_platform.operate_reading_wishes (process_instance_id, asked_at_epoch_ms) VALUES ('open-2', $1)", values: [Date.now() + 240_000] });
        const sent: PostgresqlQuery[] = [];
        const over = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await session.query<Row>(query); } } as unknown as PostgresqlRuntime;
        const found = (await new PostgresqlOperateRecoveryCandidateSource(over).listWished()).map((key) => Buffer.from(key).toString());
        assert.deepEqual(found, ["open-1", "open-2"], "THE FILL IS WRONG, nothing was measured: the program does not find the action and the page that were stored");
        for (const [what, query] of [["the turn", { text: longestUnreadSql(readingFamily), values: [4] }], ["what somebody waits for", sent[0]!]] as const) {
          assert.notEqual(asBefore(query.text), query.text, `${what} has another text than the trial expects`);
          for (const ask of waysToAsk) {
            const [name, asked] = [`${ask === "asBefore" ? "RED IS WANTED HERE, " : ""}${what}, ${ask}`, ask === "asBefore" ? { ...query, text: asBefore(query.text) } : query];
            const times: number[] = [];
            let rows = 0;
            for (let turn = 0; turn < (ask === "asBefore" ? 5 : 20); turn += 1) {
              const began = performance.now();
              rows = (await session.query(asked)).rows.length;
              times.push(performance.now() - began);
            }
            const { rows: [explained] } = await session.query({ ...asked, text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${asked.text}` });
            const [{ Plan: plan, "Execution Time": ms }] = (explained as unknown as { "QUERY PLAN": [{ Plan: PlanNode & Readonly<Record<string, number>>; "Execution Time": number }] })["QUERY PLAN"];
            const steps: string[] = [];
            const visit = (node: PlanNode) => {
              if (rowsSeen(node) >= open / 10) steps.push(`${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""} ${String(rowsSeen(node))}`);
              for (const child of node.Plans ?? []) visit(child);
            };
            visit(plan);
            tell(`${name}: ${shown(times)}, ${String(rows)} instances found; explained: ${ms.toFixed(1)} ms, ${String(rowsOf(plan))} rows of tables in ${String((plan["Shared Hit Blocks"] ?? 0) + (plan["Shared Read Blocks"] ?? 0))} pages and ${String((plan["Temp Read Blocks"] ?? 0) + (plan["Temp Written Blocks"] ?? 0))} pages put aside; steps with a tenth of all instances or more: ${steps.length === 0 ? "none" : steps.join(", ")}`);
            if (ask === "byKey") bar(`s, ${what} by key takes under 20 ms`, Math.max(...times) < 20, `longest ${Math.max(...times).toFixed(1)} ms of ${String(times.length)}`);
          }
        }
      } finally {
        await session.query({ text: "ROLLBACK" });
      }
    });
  });
}

const steps = 33;
async function cause(seconds: number): Promise<void> {
  await askings();
  for (const [name, form] of [["k1", "today"], ["k2", "beside"]] as const) {
    const [before, byKey] = [
      await measure({ name: `${form}, ${String(steps)} steps a second, as before`, form, ask: "asBefore", load: steps, seconds }),
      await measure({ name: `${form}, ${String(steps)} steps a second, by key`, form, ask: "byKey", load: steps, seconds }),
    ];
    if (before === undefined || byKey === undefined) continue;
    bar(`${name}, ${form}, the statement is the cause`, before.perSecond < steps / 2 && byKey.perSecond >= 0.95 * steps, `of ${String(steps)} steps a second ${before.perSecond.toFixed(1)} were read as before and ${byKey.perSecond.toFixed(1)} by key`);
  }
}

// ---- What is due is a lot for another reason

async function piledUp(seconds: number, piled: number): Promise<void> {
  const again = async (form: Form) => await measure({ name: `${form}, all ${String(open)} to be read again, ${String(steps)} steps a second`, form, ask: "byKey", load: steps, again: open, seconds });
  for (const [name, form] of [["g1", "today"], ["g2", "beside"]] as const) {
    const few = await measure({ name: `${form}, ${String(alwaysDue)} always due`, form, ask: "byKey", load: "full", seconds });
    const many = await measure({ name: `${form}, ${String(piled)} due`, form, ask: "byKey", load: "full", piled, seconds });
    if (few === undefined || many === undefined) continue;
    bar(`${name}, ${form} reads as often with ${String(piled)} due`, many.perSecond >= few.perSecond * 6 / 7, `${many.perSecond.toFixed(1)} a second against ${few.perSecond.toFixed(1)} with ${String(alwaysDue)} due`);
  }
  const beside = await again("beside");
  if (beside !== undefined) {
    const most = at(ascending(beside.waits), 0.95);
    bar(`g3, beside, 95 % of the steps are read within 10 s while ${String(open)} are read again`, most <= 10_000, `95 % within ${most.toFixed(0)} ms`);
  }
  await again("today");
}

// ---- The course of what is due

const rowsOf = (node: PlanNode): number =>
  (node["Relation Name"] !== undefined || node["Index Name"] !== undefined ? rowsSeen(node) : 0) + (node.Plans ?? []).reduce((sum, each) => sum + rowsOf(each), 0);

async function tables(when: string): Promise<void> {
  const { rows } = await patient.query({
    text: `SELECT relname::text AS name, n_live_tup AS live, n_dead_tup AS dead, autovacuum_count AS cleared, pg_size_pretty(pg_table_size(relid)) AS size, pg_size_pretty(pg_indexes_size(relid)) AS indexes
      FROM pg_stat_user_tables WHERE relname = ANY ($1) ORDER BY relname`,
    values: [["instance_readings", "recovery_leases", "operate_process_instances", "work_processes", "operate_instance_readings", "work_instance_readings", "operate_open_incidents", "work_open_tasks"]],
  });
  tell(`${when}: ${rows.map(({ name, live, dead, cleared, size, indexes }) => `${String(name)} ${String(live)} rows and ${String(dead)} dead, cleared up ${String(cleared)} times, ${String(size)} and indexes ${String(indexes)}`).join("; ")}`);
  const { rows: indexes } = await patient.query({ text: "SELECT relname::text AS name, pg_size_pretty(pg_relation_size(oid)) AS size FROM pg_class WHERE relname = ANY ($1) ORDER BY relname", values: [["instance_readings_due_idx", "instance_readings_told_idx", "recovery_leases_eligibility_idx", "recovery_leases_pkey"]] });
  const buffers = await explain(patient, "ANALYZE, BUFFERS", { text: statements.today }, "SELECT 1") as unknown as Readonly<{ Plan: PlanNode & Readonly<Record<string, number>>; "Execution Time": number }>;
  tell(`${when}: ${indexes.map(({ name, size }) => `${String(name)} ${String(size)}`).join(", ")}; today's statement looked at ${String(rowsOf(buffers.Plan))} rows in ${String((buffers.Plan["Shared Hit Blocks"] ?? 0) + (buffers.Plan["Shared Read Blocks"] ?? 0))} pages, ${buffers["Execution Time"].toFixed(1)} ms`);
}

/** Dumps the whole database as a backup does, and reads what comes so slowly that it lasts `seconds`, and then at once. */
function backup(seconds: number): Readonly<{ isOver: () => boolean; over: Promise<number | null> }> {
  const database = new URL(target.connectionString).pathname.slice(1);
  const slowly = `i=0; while [ $i -lt ${String(seconds)} ]; do head -c ${isTry ? "16384" : "262144"} > /dev/null; sleep 1; i=$((i+1)); done; wc -c`;
  const child = spawn("docker", ["exec", container, "bash", "-c", `set -o pipefail; pg_dump -U postgres ${database} | { ${slowly}; }`], { stdio: ["ignore", "pipe", "pipe"] });
  let [isOver, said] = [false, ""];
  for (const stream of [child.stdout, child.stderr]) stream.on("data", (data: Buffer) => { said = (said + data.toString()).slice(-400); });
  const over = new Promise<number | null>((resolve) => {
    child.once("error", (error) => { said = error.message; resolve(-1); });
    child.once("close", (code) => { resolve(code); });
  }).then((code) => {
    isOver = true;
    tell(`the backup ended with ${String(code)}; what it gave after the slow part, in bytes, or what it said: ${said.trim()}`);
    return code;
  });
  return { isOver: () => isOver, over };
}

async function course(arm: Arm): Promise<void> {
  const withBackup = arm === "backup";
  const [perSecond, seconds, backupFrom, backupFor, sliceMs] = isTry ? [33, 48, 5, 20, 8_000] : [67, 1_800, 60, 1_200, 300_000];
  const label = `beside, ${arm}`;
  await part(`${label}: the course of ${String(seconds)} s with ${String(perSecond)} steps a second`, (seconds + 180) * 1_000, async () => {
    silent.clear();
    await rested();
    for (const id of await firstIds(20)) silent.add(id);
    if (arm === "backlog") await pileUp(isTry ? 1_500 : 100_000);
    const seen = nothingSeen();
    const own = await startWorkers("beside", "byKey", 4, 4, seen);
    await tables(`${label}: before the load`);
    own.tell({ silent: [...silent] });
    await tellOfSteps([...silent]);
    [isLoading, told, latestTellingMs] = [true, 0, 0];
    const from = Date.now();
    const loading = load(perSecond, 1_000);
    loading.catch(() => undefined);
    // The second of six slices, and the slices are judged as they really began.
    const slowly = { from: from + sliceMs, to: from + 2 * sliceMs, isOn: false };
    const dueAt: { at: number; due: number }[] = [{ at: from, due: await dueNow() }];
    const samples = new Map<string, { at: number; ms: number }[]>();
    const asked = Object.entries(sampled(new RecoveryCandidatePager(), target.runtime));
    let dump: ReturnType<typeof backup> | null = null;
    let [dumpEndedAt, tablesAt, longestHeldS]: [number | null, number, number] = [null, from, 0];
    const [everyMs, tablesEveryMs] = isTry ? [1_000, 10_000] : [10_000, 120_000];
    for (let tick = 1; Date.now() - from < seconds * 1_000; tick += 1) {
      const isSlow = arm === "slow" && Date.now() >= slowly.from && Date.now() < slowly.to;
      if (isSlow !== slowly.isOn) {
        own.tell({ answerMs: isSlow ? 1_000 : 60 });
        slowly.isOn = isSlow;
        slowly[isSlow ? "from" : "to"] = Date.now();
      }
      dueAt.push({ at: Date.now(), due: await dueNow() });
      if (withBackup && dump === null && Date.now() - from >= backupFrom * 1_000) dump = backup(backupFor);
      if (dump?.isOver() === true) dumpEndedAt ??= Date.now();
      for (const [what, ask] of asked) {
        const began = performance.now();
        try { await ask(); } catch (error) { unexpected.push(`${what}: ${String(error).slice(0, 200)}`); }
        samples.set(what, [...samples.get(what) ?? [], { at: Date.now(), ms: performance.now() - began }]);
      }
      const { rows: [held] } = await patient.query({ text: "SELECT COALESCE(max(extract(epoch FROM clock_timestamp() - xact_start)), 0) AS seconds FROM pg_stat_activity WHERE backend_xmin IS NOT NULL AND pid <> pg_backend_pid() AND application_name = 'pg_dump'" });
      longestHeldS = Math.max(longestHeldS, Number(held?.seconds));
      if (Date.now() - tablesAt >= tablesEveryMs) { tablesAt = Date.now(); await tables(`${label}: after ${((Date.now() - from) / 60_000).toFixed(1)} minutes`); }
      await pause(Math.max(1, from + tick * everyMs - Date.now()));
    }
    const to = Date.now();
    dueAt.push({ at: to, due: await dueNow() });
    const late = await stillWaiting(from);
    const unread = Number((await patient.query({ text: `SELECT count(*) AS count FROM ${readings} WHERE due_at_epoch_ms IS NOT NULL AND listed_at_epoch_ms < $1 AND process_instance_id <> ALL ($2::bytea[])`, values: [to - 10_000, [...silent].map((id) => Buffer.from(id))] })).rows[0]?.count);
    isLoading = false;
    await loading;
    await tables(`${label}: at the end`);
    await own.end();
    if (dump !== null) {
      dumpEndedAt ??= dump.isOver() ? Date.now() : null;
      tell(`${label}: the backup held its snapshot for ${longestHeldS.toFixed(0)} s as seen, and ended ${dumpEndedAt === null ? "not before the load" : `after ${((dumpEndedAt - from) / 60_000).toFixed(1)} minutes`}`);
      if (longestHeldS < backupFor * 0.8) unexpected.push(`the backup held its snapshot for ${longestHeldS.toFixed(0)} s only, ${String(backupFor)} were wanted`);
    }
    const wanted = perSecond * seconds;
    const read = seen.stored.filter(({ toldAt }) => toldAt !== null).length;
    const isOrdinary = arm === "ordinary" || withBackup;
    const isLoaded = told >= 0.95 * wanted && (!isOrdinary || (read >= 0.95 * wanted && unread <= 0.05 * wanted));
    bar(`L, ${label}, the load was there`, isLoaded, `${String(told)} of ${String(wanted)} steps were told and ${String(read)} readings of steps stored; ${String(unread)} waited for more than 10 s at the end; the load came at most ${latestTellingMs.toFixed(0)} ms at a time`);
    /** From told to stored for the steps told from `begin` on, with those that still wait. */
    const waitsFrom = (begin: number) => [...seen.stored.flatMap(({ toldAt, at: storedAt }) => toldAt === null || toldAt < begin ? [] : [storedAt - toldAt]), ...late.filter((waited) => to - waited >= begin)];
    tell(`${label}: from told to stored, the steps told in the course: ${shown(waitsFrom(from))}, of which ${String(late.length)} still waited at the end`);
    tell(`${label}: ${String(seen.unanswered)} questions unanswered; the Workers used ${(seen.cpuMs / 1_000).toFixed(0)} s of the processors, ${String(cpus().length)} of them for ${String(seconds)} s`);
    noteFailures(label, seen);

    const due = seen.listed.filter(({ what, at: listedAt }) => what === "due" && listedAt >= from && listedAt <= to);
    const slices = Array.from({ length: Math.floor((seconds * 1_000) / sliceMs) }, (_, index) => [from + index * sliceMs, from + (index + 1) * sliceMs] as const);
    const inSlice = (list: readonly Readonly<{ at: number; ms: number }>[], [begin, end]: readonly [number, number]) => list.filter((each) => each.at >= begin && each.at < end).map(({ ms }) => ms);
    const dumpFrom = from + backupFrom * 1_000;
    const isHeld = ([begin, end]: readonly [number, number]) => withBackup && begin < (dumpEndedAt ?? to) && end > dumpFrom;
    const sum = (numbers: readonly number[]) => numbers.reduce((total, each) => total + each, 0);
    const dueBy = (when: number) => dueAt.findLast(({ at: countedAt }) => countedAt <= when)?.due ?? dueAt[0]!.due;
    const places = slices.map((slice) => ({
      begins: dueBy(slice[0]), ends: dueBy(slice[1]), listsShare: sum(inSlice(due, slice)) / (4 * sliceMs),
      perSecond: seen.stored.filter(({ at: storedAt, toldAt }) => toldAt !== null && storedAt >= slice[0] && storedAt < slice[1]).length / (sliceMs / 1_000),
    }));
    for (const [index, { begins, ends, listsShare, perSecond: readEach }] of places.entries()) {
      const slice = slices[index]!;
      const waits = seen.stored.flatMap(({ toldAt, at: storedAt }) => toldAt === null || toldAt < from || storedAt < slice[0] || storedAt >= slice[1] ? [] : [storedAt - toldAt]);
      tell(`${label}: slice ${String(index + 1)}: ${String(begins)} were due at its beginning and ${String(ends)} at its end; ${readEach.toFixed(1)} readings of steps a second; lists of what is due took ${(100 * listsShare).toFixed(1)} % of the Workers' time; told in the course and stored in it: ${shown(waits)}`);
      for (const what of new Set(seen.listed.map((list) => list.what))) tell(`${label}: slice ${String(index + 1)}: list of ${what}: ${shown(inSlice(seen.listed.filter((list) => list.what === what), slice))}`);
    }
    for (const [index, slice] of slices.entries()) {
      for (const [what, list] of samples) tell(`${label}: slice ${String(index + 1)}${isHeld(slice) ? ", a backup runs in it" : ""}: asked beside the Workers: ${what}: ${shown(inSlice(list, slice))}`);
    }
    if (isOrdinary) {
      const judged = withBackup ? slices.filter(isHeld) : slices;
      const worst = Math.max(...judged.map((slice) => inSlice(due, slice).length === 0 ? Infinity : at(ascending(inSlice(due, slice)), 0.99)));
      bar(`${withBackup ? "a2" : "a1"}, ${label}, the list of what is due stays under 20 ms`, worst < 20, `in the worst of ${String(judged.length)} slices 99 of 100 took under ${worst.toFixed(1)} ms`);
      const [first, last] = [slices[0]!, slices.at(-1)!].map((slice) => inSlice(due, slice).length === 0 ? Infinity : at(ascending(inSlice(due, slice)), 0.5)) as [number, number];
      bar(`a3, ${label}, it does not grow with the time`, Number.isFinite(first) && last <= 2 * first + 1, `half under ${first.toFixed(1)} ms in the first slice and under ${last.toFixed(1)} ms in the last`);
      const most = at(ascending(waitsFrom(from)), 0.95);
      bar(`w, ${label}, 95 % of the steps are read within 10 s`, most <= 10_000, `95 % within ${most.toFixed(0)} ms`);
    }
    if (arm === "backlog") {
      const grew = places.flatMap(({ begins, ends }, index) => begins >= 1_000 && ends >= begins ? [`slice ${String(index + 1)} from ${String(begins)} to ${String(ends)}`] : []);
      bar(`d1, ${label}, the backlog falls all the time`, grew.length === 0, `from ${String(places[0]!.begins)} to ${String(places.at(-1)!.ends)}${grew.length === 0 ? "" : `; it grew in ${grew.join(", ")}`}`);
      const share = Math.max(...places.map(({ listsShare }) => listsShare));
      bar(`d2, ${label}, the lists of what is due cost at most a twentieth of the Workers' time`, share <= 0.05, `at most ${(100 * share).toFixed(1)} % in a slice`);
    }
    if (arm === "slow") {
      const isIn = (when: number) => when >= slowly.from && when < slowly.to;
      const most = Math.max(0, ...seen.most.filter(({ at: seenAt }) => isIn(seenAt)).map(({ asked }) => asked));
      bar(`e1, ${label}, one Worker asks at most 9 questions at once`, most <= 9, `${String(most)} at once while the answer took 1 s`);
      const [ended, readThen] = [sum(seen.endedForNothing.filter(({ at: endedAt }) => isIn(endedAt)).map(({ times }) => times)), seen.stored.filter(({ at: storedAt }) => isIn(storedAt)).length];
      bar(`e2, ${label}, no question is ended that would have been answered`, readThen > 0 && ended <= readThen / 100, `${String(ended)} were ended beside ${String(readThen)} readings`);
      const most95 = at(ascending(waitsFrom(from + 4 * sliceMs)), 0.95);
      bar(`e3, ${label}, 95 % of the steps told in the last third are read within 10 s`, most95 <= 10_000, `95 % within ${most95.toFixed(0)} ms`);
    }
  });
}

// ---- The course of the trial

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  const isFilled = await part("the fill", 9 * 60_000, async () => { await fill(toldColumn); return true; });
  if (isFilled === true) {
    if (kind === "course") {
      const arm = arms.find((each) => each === which);
      assert.ok(arm !== undefined, `no such arm: ${String(which)}`);
      await course(arm);
    } else if (kind === "cause") await cause(180);
    else if (kind === "piled") await piledUp(180, 100_000);
    else {
      await cause(6);
      await piledUp(6, 1_500);
      for (const arm of arms) await course(arm);
    }
  }
  for (const each of reported.slice(0, 40)) tell(`reported by the Workers: ${each}`);
  for (const each of unexpected.slice(0, 40)) tell(`UNEXPECTED: ${each}`);
  tell(`measured to its end; cut off or failed: ${cutOff.length === 0 ? "nothing" : cutOff.join(", ")}; unexpected: ${String(unexpected.length)}`);
  if (cutOff.length > 0 || unexpected.length > 0) process.exitCode = 1;
} finally {
  isLoading = false;
  for (const child of children) child.kill("SIGKILL");
  await patient.close();
  await target.drop();
  await source.drop();
}
// A part that was cut off may still wait for something, and nothing is left to do.
process.exit();
