/**
 * Whether the readings go on beside instances that get no answer, and beside an engine that is slow (`.github/recovery-silent.md` has the question, the parts and the bars).
 * usage: node recovery-silent.measure.ts try|together|full|row|slow|ordinary|outage|edges <open>, and the seconds that the whole may take. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { cpus } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime, platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { columnKey, dueReadingsSql, PostgresqlInstanceLookRepository, RecoveryCandidatePager } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { openLists } from "../support/open-lists.ts";
import { copyInstance, copyStored, tablesOfOne } from "../support/statement-plans.ts";
import type { Listed, Stored, WorkerReport, WorkerTask } from "./recovery-silent.worker.ts";

const [kind, openText, secondsText] = process.argv.slice(2);
const open = Number(openText);
assert.ok((kind === "try" || kind === "together" || kind === "full" || kind === "row" || kind === "slow" || kind === "ordinary" || kind === "outage" || kind === "edges") && open >= 2_000 && open % 7_919 !== 0);
const isTry = kind === "try";
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
const readings = "bpmn_platform.instance_readings";

const label = `${kind} ${String(open)} open`;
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

const source = migratedDatabase(baseUrl, "silent-source");
const target = migratedDatabase(baseUrl, "silent");
/** The product ends a statement after 5 seconds. Filling in and clearing up may take longer. */
const patient: PostgresqlRuntime = createPostgresqlRuntime({
  connectionString: target.connectionString, applicationName: "silent-patient", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: 310_000,
  statementTimeoutMs: 300_000, lockTimeoutMs: 120_000, idleInTransactionSessionTimeoutMs: 600_000,
});
const number = async (query: PostgresqlQuery): Promise<number> => Number((await patient.query(query)).rows[0]?.count);
/** Lets the program under test count what is due. */
const dueByProgram = async (): Promise<number> => {
  const text = `${dueReadingsSql("news")} UNION ${dueReadingsSql("again")}`;
  return (await new RecoveryCandidatePager().page(patient, { family: "count", text, key: columnKey("candidate_key") }, 1_000)).length;
};

// ---- The fill

async function fill(): Promise<void> {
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
        history_whole_until_epoch_ms = NULL, history_again_at_epoch_ms = NULL, schema_epoch = $1
      WHERE due_at_epoch_ms IS NOT NULL OR behind_since_epoch_ms IS NOT NULL OR history_again_at_epoch_ms IS NOT NULL OR schema_epoch <> $1`,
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

const dueNow = async (): Promise<number> =>
  await number({ text: `SELECT count(*) AS count FROM ${readings} WHERE due_at_epoch_ms BETWEEN 0 AND floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint` });
/** Those due without the silent ones, which are due only now and then and not before they are told of. */
const othersDue = async (): Promise<number> => Number((await target.runtime.query({
  text: `SELECT count(*) AS count FROM ${readings} WHERE due_at_epoch_ms BETWEEN 0 AND floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint AND process_instance_id <> ALL ($1::bytea[])`,
  values: [[...silent].map((id) => Buffer.from(id))],
})).rows[0]?.count);

/** So many others due at any time beside the silent ones, or the steps in a second. */
type Load = Readonly<{ alwaysDue: number }> | number;
let isLoading = false;
let told = 0;
let latestTellingMs = 0;

/** Tells of steps until `isLoading` ends. Each page counts from when it was wanted, so a late one shows. */
async function load(how: Load, tickMs: number): Promise<void> {
  const began = Date.now();
  let [sent, lookedAt] = [0, began];
  for (let tick = 1; isLoading; tick += 1) {
    const before = performance.now();
    const count = typeof how === "object" ? Math.max(0, how.alwaysDue - await othersDue()) : Math.floor((Date.now() - began) / 1_000 * how) - sent;
    await tellOfSteps(await nextIds(count));
    sent += count;
    told += count;
    if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
    latestTellingMs = Math.max(latestTellingMs, performance.now() - before);
    await pause(Math.max(1, began + tick * tickMs - Date.now()));
  }
}

// ---- The recovery Workers

/** As the product has them unless somebody sets them. */
const [places, questions] = [4, 80];
const children = new Set<ChildProcess>();
type Most = Readonly<{ at: number; asked: number; askedOfOthers: number }>;
type Seen = { stored: Stored[]; listed: Listed[]; unanswered: number; endedForNothing: { at: number; times: number }[]; most: Most[]; cpuMs: number; memoryMb: number; failures: Map<string, number>; askedTwice: number; asked: number };
const nothingSeen = (): Seen => ({ stored: [], listed: [], unanswered: 0, endedForNothing: [], most: [], cpuMs: 0, memoryMb: 0, failures: new Map(), askedTwice: 0, asked: 0 });
const mostAskedOf = ({ most }: Seen): string => `at most ${String(Math.max(0, ...most.map(({ asked }) => asked)))} questions of one Worker at once, ${String(Math.max(0, ...most.map(({ askedOfOthers }) => askedOfOthers)))} without the instances that never answer`;

async function startWorkers(workers: number, questionsAtMost: number, seen: Seen): Promise<Readonly<{ tell: (message: object) => void; end: () => Promise<void> }>> {
  const own = await Promise.all(Array.from({ length: workers }, async (_, index) => {
    const task: WorkerTask = { connectionString: target.connectionString, places, questionsAtMost, number: index + 1 };
    const child = fork(fileURLToPath(new URL("recovery-silent.worker.ts", import.meta.url)), [JSON.stringify(task)]);
    children.add(child);
    const ended = new Promise<void>((resolve) => { child.once("exit", () => { children.delete(child); resolve(); }); });
    await new Promise<void>((resolve, reject) => {
      child.on("message", (report: WorkerReport) => {
        seen.stored.push(...report.stored);
        seen.listed.push(...report.listed);
        seen.unanswered += report.unanswered;
        seen.askedTwice += report.askedTwice;
        seen.asked += report.asked;
        if (report.endedForNothing > 0) seen.endedForNothing.push({ at: Date.now(), times: report.endedForNothing });
        seen.most.push({ at: Date.now(), asked: report.mostAsked, askedOfOthers: report.mostAskedOfOthers });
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
  name: string; workers: number; load: Load; seconds: number; silentOnes: number;
  /** So much later than the silent ones the load begins, so that the Workers take one of them after the other and nothing else. */
  aloneMs?: number;
  /** Without what lets a question leave its place: no more questions than places, as before. */
  isCureOut?: true;
}>;
type Result = Readonly<{ perSecond: number; waits: readonly number[]; fullPages: number }>;
const warmMs = isTry ? 3_000 : 8_000;
const inMs = (times: readonly number[], share: number): number => at(ascending(times), share);

async function measure({ name: plainName, workers, load: how, seconds, silentOnes, aloneMs = 0, isCureOut }: Part): Promise<Result | undefined> {
  const name = isCureOut === true ? `RED IS WANTED HERE, ${plainName}, no more questions than places` : plainName;
  return await part(name, (seconds + 120) * 1_000, async (): Promise<Result> => {
    silent.clear();
    await rested();
    const seen = nothingSeen();
    const own = await startWorkers(workers, isCureOut === true ? places : questions, seen);
    const fallSilent = async (): Promise<void> => {
      for (const id of await firstIds(silentOnes)) silent.add(id);
      own.tell({ silent: [...silent] });
      await pause(200);
      await tellOfSteps([...silent]);
    };
    if (aloneMs > 0) {
      await fallSilent();
      await pause(aloneMs);
    }
    [isLoading, latestTellingMs] = [true, 0];
    const began = Date.now();
    // What the load breaks off with is thrown where it is awaited, and until then it counts as handled.
    const loading = load(how, typeof how === "object" ? 100 : 250);
    loading.catch(() => undefined);
    if (aloneMs === 0) {
      await pause(warmMs);
      await fallSilent();
    }
    const [from, before] = [aloneMs > 0 ? began : Date.now(), busy()];
    await pause(seconds * 1_000);
    const [to, after] = [Date.now(), busy()];
    const unread = await stillWaiting(from);
    isLoading = false;
    await loading;
    await own.end();
    // Reports come once a second, so the last ones of the window came after its end.
    const inWindow = seen.stored.filter(({ at: storedAt }) => storedAt >= from && storedAt <= to);
    const waits = [...inWindow.flatMap(({ toldAt, at: storedAt }) => toldAt === null || toldAt < from ? [] : [storedAt - toldAt]), ...unread];
    const others = inWindow.filter(({ toldAt }) => toldAt !== null);
    const perSecond = others.length / ((to - from) / 1_000);
    tell(`${name}: ${perSecond.toFixed(1)} readings a second of the others, and ${String(inWindow.length - others.length)} of the turn`);
    tell(`${name}: from told to stored: ${shown(waits)}, of which ${String(unread.length)} still waited at the end`);
    tell(`${name}: ${String(seen.unanswered)} attempts unanswered in all, ${String(seen.endedForNothing.reduce((all, { times }) => all + times, 0))} of them about others; ${mostAskedOf(seen)}; processors ${(100 * (after.used - before.used) / (after.all - before.all)).toFixed(0)} % busy; the load came at most ${latestTellingMs.toFixed(0)} ms at a time`);
    for (const [what, each = []] of Object.entries(Object.groupBy(seen.listed.filter(({ at: listedAt }) => listedAt >= from && listedAt <= to), ({ what: list }) => list))) tell(`${name}: list of ${what}: ${shown(each.map(({ ms }) => ms))}`);
    const pages = seen.listed.filter(({ what, at: listedAt }) => what === "the news" && listedAt >= from && listedAt <= to);
    const fullPages = pages.filter(({ found }) => found >= 1_000).length;
    tell(`${name}: ${String(fullPages)} of ${String(pages.length)} pages of the news were full`);
    noteFailures(name, seen, isCureOut);
    if (others.length === 0 && isCureOut !== true) unexpected.push(`${name}: nothing was read`);
    const wanted = typeof how === "number" ? how * seconds : 0;
    if (waits.length < (isTry ? 0.85 : 0.95) * wanted) unexpected.push(`${name}: THE LOAD WAS NOT THERE, ${String(waits.length)} of ${String(wanted)} steps were told`);
    return { perSecond, waits, fullPages };
  });
}

/** Whether the others wait as the bar c4 permits it beside silent ones. */
function waitsAsWithout(name: string, none: Result | undefined, beside: Result | undefined, isCureOut = false): void {
  if (none === undefined || beside === undefined) return;
  const [most95, longest] = [inMs(beside.waits, 0.95) - inMs(none.waits, 0.95), inMs(beside.waits, 1) - inMs(none.waits, 1)];
  const isHeld = most95 <= 1_000 && longest <= 2_000;
  bar(isCureOut ? `${name}, RED IS WANTED HERE: without the cure they wait longer than the bar permits` : `${name}, the others wait hardly longer`, isHeld !== isCureOut, `95 % within ${String(most95)} ms more than with none silent, the longest ${String(longest)} ms more`);
}

// ---- 300 fall silent together

/** Once `full`, with more than a page of the news has; the cure of that has no setting that takes it out. */
async function together(seconds: number, isFull = false): Promise<void> {
  const parts: readonly (readonly [string, Load])[] = isFull ? [["f1", { alwaysDue: 900 }]] : [["c2", { alwaysDue: 600 }], ["c4", 33]];
  for (const [name, how] of parts) {
    const loaded = typeof how === "object" ? `${String(how.alwaysDue)} always due` : `${String(how)} steps a second`;
    const common = { workers: 2, load: how, seconds };
    const none = await measure({ ...common, name: `none silent, ${loaded}`, silentOnes: 0 });
    for (const isCureOut of isFull ? [false] : [false, true]) {
      const beside = await measure({ ...common, name: `300 silent, ${loaded}`, silentOnes: 300, ...(isCureOut ? { isCureOut } : {}) });
      if (none === undefined || beside === undefined) continue;
      if (isFull && beside.fullPages === 0) unexpected.push(`${name}: THE CASE WAS NOT THERE, no page was full`);
      if (typeof how === "number") { waitsAsWithout(name, none, beside, isCureOut); continue; }
      const isHeld = beside.perSecond >= none.perSecond * 6 / 7;
      bar(isCureOut ? `${name}, RED IS WANTED HERE: without the cure the others are read less than the bar asks` : `${name}, the others are read nearly as often`, isHeld !== isCureOut, `${beside.perSecond.toFixed(1)} a second against ${none.perSecond.toFixed(1)} with none silent`);
    }
  }
}

/** How often a Worker asks for the next page while nobody answers, with more due than a page has. */
async function pagesForNobody(count: number, minutes: number, minuteMs: number): Promise<void> {
  const name = `one Worker, ${String(count)} due, the engine answers nobody for ${String(minutes)} times ${String(minuteMs / 1_000)} s`;
  await part(name, minutes * minuteMs + 120_000, async () => {
    silent.clear();
    await rested();
    await tellAtOnce(count);
    const due = await dueNow();
    const seen = nothingSeen();
    const own = await startWorkers(1, questions, seen);
    own.tell({ isMute: true });
    const from = Date.now();
    await pause(minutes * minuteMs);
    await own.end();
    const asked = Array.from({ length: minutes }, (_, minute) => seen.listed.filter(({ what, at: listedAt }) => what === "the news" && listedAt >= from + minute * minuteMs && listedAt < from + (minute + 1) * minuteMs));
    if (due < count || seen.unanswered === 0 || asked[0]!.every(({ found }) => found < 1_000)) unexpected.push(`${name}: THE CASE WAS NOT THERE, ${String(due)} were due and ${String(seen.unanswered)} questions unanswered`);
    bar("f2, while nobody answers the next page is asked for at most 16 times a minute", asked.every(({ length }) => length <= 16), `${asked.map(({ length }) => String(length)).join(", ")} times, ${shown(asked.flat().map(({ ms }) => ms))}; ${mostAskedOf(seen)}`);
    noteFailures(name, seen, true);
  });
}

// ---- 300 silent ones, one after the other in one Worker, and an engine that answers nobody

async function inARow(seconds: number, aloneMs: number): Promise<void> {
  const perSecond = 15;
  const common = { workers: 1, load: perSecond, seconds, aloneMs };
  const none = await measure({ ...common, name: `one Worker, none silent, ${String(perSecond)} steps a second`, silentOnes: 0 });
  for (const isCureOut of [false, true]) {
    const beside = await measure({ ...common, name: `one Worker, 300 silent in a row and then ${String(perSecond)} steps a second`, silentOnes: 300, ...(isCureOut ? { isCureOut } : {}) });
    waitsAsWithout("r", none, beside, isCureOut);
  }
}

async function nobody(usualS: number, muteS: number, afterS: number): Promise<void> {
  const name = "one Worker, the engine answers nobody for a while";
  await part(name, (usualS + muteS + afterS + 120) * 1_000, async () => {
    silent.clear();
    await rested();
    const seen = nothingSeen();
    const own = await startWorkers(1, questions, seen);
    isLoading = true;
    const loading = load(15, 250);
    loading.catch(() => undefined);
    await pause(usualS * 1_000);
    const from = Date.now();
    own.tell({ isMute: true });
    await pause(muteS * 1_000);
    const to = Date.now();
    own.tell({ isMute: false });
    await pause(afterS * 1_000);
    const late = await stillWaiting(from);
    isLoading = false;
    await loading;
    const ended = Date.now();
    await own.end();
    const most = Math.max(0, ...seen.most.filter(({ at: seenAt }) => seenAt >= from && seenAt <= to + 1_000).map(({ asked }) => asked));
    bar("n1, one Worker asks an engine that answers nobody at most 24 questions at once", most <= 24, `${String(most)} at once`);
    // The last third, as what piled up meanwhile is read first.
    const begin = to + afterS * 1_000 * 2 / 3;
    const waits = [...seen.stored.flatMap(({ toldAt, at: storedAt }) => toldAt === null || toldAt < begin ? [] : [storedAt - toldAt]), ...late.filter((waited) => ended - waited >= begin)];
    bar("n2, once it answers again the steps are read in time", waits.length > 0 && inMs(waits, 0.95) <= 10_000, `of the steps told in the last third after it ${shown(waits)}`);
    tell(`${name}: ${String(seen.unanswered)} attempts unanswered; ${String(late.length)} steps waited at the end`);
    // Every attempt of the silence is one without an answer, so failures are wanted in it.
    noteFailures(name, seen, true);
  });
}

// ---- After an outage, and the edges

const mostIn = ({ most }: Seen, from: number, to: number): number => Math.max(0, ...most.filter(({ at: seenAt }) => seenAt >= from && seenAt <= to + 1_000).map(({ asked }) => asked));
/** Tells of `count` steps at once, as many on a page as the engine's list has. */
async function tellAtOnce(count: number): Promise<void> {
  for (let left = count; left > 0; left -= 500) await tellOfSteps(await nextIds(Math.min(500, left)));
}

async function outage(count: number, muteS: number, mostS: number): Promise<void> {
  const name = `one Worker, ${String(count)} due, the engine answers nobody for ${String(muteS)} s and then again`;
  await part(name, (muteS + mostS + 120) * 1_000, async () => {
    silent.clear();
    await rested();
    const seen = nothingSeen();
    const own = await startWorkers(1, questions, seen);
    own.tell({ isMute: true });
    await pause(200);
    const began = Date.now();
    await tellAtOnce(count);
    isLoading = true;
    // No step more, only a look at the engine's list now and then.
    const loading = load(0, 1_000);
    loading.catch(() => undefined);
    await pause(muteS * 1_000);
    const from = Date.now();
    own.tell({ isMute: false });
    while ((await stillWaiting(began)).length > 0 && Date.now() - from < mostS * 1_000) await pause(250);
    const left = (await stillWaiting(began)).length;
    isLoading = false;
    await loading;
    await own.end();
    const readAfter = ascending(seen.stored.filter(({ toldAt, at: storedAt }) => toldAt !== null && storedAt >= from).map(({ at: storedAt }) => storedAt - from));
    tell(`${name}: ${String(seen.unanswered)} questions unanswered, ${mostAskedOf(seen)}`);
    bar("o1, after the outage all are read within 56 s", left === 0 && readAfter.length >= count && at(readAfter, 1) <= 56_000, `${String(readAfter.length)} read and ${String(left)} left, half within ${String(at(readAfter, 0.5))} ms, the last after ${String(at(readAfter, 1))} ms`);
    bar("o2, one Worker asks the silent engine at most 24 questions at once", mostIn(seen, began, from) <= 24, `${String(mostIn(seen, began, from))} at once`);
    noteFailures(name, seen, true);
  });
}

async function edges(count: number, seconds: number): Promise<void> {
  const name = "one Worker, an engine with one thread that answers 5 questions a second in an order by chance";
  await part(name, (seconds + 120) * 1_000, async () => {
    silent.clear();
    await rested();
    const seen = nothingSeen();
    const own = await startWorkers(1, questions, seen);
    own.tell({ threadMs: 200 });
    await pause(200);
    await tellAtOnce(count);
    const from = Date.now();
    await pause(seconds * 1_000);
    const to = Date.now();
    const read = seen.stored.filter(({ at: storedAt }) => storedAt >= from && storedAt <= to).length;
    await own.end();
    if (read === 0) unexpected.push(`${name}: nothing was read`);
    bar("k1, one Worker asks it at most 35 questions at once", read > 0 && mostIn(seen, from, to) <= 35, `${String(mostIn(seen, from, to))} at once, ${String(read)} read, ${String(seen.unanswered)} questions timed out`);
    noteFailures(name, seen, true);
  });
  for (const workers of [1, 2]) {
    const slow = `${String(workers)} Worker${workers === 1 ? "" : "s"}, 33 steps a second, the list of the news takes 300 ms longer`;
    await part(slow, (seconds + 120) * 1_000, async () => {
      silent.clear();
      await rested();
      const seen = nothingSeen();
      const own = await startWorkers(workers, questions, seen);
      own.tell({ listDelayMs: 300 });
      [isLoading, latestTellingMs] = [true, 0];
      const loading = load(33, 250);
      loading.catch(() => undefined);
      await pause(seconds * 1_000);
      isLoading = false;
      await loading;
      await own.end();
      const figures = `${String(seen.askedTwice)} of ${String(seen.asked)} questions were about an instance that the same Worker had read for the same step in the 5 s before; ${String(seen.stored.filter(({ toldAt }) => toldAt !== null).length)} readings of steps, from told to stored: ${shown(seen.stored.flatMap(({ toldAt, at: storedAt }) => toldAt === null ? [] : [storedAt - toldAt]))}`;
      tell(`${slow}: ${figures}; ${String(seen.stored.filter(({ toldAt }) => toldAt === null).length)} readings found no step, those of the turn among them`);
      if (seen.asked < (isTry ? 0.5 : 0.9) * 33 * seconds) unexpected.push(`${slow}: THE LOAD WAS NOT THERE, ${String(seen.asked)} questions`);
      if (workers === 1) bar("t1, one Worker, a slow list of the news has no instance read twice", seen.askedTwice <= seen.asked / 100, figures);
      noteFailures(slow, seen);
    });
  }
}

// ---- The course

async function course(arm: "ordinary" | "slow"): Promise<void> {
  const isSlowArm = arm === "slow";
  const [perSecond, sliceMs, sliceCount] = isTry ? [isSlowArm ? 25 : 33, 12_000, 4] : isSlowArm ? [50, 300_000, 4] : [67, 180_000, 4];
  const seconds = sliceCount * sliceMs / 1_000;
  await part(`${arm}: the course of ${String(seconds)} s with ${String(perSecond)} steps a second`, (seconds + 180) * 1_000, async () => {
    silent.clear();
    await rested();
    for (const id of await firstIds(20)) silent.add(id);
    const seen = nothingSeen();
    const own = await startWorkers(4, questions, seen);
    own.tell({ silent: [...silent] });
    await pause(200);
    await tellOfSteps([...silent]);
    [isLoading, told, latestTellingMs] = [true, 0, 0];
    const from = Date.now();
    const loading = load(perSecond, 1_000);
    loading.catch(() => undefined);
    // The second slice, as it really began and ended.
    const slowly = { from: from + sliceMs, to: from + 2 * sliceMs };
    for (const [answerMs, when] of isSlowArm ? [[1_000, "from"], [60, "to"]] as const : []) {
      await pause(slowly[when] - Date.now());
      tell(`${arm}: ${String(await dueNow())} are due as the engine begins to answer after ${String(answerMs)} ms`);
      own.tell({ answerMs });
      slowly[when] = Date.now();
    }
    await pause(from + seconds * 1_000 - Date.now());
    const to = Date.now();
    const late = await stillWaiting(from);
    isLoading = false;
    await loading;
    await own.end();
    const wanted = perSecond * seconds;
    const read = seen.stored.filter(({ toldAt }) => toldAt !== null).length;
    bar(`L, ${arm}, the load was there`, told >= 0.95 * wanted && (isSlowArm || read >= 0.95 * wanted), `${String(told)} of ${String(wanted)} steps were told and ${String(read)} readings of steps stored; the load came at most ${latestTellingMs.toFixed(0)} ms at a time`);
    /** From told to stored for the steps told from `begin` on, with those that still wait. */
    const waitsFrom = (begin: number) => [...seen.stored.flatMap(({ toldAt, at: storedAt }) => toldAt === null || toldAt < begin ? [] : [storedAt - toldAt]), ...late.filter((waited) => to - waited >= begin)];
    tell(`${arm}: from told to stored, the steps told in the course: ${shown(waitsFrom(from))}, of which ${String(late.length)} still waited at the end`);
    tell(`${arm}: ${String(seen.unanswered)} questions unanswered; ${mostAskedOf(seen)}; the Workers used ${(seen.cpuMs / 1_000).toFixed(0)} s of the processors, ${String(cpus().length)} of them for ${String(seconds)} s, and ${seen.memoryMb.toFixed(0)} MB`);
    noteFailures(arm, seen);
    const slices = Array.from({ length: sliceCount }, (_, index) => {
      const [begin, end] = [from + index * sliceMs, from + (index + 1) * sliceMs];
      const listed = Object.groupBy(seen.listed.filter(({ at: listedAt }) => listedAt >= begin && listedAt < end), ({ what }) => what);
      const inSlice = seen.stored.filter(({ at: storedAt, toldAt }) => toldAt !== null && storedAt >= begin && storedAt < end);
      tell(`${arm}: slice ${String(index + 1)}: ${(inSlice.length / (sliceMs / 1_000)).toFixed(1)} readings of steps a second, ${shown(inSlice.map(({ toldAt, at: storedAt }) => storedAt - toldAt!))}`);
      for (const [what, each = []] of Object.entries(listed)) tell(`${arm}: slice ${String(index + 1)}: list of ${what}: ${shown(each.map(({ ms }) => ms))}`);
      const news = (listed["the news"] ?? []).map(({ ms }) => ms);
      return { half: news.length === 0 ? Infinity : inMs(news, 0.5), most99: news.length === 0 ? Infinity : inMs(news, 0.99) };
    });
    if (isSlowArm) {
      const isIn = (when: number) => when >= slowly.from && when < slowly.to;
      const most = Math.max(0, ...seen.most.filter(({ at: seenAt }) => isIn(seenAt)).map(({ askedOfOthers }) => askedOfOthers));
      bar("e1, slow, one Worker asks at most 12 questions at once about instances that answer", most <= 12, `${String(most)} at once while the answer took 1 s`);
      const [ended, readThen] = [seen.endedForNothing.filter(({ at: endedAt }) => isIn(endedAt)).reduce((all, { times }) => all + times, 0), seen.stored.filter(({ at: storedAt }) => isIn(storedAt)).length];
      bar("e2, slow, hardly a question is ended that would have been answered", readThen > 0 && ended <= readThen / 100, `${String(ended)} were ended beside ${String(readThen)} readings`);
      const most95 = inMs(waitsFrom(from + (sliceCount - 1) * sliceMs), 0.95);
      bar("e3, slow, 95 % of the steps told in the last quarter are read within 10 s", most95 <= 10_000, `95 % within ${most95.toFixed(0)} ms`);
      return;
    }
    const worst = Math.max(...slices.map(({ most99 }) => most99));
    bar("a1, ordinary, the list of the news stays under 20 ms", worst < 20, `in the worst of ${String(slices.length)} slices 99 of 100 took under ${worst.toFixed(1)} ms`);
    const halves = slices.map(({ half }) => half);
    bar("a3, ordinary, it does not grow with the time", halves.every((half) => Number.isFinite(half) && half <= 2 * halves[0]! + 1), `half under ${halves.map((half) => half.toFixed(1)).join(", ")} ms in the slices`);
    const waits = waitsFrom(from);
    bar("w, ordinary, the steps are read as fast as with the sketch", inMs(waits, 0.95) <= 1_600 && inMs(waits, 1) <= 10_000, shown(waits));
  });
}

// ---- The course of the trial

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  const isFilled = await part("the fill", 9 * 60_000, async () => { await fill(); return true; });
  if (isFilled === true) {
    switch (kind) {
      case "together": await together(150); break;
      case "full":
        await together(150, true);
        await pagesForNobody(5_000, 3, 60_000);
        break;
      case "row":
        await inARow(180, 3_000);
        await nobody(30, 60, 240);
        break;
      case "slow": case "ordinary": await course(kind); break;
      case "outage": await outage(900, 600, 150); break;
      case "edges": await edges(2_500, 120); break;
      case "try":
        await together(8);
        await together(8, true);
        await pagesForNobody(2_000, 2, 10_000);
        await inARow(10, 2_000);
        await nobody(5, 10, 15);
        await outage(100, 20, 60);
        await edges(300, 10);
        await course("ordinary");
        await course("slow");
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
