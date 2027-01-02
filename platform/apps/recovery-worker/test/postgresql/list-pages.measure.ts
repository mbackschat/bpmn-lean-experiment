/**
 * Whether the list as it is after the cure lets four processors carry 450,000 open instances (`.github/list-pages.md` has the question, the parts, the bars and what each result means).
 * usage: node list-pages.measure.ts try|large <open> <ended> <seconds that the whole may take>. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { cpus } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { isOpenSql, PostgresqlInstanceLookRepository, recordPage } from "@bpmn-lean/platform-recovery-runtime";

import { copyStored, migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { copyInstance, tablesOfOne } from "../support/statement-plans.ts";
import type { Claim, Claimed, FreeTask } from "./list-pages.claims.ts";
import type { DoerMessage, DoerReport } from "./list-pages.doer.ts";
import { groupOf, readingOver, templates } from "./list-pages.engine.ts";
import { ProcessorUse } from "./list-pages.processors.ts";
import type { Use } from "./list-pages.processors.ts";
import { operations, places, users } from "./list-pages.server.ts";
import type { ListForm, Look, Person, Purpose, ServerReport, ServerTask, Taken } from "./list-pages.server.ts";
import { WaitSampler } from "./list-pages.waits.ts";
import type { Waits } from "./list-pages.waits.ts";
import type { Reason, WorkerMessage, WorkerReport, WorkerTask } from "./list-pages.worker.ts";

const [kind, openText, endedText, secondsText] = process.argv.slice(2);
const [open, ended] = [Number(openText), Number(endedText)];
assert.ok(["try", "large"].includes(kind!) && open >= 9_000 && open % templates === 0 && ended >= 1_000);
const isTry = kind === "try";
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
/** So many instances each template stands for. */
const each = open / templates;
const [readingsASecond, maxAgeMs] = [80, 60_000];
/** One has four places, and each of them is taken for about 80 ms by a reading whose answer takes 60 ms. So one Worker stores at most about 50 a second. */
const recoveryWorkers = 3;
/** So many free tasks are claimed a second through the connections of the server that the people look at. */
const claimsASecond = 5;

const label = `${kind} ${String(open)} open`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => {
  console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}${short.length > shortBefore ? " (TOO LITTLE was done beside it, so it decides nothing)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`);
};
const inMs = (times: readonly number[], share: number): number => times.toSorted((a, b) => a - b)[Math.min(times.length - 1, Math.floor(times.length * share))] ?? 0;
const shown = (times: readonly number[]): string => times.length === 0 ? "none"
  : `half under ${inMs(times, 0.5).toFixed(1)} ms, 95 % under ${inMs(times, 0.95).toFixed(1)} ms, 99 % under ${inMs(times, 0.99).toFixed(1)} ms, longest ${inMs(times, 1).toFixed(1)} ms (${String(times.length)})`;
/** Whether 99 of 100 are within `mostMs`. Of fewer than 100 all have to be. */
const isWithin = (times: readonly number[], mostMs: number): boolean => times.length > 0 && inMs(times, 0.99) <= mostMs;

/** From here on a time of this computer may be that of waiting for a processor. */
const fullFrom = 0.7;
/** A bar for times that other programs of the trial can hold up. Where it falls on a full computer it falls. */
function timeBar(name: string, times: readonly number[], mostMs: number, use: Use): void {
  const holds = isWithin(times, mostMs);
  const busy = use.share + use.steal;
  const isFull = busy > fullFrom;
  bar(name, holds, `${shown(times)}; the processors were used to ${(100 * busy).toFixed(0)} %${holds ? "" : isFull ? `. ON A FULL COMPUTER: this is the time of ${String(use.processors)} processors that had more to do, and not of the statement alone` : ""}`);
}

const children = new Set<ChildProcess>();
/** What each child is for, by its number. */
const purposesOfChildren = new Map<number, string>([[process.pid, "the trial itself"]]);
let isLoading = false;
const cutOff: string[] = [];
/** What makes the numbers of a part worthless: a step of it that did not run at all, books that do not agree, or a program that ended by itself. Only that keeps the large job from beginning. */
const worthless: Readonly<{ part: string; what: string }>[] = [];
/** What came out otherwise than hoped, as a claim that took too long. It is an answer and holds nothing back. */
const results: string[] = [];
let partNow = "the fill";
const unexpected = { push: (...all: readonly string[]): void => { for (const what of all) worthless.push({ part: partNow, what }); } };
/** Parts in which less was done than was meant, which depends on how much the computer can do. Their times say nothing about the bars, and the large parts begin all the same. */
const short: string[] = [];
/** How many such there were before this part. */
let shortBefore = 0;
/** One part under its own limit of time. What it has told stands, and the next one goes on. */
async function part<Result>(name: string, limitMs: number, run: () => Promise<Result>): Promise<Result | undefined> {
  // A program that ends in the pause before a part is missing in the part.
  partNow = name.replace("what came before ", "");
  const limit = Math.min(limitMs, endsAt - Date.now() - 15_000);
  if (limit < 20_000) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: no time is left for it`);
    return undefined;
  }
  const began = Date.now();
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([run(), new Promise<never>((_, reject) => { timer = setTimeout(() => { reject(new Error(`cut off after ${(limit / 1_000).toFixed(0)} s`)); }, limit); })]);
  } catch (error) {
    cutOff.push(name);
    tell(`PART NOT MEASURED, ${name}: ${String(error instanceof Error ? error.stack : error).slice(0, 900)}`);
    for (const child of children) child.kill("SIGKILL");
    isLoading = false;
    return undefined;
  } finally {
    clearTimeout(timer);
    tell(`${name} took ${((Date.now() - began) / 1_000).toFixed(0)} s`);
  }
}

const source = migratedDatabase(baseUrl, "pages-source");
const target = migratedDatabase(baseUrl, "pages");
const connect = (name: string, maxConnections: number, longestMs: number): PostgresqlRuntime => createPostgresqlRuntime({
  connectionString: target.connectionString, applicationName: name, maxConnections, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: longestMs, statementTimeoutMs: longestMs,
  lockTimeoutMs: Math.min(longestMs, 2_000), idleInTransactionSessionTimeoutMs: 1_800_000,
});
/** The product ends a statement after 5 seconds. Filling in may take longer. */
const patient = connect("pages-patient", 4, 900_000);
/** What stores through the product's writers. */
const product = connect("pages-product", 16, 5_000);
/** Each kind of program has a name of its own in the database, so that PostgreSQL's counts of the statements tell whose they are. */
const roles = ["worker", "people", "doer"] as const;
type Role = typeof roles[number];
const connectionOf = (role: Role): string => {
  const url = new URL(target.connectionString);
  [url.username, url.password] = [`trial_${role}`, "trial"];
  return url.href;
};
const statistics = createPostgresqlRuntime({
  connectionString: baseUrl, applicationName: "pages-statistics", maxConnections: 1, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: 30_000, statementTimeoutMs: 30_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 30_000,
});
async function makeRoles(): Promise<void> {
  for (const role of roles) await statistics.query({ text: `DROP ROLE IF EXISTS trial_${role}` });
  for (const role of roles) await statistics.query({ text: `CREATE ROLE trial_${role} LOGIN SUPERUSER PASSWORD 'trial'` });
}
/** Lets PostgreSQL count every statement from now on. Its module comes with its image and is there on this branch alone. */
async function countStatements(): Promise<void> {
  try {
    await statistics.query({ text: "SELECT pg_stat_statements_reset()" });
  } catch (error: unknown) {
    results.push(`THE STATEMENTS ARE NOT COUNTED: ${String(error).slice(0, 300)}`);
  }
}
/** Which statements took the time of each program, the dearest first: how long PostgreSQL carried them out, with what it waited for a processor, and how long it planned them. */
async function tellStatements(name: string, seconds: number, most = 14): Promise<void> {
  const { rows } = await statistics.query({
    text: `SELECT role.rolname::text AS role, stated.query, sum(stated.calls) AS calls, sum(stated.total_exec_time) AS ran, sum(stated.total_plan_time) AS planned, sum(stated.plans) AS plans, max(stated.max_exec_time) AS longest, sum(stated.rows) AS rows,
        sum(stated.shared_blks_hit + stated.shared_blks_read) AS pages, sum(stated.shared_blks_read) AS read
      FROM pg_stat_statements AS stated JOIN pg_roles AS role ON role.oid = stated.userid JOIN pg_database AS own ON own.oid = stated.dbid
      WHERE own.datname = $1 GROUP BY role.rolname, stated.query ORDER BY sum(stated.total_exec_time + stated.total_plan_time) DESC`,
    values: [new URL(target.connectionString).pathname.slice(1)],
  });
  for (const [role = "", own = []] of Object.entries(Object.groupBy(rows, ({ role }) => String(role)))) {
    const sum = (column: string, of = own): number => of.reduce((all, row) => all + Number(row[column]), 0);
    tell(`${name}: statements of ${role}: ${((sum("ran") + sum("planned")) / 1_000).toFixed(1)} s in ${seconds.toFixed(0)} s, of them ${(sum("planned") / 1_000).toFixed(1)} s to plan, in ${String(sum("calls"))} calls of ${String(own.length)} statements`);
    for (const row of own.slice(0, 2 * most)) {
      const calls = Number(row.calls);
      const [ran, planned] = [Number(row.ran), Number(row.planned)];
      tell(`${name}: ${role}: ${((ran + planned) / 1_000).toFixed(1)} s, ${String(calls)} calls, each ${(ran / calls).toFixed(2)} ms, the longest ${Number(row.longest).toFixed(0)}, and ${(planned / calls).toFixed(2)} ms to plan, ${String(row.plans)} plans (${(100 * Math.max(0, 1 - Number(row.plans) / calls)).toFixed(0)} % of the calls took a plan that was there), ${(Number(row.rows) / calls).toFixed(1)} rows, ${(Number(row.pages) / calls).toFixed(0)} pages, ${(Number(row.read) / calls).toFixed(1)} not in memory: ${
        String(row.query).replaceAll(/\s+/gu, " ").replaceAll("bpmn_platform.", "").trim().slice(0, 230)}`);
    }
  }
}
const count = async (text: string): Promise<number> => Number((await patient.query({ text })).rows[0]?.count);

/** Who uses the processors from now on, until it is stopped and told. */
function watch(): ProcessorUse {
  return new ProcessorUse(() => purposesOfChildren, async () => {
    const { rows } = await patient.query({ text: "SELECT pid, COALESCE(NULLIF(application_name, ''), backend_type) AS name FROM pg_stat_activity" });
    return new Map(rows.map(({ pid, name }) => [Number(pid), String(name).replace(/-\d+$/u, "")]));
  });
}
function tellUse(name: string, { share, steal, processors, programs, memory }: Use): void {
  const busy = programs.filter(([, used]) => used >= 0.005);
  tell(`${name}: of ${String(processors)} processors ${(100 * share).toFixed(0)} % were used, which is ${(share * processors).toFixed(2)}, and ${(100 * steal).toFixed(1)} % were taken from the computer; in parts of one processor: ${busy.map(([program, used]) => `${program} ${used.toFixed(2)}`).toString()}`);
  tell(`${name}: the most memory of its own that one connection had: ${memory.map(([program, most, processes]) => `${program} ${most.toFixed(1)} MB (${String(processes)} at the same time)`).toString()}`);
}

// ---- The fill

const registrations = ["operate_process_instances", "work_processes"] as const;
const nameOf = (template: number, number: number): string => `t${String(template).padStart(2, "0")}-${String(number)}`;
/** The instances of all templates, those with the same number beside each other, as they were registered: `place` begins with 0. */
const idAt = (place: number): string => nameOf(place % templates, Math.floor(place / templates));
const rare = 10;
/** So many registrations are gone without a word, which the program under test has to find. */
const lost = 3;

/**
 * As `copyInstance`, of all templates at once: their copies stand in turns beside each other, in the population and on the disk, or the tasks of a page would lie
 * together as they never do.
 */
async function copyTemplates(first: number, last: number, behind: number): Promise<void> {
  const [own, copied] = ["convert_from(process_instance_id, 'UTF8')", "left(convert_from(process_instance_id, 'UTF8'), -1) || number"];
  const inText = (column: string) => `replace(${column}, ${own}, ${copied})`;
  const keyText = (column: string) => `to_json(${inText(`convert_from(${column}, 'UTF8')`)})::text`;
  await patient.transaction(async (session) => {
    await session.query({ text: "SET LOCAL session_replication_role = replica" });
    for (const table of tablesOfOne) {
      const { rows } = await session.query({
        text: `SELECT column_name::text AS name, data_type::text AS type FROM information_schema.columns
          WHERE table_schema = 'bpmn_platform' AND table_name = $1 AND is_identity = 'NO' AND is_generated = 'NEVER' ORDER BY ordinal_position`,
        values: [table],
      });
      const columns = rows.map(({ name: column, type }): readonly [string, string] => {
        const name = String(column);
        if (name === "shown_hash") {
          return [name, `sha256(convert_to('[' || ${keyText("process_instance_id")} || ',' || ${keyText("task_process_instance_id")} || ',' || ${keyText("element_id")} || ',' || activation || ',' || ${keyText("group_id")}
            || ',' || COALESCE(${keyText("named_person")}, 'null') || ']' || ${inText("shown_json")}, 'UTF8'))`];
        }
        if (name === "population_ordinal" || name === "place") return [name, `${name} + number * ${String(templates)} + ${String(behind)}`];
        if (type === "bytea") return [name, `CASE WHEN position(process_instance_id IN ${name}) > 0 THEN convert_to(${inText(`convert_from(${name}, 'UTF8')`)}, 'UTF8') ELSE ${name} END`];
        return [name, type === "text" ? inText(name) : name];
      });
      await session.query({
        text: `INSERT INTO bpmn_platform.${table} (${columns.map(([name]) => name).toString()})
          SELECT ${columns.map(([, value]) => value).toString()} FROM bpmn_platform.${table}, generate_series($1::bigint, $2::bigint) AS number
          WHERE process_instance_id = ANY ($3::bytea[]) ORDER BY number, process_instance_id`,
        values: [first, last, Array.from({ length: templates }, (_, template) => Buffer.from(nameOf(template, 0)))],
      });
    }
  });
}

async function fill(): Promise<void> {
  await source.createMigrated();
  const { lists, readOnce } = readingOver(source.runtime, (id) => [{ activation: 1, group: groupOf(id) }]);
  const all = Array.from({ length: templates }, (_, template) => nameOf(template, 0));
  await lists.start(...all, "past-0", "r0-0");
  await lists.turn();
  for (const id of [...all, "r0-0"]) await readOnce(id);
  assert.equal(await lists.look(), null);
  await lists.turn();
  assert.deepEqual([await lists.turn(), lists.reported], [[], []], "the instances that are copied have to be at rest");
  for (const id of [...all, "r0-0"]) await readOnce(id);
  await target.createMigrated();
  await makeRoles();
  // Of the ended one only its registrations stay, and the open ones come behind all that ended.
  await source.runtime.query({ text: "DELETE FROM bpmn_platform.instance_readings WHERE process_instance_id = 'past-0'::bytea" });
  await copyStored(source.runtime, patient, [...tablesOfOne, "operate_incident_snapshot_control", "work_snapshot_control", "instance_look"]);
  await seedInPortions({ first: 1, last: ended - 1 }, async (first, last) => { await copyInstance(patient, "past-0", first, last, 10, registrations); });
  await seedInPortions({ first: 1, last: each - 1, rowsEach: templates }, async (first, last) => { await copyTemplates(first, last, ended + 50); });
  await copyInstance(patient, "r0-0", 1, rare - 1, open + ended + 100);
  const head = open + ended + 1_000;
  for (const [control, table] of [["work_snapshot_control", registrations[1]], ["operate_incident_snapshot_control", registrations[0]]] as const) {
    await patient.query({ text: `UPDATE bpmn_platform.${control} SET population_head = ${String(head)}, settled_losses = ${String(head - lost)} - (SELECT count(*) FROM bpmn_platform.${table})` });
  }
  const holder = "convert_to('person-' || (place / 100 % 200), 'UTF8')";
  await patient.transaction(async (session) => {
    await session.query({
      text: `INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id)
        SELECT process_instance_id, task_process_instance_id, element_id, activation, 1, ${holder} FROM bpmn_platform.work_open_tasks WHERE place % 100 = 8`,
    });
    await session.query({ text: `UPDATE bpmn_platform.work_open_tasks SET holder = ${holder} WHERE place % 100 = 8` });
  });
  for (const table of [...tablesOfOne, "work_claims", "instance_look"]) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  await keepLook();
  const wanted = open + rare;
  const [openNow, endedNow, tasksNow, dueNow] = [
    await count("SELECT count(*) AS count FROM bpmn_platform.open_instances"), await count("SELECT count(*) AS count FROM bpmn_platform.work_processes WHERE observation = 'closed'"),
    await count("SELECT count(*) AS count FROM bpmn_platform.work_open_tasks"), await count("SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL"),
  ];
  assert.ok(openNow === wanted && endedNow === ended && tasksNow === wanted && dueNow === 0,
    `THE FILL IS WRONG, nothing was measured: ${String(openNow)} open and ${String(tasksNow)} tasks for ${String(wanted)}, ${String(endedNow)} ended for ${String(ended)}, ${String(dueNow)} due`);
  // The program under test itself says what it finds: whoever has the group of ten sees these ten, and everybody else a whole page.
  const report = await serve("new", 6, [], [people[0]!, people[2]!, { id: "nobody", groups: ["group-rare"] }]);
  const tasks = report.looks.map(({ tasks }) => tasks).toSorted((one, other) => one - other);
  assert.ok(tasks[0] === rare && tasks.at(-1) === 100 && report.failures.length === 0, `THE FILL IS WRONG, nothing was measured: the list shows ${JSON.stringify(tasks)} tasks, failures ${JSON.stringify(report.failures)}`);
  const { rows: [sizes] } = await patient.query({
    text: `SELECT pg_size_pretty(pg_table_size('bpmn_platform.work_open_tasks')) AS tasks, pg_size_pretty(pg_relation_size('bpmn_platform.work_open_tasks_free_idx')) AS free, pg_size_pretty(pg_relation_size('bpmn_platform.work_open_tasks_pkey')) AS key,
      pg_size_pretty(pg_table_size('bpmn_platform.instance_readings')) AS readings, pg_size_pretty(pg_database_size(current_database())) AS whole`,
  });
  tell(`filled and counted by the program under test: ${String(openNow)} open beside ${String(endedNow)} ended, ${String(tasksNow)} tasks, ${String(lost)} lost; sizes ${JSON.stringify(sizes)}`);
}

// ---- The people

const ordinaryGroups = Array.from({ length: 21 }, (_, index) => `group-${String(index)}`);
const people: readonly Person[] = Array.from({ length: 200 }, (_, index) => ({
  id: `person-${String(index)}`,
  groups: index < 2 ? [operations, "group-1"] : index < 12 ? ordinaryGroups.filter((_, group) => group !== index) : index < 17 ? ["group-rare"]
    : index % 3 === 0 ? ["group-0", ordinaryGroups[1 + index % 20]!, ordinaryGroups[1 + (index + 7) % 20]!] : [1, 6, 13].map((more) => ordinaryGroups[1 + (index + more) % 20]!),
}));

function child(file: string, what: string, own: readonly string[] = []): ChildProcess {
  const forked = fork(fileURLToPath(new URL(file, import.meta.url)), own);
  children.add(forked);
  if (forked.pid !== undefined) purposesOfChildren.set(forked.pid, what);
  forked.once("exit", () => { children.delete(forked); });
  return forked;
}
async function serve(form: ListForm, seconds: number, claims: readonly Claim[], some = people): Promise<ServerReport> {
  const server = child("list-pages.server.ts", "the server of the people");
  const report = new Promise<ServerReport>((resolve, reject) => {
    server.once("message", (message: ServerReport) => { resolve(message); });
    server.once("exit", (code, signal) => { reject(new Error(`the server ended with ${String(code ?? signal)} before it told everything`)); });
  });
  // Too long for the command line.
  server.send(JSON.stringify({ connectionString: connectionOf("people"), people: some, seconds, maxAgeMs, form, claims, claimsASecond } satisfies ServerTask));
  return await report;
}


// ---- The work that goes on

const look = new PostgresqlInstanceLookRepository(target.runtime);
let lookBegan = 0;
/** A whole look at the engine's list a moment ago, as it is while the engine works. */
async function keepLook(): Promise<void> {
  lookBegan = Date.now() - 500;
  await patient.query({
    text: `INSERT INTO bpmn_platform.instance_look AS stored (began_at_epoch_ms, rests_until_epoch_ms) VALUES ($1::bigint, $1::bigint + 60000)
      ON CONFLICT (singleton) DO UPDATE SET began_at_epoch_ms = excluded.began_at_epoch_ms, rests_until_epoch_ms = excluded.rests_until_epoch_ms, unshown_since_epoch_ms = NULL`,
    values: [lookBegan],
  });
}
const keysOf = (ids: readonly string[]) => ids.map((id) => Buffer.from(id));
/** What writes the marks of the engine's list comes one after the other, as the engine has one list: else a page of the whole look could write back a mark that a step has replaced meanwhile. */
let writing: Promise<unknown> = Promise.resolve();
const inTurn = <Result>(write: () => Promise<Result>): Promise<Result> => {
  const own = writing.then(write);
  writing = own.catch(() => undefined);
  return own;
};
/** A page of the engine's list with a mark for each of these instances, in portions as the list has them. */
async function tellMarks(listed: readonly (readonly [id: string, mark: string])[]): Promise<void> {
  for (let from = 0; from < listed.length; from += 1_000) {
    const now = Date.now();
    await look.writePage(lookBegan, { beganAtEpochMs: now, endedAtEpochMs: now + 1, listed: listed.slice(from, from + 1_000).map(([processInstanceId, mark]) => ({ processInstanceId, mark, listedAtEpochMs: now })) });
  }
}
/** Each of them makes a step, and the engine's list tells it. */
async function tellOfSteps(ids: readonly string[]): Promise<void> {
  if (ids.length > 0) await inTurn(async () => { await tellNextMarks(ids); });
}
async function tellNextMarks(ids: readonly string[]): Promise<void> {
  const { rows } = await product.query({ text: "SELECT process_instance_id AS id, listed_mark AS mark FROM bpmn_platform.instance_readings WHERE process_instance_id = ANY ($1::bytea[])", values: [keysOf(ids)] });
  assert.equal(rows.length, ids.length);
  await tellMarks(rows.map(({ id, mark }) => [Buffer.from(id as Uint8Array).toString(), `run:${String(Number(String(mark).slice("run:".length)) + 1)}`]));
}

/** What the engine's list does not show yet, each with the time from which on it is so: steps after a completed task, instances that started, and instances that ended. */
const notShown = { steps: new Map<string, number>(), started: new Map<string, number>(), ended: new Map<string, number>() } as const;
const listIsLateMs = 1_000;
/**
 * A whole look at 450,000 instances asks for 900 pages of 500, three in a second, and rests for four times as long as its pages took to come (166 ms each) and for half of the permitted age at
 * most, but never for less than that: 300 seconds and then 149. Only such a look finds out what is gone, so an instance that ended stays for 5 to 12 minutes, by its place in the list.
 */
const [pageOfLook, looksEveryMs, lookRestsMs] = [500, 333, isTry ? 4_000 : 149_000];
const goneIsLateMs = (id: string): number => isTry ? 5_000 : 300_000 + 1_000 * (Number(id.split("-")[1]) % 420);
let goneAt = 0;
/** What the engine's list shows by now: the steps, the new instances that were read, and that others are gone, whose readings the product then deletes. */
async function engineLists(): Promise<void> {
  const now = Date.now();
  const due = (map: ReadonlyMap<string, number>, lateMs: number | ((id: string) => number)) => [...map].filter(([id, at]) => now - at >= (typeof lateMs === "number" ? lateMs : lateMs(id))).map(([id]) => id);
  const steps = due(notShown.steps, listIsLateMs);
  for (const id of steps) notShown.steps.delete(id);
  await tellOfSteps(steps);
  const started = due(notShown.started, listIsLateMs);
  const { rows: read } = await product.query({ text: "SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.instance_readings WHERE process_instance_id = ANY ($1::bytea[])", values: [keysOf(started)] });
  for (const { id } of read) notShown.started.delete(String(id));
  await inTurn(async () => { await tellMarks(read.map(({ id }) => [String(id), "run:1"])); });
  if (now - goneAt < 5_000) return;
  goneAt = now;
  const ended = due(notShown.ended, goneIsLateMs);
  const { rows: closed } = await product.query({
    text: `SELECT convert_from(stored.process_instance_id, 'UTF8') AS id FROM bpmn_platform.instance_readings AS stored WHERE stored.process_instance_id = ANY ($1::bytea[]) AND NOT ${isOpenSql("stored.process_instance_id")}`, values: [keysOf(ended)],
  });
  const gone = closed.map(({ id }) => String(id));
  await inTurn(async () => { await tellMarks(gone.map((id) => [id, "missing"])); });
  // The statement of a whole look (`deleteEnded`), which keeps only those whose history is not stored to its end.
  const { rows: deleted } = await product.query({
    text: `DELETE FROM bpmn_platform.instance_readings AS stored WHERE stored.process_instance_id = ANY ($1::bytea[]) AND stored.history_again_at_epoch_ms IS NULL AND NOT ${isOpenSql("stored.process_instance_id")}
      RETURNING convert_from(stored.process_instance_id, 'UTF8') AS id`,
    values: [keysOf(gone)],
  });
  for (const { id } of deleted) notShown.ended.delete(String(id));
}

/** The place of the whole look that confirms what is at rest, in the order of the identities, and until when it rests after the last one. */
let [confirmedTo, confirmRestsUntil, confirmed] = [Buffer.alloc(0), 0, 0];
/** One page of that look. The product writes each of its rows anew, although nothing in it has changed but the time. */
async function confirmPage(): Promise<void> {
  if (Date.now() < confirmRestsUntil) return;
  const { rows } = await product.query({
    text: "SELECT process_instance_id AS id, listed_mark AS mark FROM bpmn_platform.instance_readings WHERE process_instance_id > $1 AND listed_mark = read_mark ORDER BY process_instance_id LIMIT $2", values: [confirmedTo, pageOfLook],
  });
  const now = Date.now();
  const listed = rows.map(({ id, mark }) => ({ processInstanceId: Buffer.from(id as Uint8Array).toString(), mark: String(mark), listedAtEpochMs: now }));
  // The product leaves the rows alone for 17 seconds after a whole look began. A look at so many takes minutes, and only the trial says every 5 seconds that one has just begun.
  if (rows.length > 0) await product.transaction(async (session) => {
    const beganEarlier = async (ms: number) => { await session.query({ text: "UPDATE bpmn_platform.instance_look SET began_at_epoch_ms = began_at_epoch_ms - $1::bigint", values: [ms] }); };
    await beganEarlier(300_000);
    await recordPage(session, null, { beganAtEpochMs: now, endedAtEpochMs: now + 1, listed });
    await beganEarlier(-300_000);
  });
  confirmed += rows.length;
  confirmedTo = rows.length < pageOfLook ? Buffer.alloc(0) : Buffer.from(rows.at(-1)!.id as Uint8Array);
  if (rows.length < pageOfLook) confirmRestsUntil = Date.now() + lookRestsMs;
}

/** The front of the list, where work is done first, goes on with every part, and so do the new instances. */
let [front, begun, scattered] = [templates, 0, 0];
/** Instances from the middle of the list, all others before any comes again. */
const nextScattered = (many: number): readonly string[] => Array.from({ length: many }, () => idAt(Math.floor(open * 0.3) + (scattered += 1) * 7_919 % Math.floor(open * 0.4)));

/** The people who do tasks and the programs that start instances, as a process of their own. */
async function startDoer(onReport: (report: DoerReport) => void): Promise<Readonly<{ send: (message: DoerMessage) => void; end: () => Promise<void> }>> {
  const doer = child("list-pages.doer.ts", "the people who do tasks", [connectionOf("doer")]);
  let isMeantToEnd = false;
  const gone = new Promise<void>((resolve) => {
    doer.once("exit", (code, signal) => {
      children.delete(doer);
      if (!isMeantToEnd) unexpected.push(`those who do tasks ended by themselves with ${String(code ?? signal)}`);
      resolve();
    });
  });
  await new Promise<void>((resolve, reject) => {
    doer.on("message", (report: DoerReport) => { onReport(report); if (report.isReady === true) resolve(); });
    void gone.then(() => { reject(new Error("those who do tasks ended before they began")); });
  });
  return { send: (message) => { if (doer.connected) doer.send(message); }, end: async () => { isMeantToEnd = true; if (doer.connected) doer.send({ stop: true } satisfies DoerMessage); await gone; } };
}

/** Recovery Workers as processes of their own, each of which tells every second what it did. */
async function startWorkers(onReport: (report: WorkerReport) => void) {
  let areMeantToEnd = false;
  const own = await Promise.all(Array.from({ length: recoveryWorkers }, async (_, index) => {
    const worker = child("list-pages.worker.ts", "the recovery Workers with their engine stand-ins", [JSON.stringify({ connectionString: connectionOf("worker"), number: index + 1 } satisfies WorkerTask)]);
    const gone = new Promise<void>((resolve) => {
      worker.once("exit", (code, signal) => {
        if (!areMeantToEnd) unexpected.push(`a recovery Worker ended by itself with ${String(code ?? signal)}`);
        resolve();
      });
    });
    await new Promise<void>((resolve, reject) => {
      worker.on("message", (report: WorkerReport) => {
        onReport(report);
        if (report.isReady === true) resolve();
      });
      void gone.then(() => { reject(new Error("a recovery Worker ended before it began")); });
    });
    return { worker, gone };
  }));
  const tell = (message: WorkerMessage): void => { for (const { worker } of own) worker.send(message); };
  // What ended in an earlier part, and the list still shows, these do not know by themselves.
  tell({ ends: [...notShown.ended.keys()] });
  return {
    tell,
    end: async (name: string): Promise<void> => {
      areMeantToEnd = true;
      for (const { worker } of own) if (worker.connected) worker.send({ stop: true } satisfies WorkerMessage);
      const timer = setTimeout(() => { for (const { worker } of own) worker.kill("SIGKILL"); results.push(`${name}: a recovery Worker did not stop by itself`); }, 20_000);
      await Promise.all(own.map(async ({ gone }) => { await gone; }));
      clearTimeout(timer);
    },
  };
}

/** What is still to be read: of so many instances the list shows something that no reading knows, and of so many a task was done since. */
const toBeRead = async (): Promise<Readonly<{ due: number; owed: number }>> => ({
  due: await count("SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL AND read_mark IS DISTINCT FROM 'missing'"),
  owed: await count("SELECT count(DISTINCT hosting_process_instance_id) AS count FROM bpmn_platform.work_audit_outbox WHERE reading_owed AND action_outcome = 'committed'"),
});
/** Lets the recovery Workers read what the part before left to them, with nothing else beside them, so that the next part begins with an empty queue, or says with how full a one. */
async function settle(before: string, longestMs: number): Promise<void> {
  const from = Date.now();
  const first = await toBeRead();
  const notToldYet = (): number => notShown.steps.size + notShown.started.size;
  let [left, lookedAt, changedAt] = [first, 0, Date.now()];
  if (first.due + first.owed + notToldYet() === 0) return;
  const failures: string[] = [];
  const workers = await startWorkers((report) => { failures.push(...report.failures); });
  // What no Worker takes up for so long it will not take up in the next seconds either.
  while (left.due + left.owed + notToldYet() > 0 && Date.now() - from < longestMs && Date.now() - changedAt < 15_000) {
    if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
    await engineLists();
    await pause(1_000);
    const now = await toBeRead();
    if (now.due !== left.due || now.owed !== left.owed) changedAt = Date.now();
    left = now;
  }
  await workers.end(`before ${before}`);
  const { rows: stay } = left.due === 0 || left.due > 20 ? { rows: [] } : await patient.query({
    text: `SELECT convert_from(process_instance_id, 'UTF8') AS id, listed_mark, read_mark, answered_mark, readings_in_vain, unsettled_attempts, incomplete_readings, look_again_at_epoch_ms
      FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL AND read_mark IS DISTINCT FROM 'missing' ORDER BY process_instance_id LIMIT 3`,
  });
  for (const one of stay) tell(`${before}: this one stays due: ${JSON.stringify(one)}`);
  tell(`${before} begins with ${String(left.due)} instances due and ${String(left.owed)} owed a reading, after ${((Date.now() - from) / 1_000).toFixed(0)} s in which the Workers read what the part before had left: ${String(first.due)} due and ${String(first.owed)} owed`);
  for (const failure of new Set(failures)) tell(`before ${before} the recovery Worker told ${String(failures.filter((other) => other === failure).length)} times: ${failure}`);
}

/** Instances whose first task is open and nobody has, in an order by chance. They lie where neither the front of the list comes nor `nextScattered`. */
async function freeTasks(): Promise<readonly FreeTask[]> {
  const ids = Array.from({ length: Math.floor(open * 0.2) }, (_, index) => idAt(Math.floor(open * 0.75) + index * 7_919 % Math.floor(open * 0.2)));
  const { rows } = await patient.query({
    text: `SELECT convert_from(task.process_instance_id, 'UTF8') AS id, COALESCE(claim.claim_generation, 0) AS generation
      FROM bpmn_platform.work_open_tasks AS task LEFT JOIN bpmn_platform.work_claims AS claim ON claim.hosting_process_instance_id = task.process_instance_id
        AND claim.task_process_instance_id = task.task_process_instance_id AND claim.element_id = task.element_id AND claim.activation = task.activation
      WHERE task.process_instance_id = ANY ($1::bytea[]) AND task.activation = 1 AND task.holder IS NULL`,
    values: [ids.map((id) => Buffer.from(id))],
  });
  const generations = new Map(rows.map(({ id, generation }) => [String(id), Number(generation)]));
  return ids.flatMap((hosting) => { const generation = generations.get(hosting); return generation === undefined ? [] : [{ hosting, generation }]; });
}

type Done = Readonly<{ seconds: number; readings: number }>;
type Load = Readonly<{ stop: () => Promise<Done> }>;
/**
 * The recovery Workers of the product and what gives them 80 readings a second: 33 tasks a second are done at the front of the list, after which every other instance ends and the rest go on to
 * their next task, as many new ones begin as end, and 30 a second make a step anywhere. The engine's list shows each of it later.
 */
async function startLoad(name: string): Promise<Load> {
  let [stored, notStored, tasksDone] = [0, 0, 0];
  const [waits, failures]: [number[], string[]] = [[], []];
  const reasons = new Map<Reason, number>();
  const workers = await startWorkers((report) => {
    [stored, notStored] = [stored + report.stored, notStored + report.notStored];
    for (const [reason, times] of Object.entries(report.reasons)) reasons.set(reason as Reason, (reasons.get(reason as Reason) ?? 0) + times);
    waits.push(...report.waits);
    failures.push(...report.failures);
  });
  const ending = new Set<string>();
  const somebodyElses: string[] = [];
  const doerFailures: string[] = [];
  const doer = await startDoer((report) => {
    const now = Date.now();
    tasksDone += report.done.length;
    for (const id of report.done) notShown[ending.delete(id) ? "ended" : "steps"].set(id, now);
    // Somebody had the task from the beginning, so the engine makes this step by itself.
    for (const id of report.refused) {
      somebodyElses.push(id);
      notShown.steps.set(id, now);
      if (ending.delete(id)) { notShown.ended.set(id, now); workers.tell({ ends: [id] }); }
    }
    for (const id of report.started) notShown.started.set(id, now);
    doerFailures.push(...report.failures);
  });
  isLoading = true;
  const began = Date.now();
  let latestMs = 0;
  const notConfirmed: string[] = [];
  const [confirmedBefore, confirming] = [confirmed, (async () => {
    while (isLoading) {
      const at = Date.now();
      // A Worker of the product asks for such a page again.
      await inTurn(confirmPage).catch((error: unknown) => { notConfirmed.push(String(error).slice(0, 200)); });
      await pause(Math.max(1, at + looksEveryMs - Date.now()));
    }
  })()];
  const working = (async () => {
    let [lookedAt, listedAt, scatteredSent, done, started] = [0, 0, 0, 0, 0];
    for (let tick = 1; isLoading; tick += 1) {
      const before = performance.now();
      const seconds = (Date.now() - began) / 1_000;
      if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
      const first = Array.from({ length: Math.floor(seconds * 33) - done }, () => idAt(front += 1));
      const ends = first.filter((_, index) => (done + index) % 2 === 0);
      for (const id of ends) ending.add(id);
      workers.tell({ endsWhenDone: ends });
      const fresh = Array.from({ length: Math.floor(seconds * 16.5) - started }, () => idAt(open + (begun += 1)));
      doer.send({ done: first, starts: fresh });
      const others = nextScattered(Math.floor(seconds * 30.5) - scatteredSent);
      await tellOfSteps([...new Set(others)]);
      [done, started, scatteredSent] = [done + first.length, started + fresh.length, scatteredSent + others.length];
      if (Date.now() - listedAt > 1_000) { listedAt = Date.now(); await engineLists(); }
      latestMs = Math.max(latestMs, performance.now() - before);
      await pause(Math.max(1, began + tick * 250 - Date.now()));
    }
  })();
  working.catch(() => undefined);
  return {
    stop: async () => {
      const seconds = (Date.now() - began) / 1_000;
      isLoading = false;
      await working;
      await confirming;
      await doer.end();
      await workers.end(name);
      tell(`${name}, ${String(recoveryWorkers)} recovery Workers: ${(stored / seconds).toFixed(1)} readings a second were stored, by why ${JSON.stringify(Object.fromEntries(reasons))}, ${String(notStored)} attempts stored nothing, from told to stored ${shown(waits)}; the work came at most ${latestMs.toFixed(0)} ms at a time`);
      tell(`${name}: a whole look wrote ${((confirmed - confirmedBefore) / seconds).toFixed(0)} rows a second of instances at rest anew${notConfirmed.length === 0 ? "" : `, and ${String(notConfirmed.length)} of its pages failed, the first: ${notConfirmed[0]!}`}`);
      const left = await toBeRead();
      tell(`${name}: ${(tasksDone / seconds).toFixed(1)} tasks a second were done by people, ${String(somebodyElses.length)} more steps were made where somebody else had the task; at its end ${String(left.due)} instances are due and ${String(left.owed)} owed a reading, and the list has yet to show ${String(notShown.steps.size)} steps, ${String(notShown.started.size)} new instances and that ${String(notShown.ended.size)} are gone`);
      if (confirmed === confirmedBefore) unexpected.push(`${name}: the whole look wrote nothing`);
      if (tasksDone < 0.9 * 32 * seconds) short.push(`${name}: THE TASKS WERE NOT DONE, ${String(tasksDone)} in ${seconds.toFixed(0)} s`);
      if (tasksDone === 0) unexpected.push(`${name}: nobody did a task`);
      for (const failure of new Set(doerFailures)) results.push(`${name}, those who do tasks, ${String(doerFailures.filter((other) => other === failure).length)} times: ${failure}`);
      for (const failure of new Set(failures)) tell(`${name}: the recovery Worker told ${String(failures.filter((other) => other === failure).length)} times: ${failure}`);
      if (stored === 0) unexpected.push(`${name}: the recovery Workers read nothing`);
      if (front >= open * 0.3) short.push(`${name}: the front of the list has come to the instances that are read anywhere`);
      if (failures.length > stored / 100) results.push(`${name}: ${String(failures.length)} failures of the recovery Worker`);
      return { seconds, readings: stored / seconds };
    },
  };
}


// ---- What a recorded action takes

/** What PostgreSQL has counted until now: the actions that got a number, the transactions, and how often and how long somebody waited until the disk had the log. */
type Counted = Readonly<{ numbers: number; commits: number; syncs: number; syncMs: number; logMb: number }>;
async function counted(): Promise<Counted> {
  // A process tells its counts a second later.
  await pause(1_500);
  const { rows: [log] } = await statistics.query({ text: "SELECT sum(fsyncs) AS syncs, sum(fsync_time) AS sync_ms, (SELECT wal_bytes FROM pg_stat_wal) / 1048576 AS log_mb FROM pg_stat_io WHERE object = 'wal'" });
  const { rows: [own] } = await patient.query({ text: "SELECT (SELECT head FROM bpmn_platform.work_audit_source_head) AS numbers, xact_commit AS commits FROM pg_stat_database WHERE datname = current_database()" });
  return { numbers: Number(own!.numbers), commits: Number(own!.commits), syncs: Number(log!.syncs), syncMs: Number(log!.sync_ms), logMb: Number(log!.log_mb) };
}
function tellNumbers(name: string, before: Counted, after: Counted, seconds: number, waits: Waits): void {
  const [numbers, syncs, syncMs] = [after.numbers - before.numbers, after.syncs - before.syncs, after.syncMs - before.syncMs];
  const inParts = (all: Waits["all"], of: number, most: number): string => all.slice(0, most).map(([what, times]) => `${(100 * times / Math.max(1, of)).toFixed(0)} % ${what}`).reduce((some, one) => `${some} | ${one}`, "");
  tell(`${name}: ${(numbers / seconds).toFixed(1)} actions a second got a number, beside ${((after.commits - before.commits) / seconds).toFixed(0)} transactions a second; PostgreSQL waited ${(syncs / seconds).toFixed(1)} times a second until the disk had the log, each ${(syncMs / Math.max(1, syncs)).toFixed(2)} ms, together ${(100 * syncMs / seconds / 1_000).toFixed(0)} % of the time; ${((after.logMb - before.logMb) / seconds).toFixed(1)} MB a second of log`);
  const holders = waits.holders.reduce((sum, [, times]) => sum + times, 0);
  tell(`${name}: in ${String(waits.contended)} of ${String(waits.samples)} samples somebody waited for the row that gives the numbers, ${waits.waiting.toFixed(1)} on average then${waits.failure === null ? "" : `; A SAMPLE FAILED: ${waits.failure}`}`);
  const kinds = new Map<string, number>();
  for (const [what, times] of waits.holders) { const own = what.slice(0, what.indexOf(" (")); kinds.set(own, (kinds.get(own) ?? 0) + times); }
  tell(`${name}: what the one that had the row was at meanwhile: ${inParts([...kinds], holders, 8)}`);
  tell(`${name}: the same by its program and statement: ${inParts(waits.holders, holders, 12)}`);
  tell(`${name}: what every process was at, in parts of one process all the time: ${waits.all.slice(0, 24).map(([what, times]) => `${(times / Math.max(1, waits.samples)).toFixed(2)} ${what}`).reduce((some, one) => `${some} | ${one}`, "")}`);
}

// ---- The parts

type Measured = Readonly<{ used: number; people: number; readings: number }>;
const measured = new Map<ListForm, Measured>();
const names = { nothing: "A, the load alone", page: "B, the load and the page alone", new: "C, the load and the list as it is now", earlier: "D, the load and the list as it was" } as const satisfies Record<ListForm, string>;

/** Each statement of these by its name, with the waiting for a connection. */
function tellTaken(name: string, statements: readonly Taken[]): void {
  for (const [statement, some = []] of Object.entries(Object.groupBy(statements, (one) => one.name))) {
    const failed = some.filter((one) => one.failed).length;
    tell(`${name}: ${statement} ${shown(some.map(({ ms }) => ms))}${failed === 0 ? "" : `, FAILED ${String(failed)} times`}`);
  }
}
/** What one look reads for everybody, all its statements together. It asks them one after the other and begins with the state of the looks. */
function sharedTimes(statements: readonly Taken[]): readonly number[] {
  const sums: number[] = [];
  for (const { name, purpose, ms } of statements.toSorted((one, other) => one.at - other.at)) {
    if (purpose !== "shared") continue;
    if (name === "the state of the looks" || sums.length === 0) sums.push(ms);
    else sums[sums.length - 1]! += ms;
  }
  return sums;
}
/** One rule for all parts: every claim of a free task has to come through, and whatever else came of it is a refusal. */
function tellClaims(name: string, letter: string, claimed: readonly Claimed[]): void {
  const refused = claimed.filter(({ outcome }) => outcome !== "claimed");
  const why = Object.entries(Object.groupBy(refused, ({ outcome }) => outcome)).map(([outcome, some = []]) => `${String(some.length)} ${outcome}`);
  bar(`${letter}3, ${name}: no claim of a free task is refused`, refused.length === 0 && claimed.length > 0, `${String(refused.length)} of ${String(claimed.length)}${why.length === 0 ? "" : ` (${why.toString()})`}; they took ${shown(claimed.map(({ ms }) => ms))}`);
  if (claimed.length === 0) unexpected.push(`${name}: nobody claimed a task`);
}

async function measure(form: ListForm, seconds: number): Promise<void> {
  const [name, letter] = [names[form], names[form].slice(0, 1).toLowerCase()];
  const free = (await freeTasks()).slice(0, Math.ceil(seconds * claimsASecond * 1.2));
  const claims = free.map((task, index): Claim => ({ ...task, actionId: `claim-${form}-${String(index)}`, person: `person-${String(index % 200)}` }));
  const load = await startLoad(name);
  // The Workers come to their pace, and every connection is there.
  await pause(isTry ? 3_000 : 15_000);
  await countStatements();
  const before = await counted();
  const [from, watching, sampler] = [Date.now(), watch(), new WaitSampler(async (query) => await statistics.query(query), new URL(target.connectionString).pathname.slice(1))];
  const server = await serve(form, seconds, claims);
  const took = (Date.now() - from) / 1_000;
  const [use, waits] = [await watching.stop(), await sampler.stop()];
  const after = await counted();
  await tellStatements(name, took);
  const { readings } = await load.stop();
  tellUse(name, use);
  tellNumbers(name, before, after, took, waits);
  const { of, atLeast } = server.places;
  tell(`${name}: of the ${String(places)} connections of the server asked at the same time, with those that waited for one: ${users.map((user) => `${user} ${of[user].mean.toFixed(2)} on average and ${String(of[user].most)} at the most`).toString()}; ${atLeast.map(([many, share]) => `${String(many)} or more in ${(100 * share).toFixed(1)} % of the time`).toString()}`);
  for (const [failure, times] of server.failures) results.push(`${name}: ${String(times)} times: ${failure}`);
  for (const failure of server.reported) if (!failure.includes("Records of Process instances are gone")) results.push(`${name}, reported: ${failure}`);
  if (server.ranOut) short.push(`${name}: THE FREE TASKS RAN OUT after ${String(server.claimed.length)} claims`);

  const used = (use.share + use.steal) * use.processors;
  const ofPeople = use.programs.filter(([program]) => program === "PostgreSQL for pages-people" || program === "the server of the people").reduce((sum, [, share]) => sum + share, 0);
  measured.set(form, { used, people: ofPeople, readings });
  bar(`${letter}1, ${name}: 9 of 10 of the ${String(readingsASecond)} readings a second are stored`, readings >= 0.9 * readingsASecond, `${readings.toFixed(1)} a second`);
  bar(`${letter}2, ${name}: at most 85 % of the processors are used`, use.share + use.steal <= 0.85, `${(100 * (use.share + use.steal)).toFixed(0)} %, which is ${used.toFixed(2)} of ${String(use.processors)}`);
  tellClaims(name, letter, server.claimed);
  if (form === "nothing") return;

  for (let index = 0; index < 4; index += 1) {
    const inSlice = server.taken.filter(({ at }) => at >= from + index * took * 250 && at < from + (index + 1) * took * 250);
    tell(`${name}, quarter ${String(index + 1)}: the page ${shown(inSlice.filter(({ purpose }) => purpose === "page").map(({ ms }) => ms))}`);
  }
  tellTaken(name, server.taken);
  for (const which of ["first", "next", "claimed"] as const) tell(`${name}: a whole look at ${which} pages ${shown(server.looks.filter((look: Look) => look.kind === which).map(({ ms }) => ms))}`);
  const times = (purpose: Purpose) => server.taken.filter((one) => one.purpose === purpose).map(({ ms, failed }) => failed ? Infinity : ms);
  timeBar(`${letter}4, ${name}: a page of 100 with its count within 20 ms`, times("page"), 20, use);
  if (form !== "page") {
    timeBar(`${letter}5, ${name}: what each look reads beside the page within 10 ms`, times("each"), 10, use);
    timeBar(`${letter}6, ${name}: what is read every 5 seconds for everybody within 50 ms`, sharedTimes(server.taken), 50, use);
  }
  const share = server.cpuMs / server.tookMs;
  bar(`${letter}7, ${name}: the server of 200 people uses at most half of a thread`, share <= 0.5, `${(100 * share).toFixed(1)} % of a processor for ${String(server.looks.length)} looks in ${(server.tookMs / 1_000).toFixed(0)} s, ${(server.bytes / Math.max(1, server.looks.length) / 1_000).toFixed(0)} KB each, without HTTP`);
  const failedLooks = server.failures.reduce((sum, [, times]) => sum + times, 0);
  bar(`${letter}8, ${name}: no look fails`, server.looks.length > 0 && failedLooks === 0, `${String(failedLooks)} failures beside ${String(server.looks.length)} looks`);
  if (server.looks.length === 0) unexpected.push(`${name}: nobody saw a page`);
  if (server.looks.length < 0.9 * people.length * seconds / 5.5) short.push(`${name}: THE PEOPLE WERE NOT THERE, ${String(server.looks.length)} looks`);
}

/** What the page and what stands beside it cost in processors, from the difference of two parts on the same computer. */
function compare(): void {
  const [alone, page, now, earlier] = [measured.get("nothing"), measured.get("page"), measured.get("new"), measured.get("earlier")];
  const difference = (one: Measured | undefined, other: Measured | undefined): string => one === undefined || other === undefined ? "not measured"
    : `${(one.used - other.used).toFixed(2)} processors in all, and ${(one.people - other.people).toFixed(2)} for the server and its statements, while ${one.readings.toFixed(1)} and ${other.readings.toFixed(1)} readings a second were stored`;
  tell(`the page costs (B - A): ${difference(page, alone)}`);
  tell(`what stands beside it costs as it is now (C - B): ${difference(now, page)}`);
  tell(`what stood beside it cost as it was (D - B): ${difference(earlier, page)}`);
  if (now !== undefined && page !== undefined) bar("c9, what stands beside the page costs at most 0.2 processors for the server and its statements", now.people - page.people <= 0.2, `${(now.people - page.people).toFixed(2)}`);
}

// ---- The course of the trial

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  if (await part("the fill", 22 * 60_000, async () => { await fill(); return true; }) === true) {
    await statistics.query({ text: "ALTER SYSTEM SET track_wal_io_timing = on" });
    await statistics.query({ text: "SELECT pg_reload_conf()" });
    for (const form of ["nothing", "page", "new", "earlier"] as const) {
      const name = names[form];
      await part(`what came before ${name}`, 200_000, async () => { await settle(name, isTry ? 40_000 : 150_000); });
      shortBefore = short.length;
      // The list as it was feeds itself: each look costs more the further the Workers are behind.
      await part(name, isTry ? 120_000 : 9 * 60_000, async () => { await measure(form, isTry ? 20 : form === "nothing" ? 180 : form === "page" ? 240 : 300); });
    }
    compare();
  }
  for (const one of short) tell(`TOO LITTLE: ${one}`);
  for (const one of results.slice(0, 40)) tell(`RESULT: ${one}`);
  for (const { part: name, what } of worthless.slice(0, 40)) tell(`UNEXPECTED, ${name}: ${what}`);
  tell(`measured to its end; cut off or failed: ${cutOff.length === 0 ? "nothing" : cutOff.toString()}; parts with too little work: ${String(short.length)}; results beside the bars: ${String(results.length)}; unexpected: ${String(worthless.length)}`);
  if (isTry) tell(cutOff.length + worthless.length === 0 ? "the large job may begin" : "the large job is HELD BACK");
  if (cutOff.length > 0 || worthless.length > 0) process.exitCode = 1;
} finally {
  for (const forked of children) forked.kill("SIGKILL");
  await Promise.allSettled([patient.close(), product.close(), statistics.close()]);
  await Promise.allSettled([source.drop(), target.drop()]);
}
// A connection that a part left open would keep the process.
process.exit();
