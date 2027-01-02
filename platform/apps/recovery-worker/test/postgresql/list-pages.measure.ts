/**
 * Whether the pages of open tasks keep their bars at 450,000 open (`.github/list-pages.md` has the question, the parts and the bars).
 * usage: node list-pages.measure.ts try|people|backup|others|outage|actions <open> <ended> <seconds that the whole may take>. A result begins with READING, a verdict with BAR.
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
import { completeReview } from "../support/open-lists.ts";
import { comparePagesWithWholeList } from "../support/pages-beside-whole-list.ts";
import { copyInstance, explain, tablesOfOne } from "../support/statement-plans.ts";
import { groupOf, readingOver, templates } from "./list-pages.engine.ts";
import type { Claim, Claimed, DoerMessage, DoerReport, FreeTask } from "./list-pages.doer.ts";
import { askForms, formNames, formsOf, planText, proposedIndexSql, statementNames } from "./list-pages.forms.ts";
import type { Asked, FormName, StatementName } from "./list-pages.forms.ts";
import { ProcessorUse } from "./list-pages.processors.ts";
import type { Use } from "./list-pages.processors.ts";
import { operations } from "./list-pages.server.ts";
import type { Look, Person, Purpose, ServerReport, ServerTask, Taken, Whole } from "./list-pages.server.ts";
import { lacksKeysIndex, searchInbox, textColumn, textIndexes } from "./list-search.statements.ts";
import type { Reason, WorkerMessage, WorkerReport, WorkerTask } from "./list-pages.worker.ts";

const [kind, openText, endedText, secondsText] = process.argv.slice(2);
const [open, ended] = [Number(openText), Number(endedText)];
assert.ok(["try", "people", "backup", "others", "outage", "actions"].includes(kind!) && open >= 9_000 && open % templates === 0 && ended >= 1_000);
const isTry = kind === "try";
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
/** So many instances each template stands for. */
const each = open / templates;
const [readingsASecond, maxAgeMs] = [80, 60_000];
/** One has four places, and each of them is taken for about 80 ms by a reading whose answer takes 60 ms. So one Worker stores at most about 50 a second. */
const recoveryWorkers = 3;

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
/** A bar for times that other programs of the trial can hold up. Where it falls on a full computer it falls, and is told with what the times are without the waiting, where that is known. */
function timeBar(name: string, times: readonly number[], mostMs: number, use: Use, own?: readonly number[], figures = shown(times)): void {
  const holds = isWithin(times, mostMs);
  const busy = use.share + use.steal;
  const isFull = busy > fullFrom;
  bar(name, holds, `${figures}; the processors were used to ${(100 * busy).toFixed(0)} %${holds ? "" : isFull ? `. ON A FULL COMPUTER: this is the time of ${String(use.processors)} processors that had more to do, and not of the statement alone` : ""}${own === undefined ? "" : `; without waiting for a processor ${shown(own)}`}`);
}

const children = new Set<ChildProcess>();
/** What each child is for, by its number. */
const purposesOfChildren = new Map<number, string>([[process.pid, "the trial itself"]]);
let isLoading = false;
/** Whether the programs of this part keep the plans of their statements. */
let keepsPlans = false;
const cutOff: string[] = [];
/** What makes the numbers of a part worthless: a step of it that did not run at all, books that do not agree, or a program that ended by itself. Only that keeps the large job with the same part from beginning. */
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
const roles = ["worker", "people", "clock", "doer", "starts", "today", "search"] as const;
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
    for (const row of own.slice(0, role === "trial_worker" ? 2 * most : most / 2)) {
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
  // It stands there in every part, so what it costs at each writing is in all of them.
  await patient.query({ text: proposedIndexSql });
  // The search is asked beside the backup, and there alone its index is written at each reading.
  if (kind === "backup" || isTry) for (const text of [textColumn, ...textIndexes, lacksKeysIndex]) await patient.query({ text });
  for (const table of [...tablesOfOne, "work_claims", "instance_look"]) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  await keepLook();
  const wanted = open + rare;
  const [openNow, endedNow, tasksNow, dueNow] = [
    await count("SELECT count(*) AS count FROM bpmn_platform.open_instances"), await count("SELECT count(*) AS count FROM bpmn_platform.work_processes WHERE observation = 'closed'"),
    await count("SELECT count(*) AS count FROM bpmn_platform.work_open_tasks"), await count("SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL"),
  ];
  assert.ok(openNow === wanted && endedNow === ended && tasksNow === wanted && dueNow === 0,
    `THE FILL IS WRONG, nothing was measured: ${String(openNow)} open and ${String(tasksNow)} tasks for ${String(wanted)}, ${String(endedNow)} ended for ${String(ended)}, ${String(dueNow)} due`);
  // The program under test itself says what it lacks and how many tasks somebody has whose groups are small enough to be counted to their end.
  const { starts: [start], looks } = await serve({ how: "starts", people: [{ id: "nobody", groups: ["group-rare", operations] }], starts: 1, seconds: 60 });
  assert.ok(start?.lost === lost && start.aged === 0 && looks.length === 0, `THE FILL IS WRONG, nothing was measured: the list tells ${JSON.stringify(start)}`);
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

/** What a child process tells at last, whose messages before that go to `onMessage`. */
function child<Task extends object>(file: string, task: Task): ChildProcess {
  const forked = fork(fileURLToPath(new URL(file, import.meta.url)), [JSON.stringify(task)]);
  children.add(forked);
  if (forked.pid !== undefined) purposesOfChildren.set(forked.pid, "how" in task ? `the server of ${String(task.how)}` : "a server");
  forked.once("exit", () => { children.delete(forked); });
  return forked;
}
async function serve(task: Omit<ServerTask, "connectionString" | "maxAgeMs">, onLook: (today: readonly Whole[]) => void = () => undefined): Promise<ServerReport> {
  const server = child("list-pages.server.ts", { ...task, connectionString: connectionOf(task.how), maxAgeMs, keepsPlans } satisfies ServerTask);
  const report = await new Promise<ServerReport>((resolve, reject) => {
    // Of today's list each look is told at once, and at the end everything.
    server.on("message", (message: ServerReport) => { if (Array.isArray(message.looks)) resolve(message); else onLook(message.today); });
    server.once("exit", (code, signal) => { reject(new Error(`a server ended with ${String(code ?? signal)} before it told everything`)); });
  });
  if (task.mayFail !== true) for (const failure of report.failures) results.push(`${task.how}: ${failure}`);
  // That records are lost is told once by each list, as it should be.
  for (const failure of report.reported) if (!failure.includes("Records of Process instances are gone")) results.push(`${task.how}, reported: ${failure}`);
  return report;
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

/** The people who claim and do tasks and the programs that start instances, as a process of their own. */
async function startDoer(onReport: (report: DoerReport) => void, takesHeadLast = false, connections = 16): Promise<Readonly<{ send: (message: DoerMessage) => void; end: () => Promise<void> }>> {
  const doer = fork(fileURLToPath(new URL("list-pages.doer.ts", import.meta.url)), [connectionOf("doer"), keepsPlans ? "keepsPlans" : "plansAnew", String(connections)], { env: { ...process.env, TRIAL_TAKES_HEAD_LAST: takesHeadLast ? "yes" : "no" } });
  children.add(doer);
  if (doer.pid !== undefined) purposesOfChildren.set(doer.pid, "the people who do tasks");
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
async function startWorkers(readsOnlyNamed: boolean, onReport: (report: WorkerReport) => void) {
  let areMeantToEnd = false;
  const own = await Promise.all(Array.from({ length: recoveryWorkers }, async (_, index) => {
    const worker = fork(fileURLToPath(new URL("list-pages.worker.ts", import.meta.url)), [JSON.stringify({ connectionString: connectionOf("worker"), readsOnlyNamed, keepsPlans, number: index + 1 } satisfies WorkerTask)]);
    children.add(worker);
    if (worker.pid !== undefined) purposesOfChildren.set(worker.pid, `recovery Worker ${String(index + 1)} with its engine stand-in`);
    const gone = new Promise<void>((resolve) => {
      worker.once("exit", (code, signal) => {
        children.delete(worker);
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
  const tellEach = (messageOf: (index: number) => WorkerMessage): void => { for (const [index, { worker }] of own.entries()) worker.send(messageOf(index)); };
  // What ended in an earlier part, and the list still shows, these do not know by themselves.
  tellEach(() => ({ ends: [...notShown.ended.keys()] }));
  return {
    tellEach, tell: (message: WorkerMessage) => { tellEach(() => message); },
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
  const workers = await startWorkers(false, (report) => { failures.push(...report.failures); });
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

type Load = Readonly<{ stop: () => Promise<void> }>;
let isStandingStill = false;
/**
 * The recovery Workers of the product with 80 readings a second. `isWhole`: 33 tasks a second are done at the front of the list, after which every other instance ends and the rest go on to
 * their next task, as many new ones begin as end, 30 a second make a step anywhere, and 5 tasks a second are claimed. The engine's list shows each of it later. Without it the Workers read
 * 80 instances a second that the trial names, and look at nothing else that is due.
 */
async function startLoad(name: string, isWhole: boolean): Promise<Load> {
  let [stored, notStored, tasksDone, claims] = [0, 0, 0, 0];
  const [waits, failures, claimed]: [number[], string[], Claimed[]] = [[], [], []];
  const reasons = new Map<Reason, number>();
  const workers = await startWorkers(!isWhole, (report) => {
    [stored, notStored] = [stored + report.stored, notStored + report.notStored];
    for (const [reason, times] of Object.entries(report.reasons)) reasons.set(reason as Reason, (reasons.get(reason as Reason) ?? 0) + times);
    waits.push(...report.waits);
    failures.push(...report.failures);
  });
  const ending = new Set<string>();
  const somebodyElses: string[] = [];
  const doerFailures: string[] = [];
  const doer = isWhole ? await startDoer((report) => {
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
    claimed.push(...report.claimed);
    doerFailures.push(...report.failures);
  }) : undefined;
  const free = isWhole ? await freeTasks() : [];
  let hasNoneLeft = false;
  await countStatements();
  isLoading = true;
  const began = Date.now();
  let latestMs = 0;
  const notConfirmed: string[] = [];
  const [confirmedBefore, confirming] = [confirmed, isWhole ? (async () => {
    while (isLoading) {
      const at = Date.now();
      // A Worker of the product asks for such a page again.
      await inTurn(confirmPage).catch((error: unknown) => { notConfirmed.push(String(error).slice(0, 200)); });
      await pause(Math.max(1, at + looksEveryMs - Date.now()));
    }
  })() : Promise.resolve()];
  const working = (async () => {
    let [lookedAt, listedAt, scatteredSent, done, started, sent] = [0, 0, 0, 0, 0, 0];
    for (let tick = 1; isLoading; tick += 1) {
      const before = performance.now();
      const seconds = (Date.now() - began) / 1_000;
      if (!isStandingStill && Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
      if (doer !== undefined) {
        const first = Array.from({ length: Math.floor(seconds * 33) - done }, () => idAt(front += 1));
        const ends = first.filter((_, index) => (done + index) % 2 === 0);
        for (const id of ends) ending.add(id);
        workers.tell({ endsWhenDone: ends });
        const fresh = Array.from({ length: Math.floor(seconds * 16.5) - started }, () => idAt(open + (begun += 1)));
        const claiming: Claim[] = [];
        for (const due = Math.floor(seconds * 5); claims < due && !hasNoneLeft;) {
          const task = free[claims];
          if (task === undefined) { hasNoneLeft = true; break; }
          claiming.push({ ...task, actionId: `claim-${name}-${String(claims)}`, person: `person-${String(claims % 200)}`, activation: 1 });
          claims += 1;
        }
        doer.send({ done: first, starts: fresh, claims: claiming });
        const others = nextScattered(Math.floor(seconds * 30.5) - scatteredSent);
        await tellOfSteps([...new Set(others)]);
        [done, started, scatteredSent] = [done + first.length, started + fresh.length, scatteredSent + others.length];
        if (Date.now() - listedAt > 1_000) { listedAt = Date.now(); await engineLists(); }
      } else {
        const named = nextScattered(Math.floor(seconds * readingsASecond) - sent);
        // Each instance always by the same Worker, as only that one knows its step.
        workers.tellEach((index) => ({ named: named.filter((id) => Number(id.split("-")[1]) % recoveryWorkers === index) }));
        sent += named.length;
      }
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
      await doer?.end();
      await workers.end(name);
      await tellStatements(name, seconds, isWhole ? 14 : 6);
      const refusals = claimed.filter(({ outcome }) => outcome !== "claimed");
      if (hasNoneLeft) short.push(`${name}: THE FREE TASKS RAN OUT after ${String(free.length)} claims`);
      if (refusals.length > 0) (refusals.length === claimed.length ? unexpected : results).push(`${name}: ${String(refusals.length)} of ${String(claimed.length)} claims of free tasks were refused, the first: ${refusals[0]!.outcome}`);
      tell(`${name}, ${String(recoveryWorkers)} recovery Workers: ${(stored / seconds).toFixed(1)} readings a second were stored, by why ${JSON.stringify(Object.fromEntries(reasons))}, ${String(notStored)} attempts stored nothing, from told to stored ${shown(waits)}; the work came at most ${latestMs.toFixed(0)} ms at a time`);
      if (isWhole) {
        tell(`${name}: a whole look wrote ${((confirmed - confirmedBefore) / seconds).toFixed(0)} rows a second of instances at rest anew${notConfirmed.length === 0 ? "" : `, and ${String(notConfirmed.length)} of its pages failed, the first: ${notConfirmed[0]!}`}`);
        if (confirmed === confirmedBefore) unexpected.push(`${name}: the whole look wrote nothing`);
        const behind = await count("SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE behind_since_epoch_ms IS NOT NULL");
        tell(`${name}: ${(tasksDone / seconds).toFixed(1)} tasks a second were done by people, ${String(somebodyElses.length)} more steps were made where somebody else had the task; claims ${shown(claimed.map(({ ms }) => ms))}; at its end ${String(behind)} readings are behind, and the list has yet to show ${String(notShown.steps.size)} steps, ${String(notShown.started.size)} new instances and that ${String(notShown.ended.size)} are gone`);
        if (tasksDone < 0.9 * 32 * seconds) short.push(`${name}: THE TASKS WERE NOT DONE, ${String(tasksDone)} in ${seconds.toFixed(0)} s`);
        if (tasksDone === 0 || claimed.length === 0) unexpected.push(`${name}: nobody did or claimed a task`);
        for (const failure of new Set(doerFailures)) results.push(`${name}, those who do tasks: ${failure}`);
      }
      for (const failure of new Set(failures)) tell(`${name}: the recovery Worker told ${String(failures.filter((other) => other === failure).length)} times: ${failure}`);
      if (stored < 0.9 * readingsASecond * seconds) short.push(`${name}: THE WORK WAS NOT THERE, ${String(stored)} readings in ${seconds.toFixed(0)} s`);
      if (stored === 0) unexpected.push(`${name}: the recovery Workers read nothing`);
      if (front >= open * 0.3) short.push(`${name}: the front of the list has come to the instances that are read anywhere`);
      if (failures.length > stored / 100) results.push(`${name}: ${String(failures.length)} failures of the recovery Worker`);
    },
  };
}

// ---- The parts

const of = (looks: readonly Look[], purpose: Purpose): readonly number[] => looks.map(({ of: taken }) => taken[purpose]);

const ownOf = (looks: readonly Look[], purpose: Purpose): readonly number[] => looks.map(({ of: taken, shares }) => Math.max(0, taken[purpose] - shares[purpose].waitedMs));
/** What the others share is read by one look in five seconds. */
const thatRead = (looks: readonly Look[]): readonly Look[] => looks.filter(({ of: taken }) => taken.shared > 0);

/** Each statement of these by its name. */
function tellTaken(name: string, statements: readonly Taken[]): void {
  for (const [statement, some = []] of Object.entries(Object.groupBy(statements, (one) => one.name))) tell(`${name}: ${statement} ${shown(some.map(({ ms }) => ms))}${some.every(({ ranMs }) => ranMs === 0) ? "" : `; PostgreSQL's own processor for it, half under ${inMs(some.map(({ ranMs }) => ranMs), 0.5).toFixed(1)} ms`}`);
}
const askedOf = (forms: readonly Asked[], name: StatementName, form: FormName): readonly Asked[] => forms.filter((one) => one.name === name && one.form === form);
/** The statements beside the pages in both forms, asked in turns at the same moment. */
function tellForms(name: string, forms: readonly Asked[]): void {
  for (const statement of statementNames) {
    for (const form of formNames) {
      const own = askedOf(forms, statement, form);
      const found = own.flatMap((one) => one.found ?? []);
      const failed = own.filter(({ failure }) => failure !== undefined);
      if (own.length > 0) tell(`${name}: ${statement}, ${form === "today" ? "as it is" : "proposed"} ${shown(own.map(({ ms }) => ms))}, found ${found.length === 0 ? "nothing" : `${String(Math.min(...found))} to ${String(Math.max(...found))}`}${failed.length === 0 ? "" : `, FAILED ${String(failed.length)} times: ${failed[0]!.failure!}`}`);
    }
  }
}
/** Whether the proposed form keeps the bar of the one that it would replace. One that failed keeps none. */
function formBar(name: string, forms: readonly Asked[], statement: StatementName, mostMs: number, use: Use): void {
  const own = askedOf(forms, statement, "proposed");
  timeBar(name, own.map(({ ms, failure }) => failure === undefined ? ms : Infinity), mostMs, use);
}

/** The words of a search that a person leaves open, by who asks: each is asked once a minute, and each in turn for an instance that there is and for a word that nobody has. */
const searchers = [["20 groups", people.find(({ groups }) => groups.length === 20)!], ["three groups, the largest among them", people.find(({ groups }) => groups.length === 3 && groups.includes("group-0"))!],
  ["three other groups", people.find(({ groups }) => groups.length === 3 && !groups.includes("group-0"))!]] as const;
type Searched = Readonly<{ at: number; who: string; what: string; ms: number; failure?: string }>;
async function search(until: number): Promise<readonly Searched[]> {
  // As the product's server has it.
  const connection = createPostgresqlRuntime({
    connectionString: connectionOf("search"), applicationName: "pages-search", maxConnections: 4, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000, statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const all: Searched[] = [];
  const queryOf = ({ id, groups }: Person, word: string) => searchInbox({ holder: Buffer.from(id), groups: groups.map((group) => Buffer.from(group)) }, [word], 100, 1_001);
  const everyMs = isTry ? 1_000 : 10_000;
  const explainAll = async (when: string): Promise<void> => {
    for (const [who, person] of searchers) tell(`beside a backup, plans kept: plan ${when} of a search with ${who}: ${planText(await explain(patient, "ANALYZE, BUFFERS", queryOf(person, "nobody has this"), "SET LOCAL jit = off"))}`);
  };
  await explainAll("at the beginning");
  for (let number = 0; Date.now() < until; number += 1) {
    const [at, began] = [Date.now(), performance.now()];
    const [who, person] = searchers[number % searchers.length]!;
    const isId = number % 2 === 0;
    const what = isId ? "a whole instance ID" : "a word that nobody has";
    try {
      await connection.query(queryOf(person, isId ? idAt(Math.floor(open * 0.96) + number % 500) : "nobody has this"));
      all.push({ at, who, what, ms: performance.now() - began });
    } catch (error: unknown) {
      all.push({ at, who, what, ms: performance.now() - began, failure: String(error).slice(0, 200) });
    }
    await pause(Math.max(1, at + everyMs - Date.now()));
  }
  await explainAll("at the end");
  await connection.close();
  return all;
}

/** 200 people at one server and a clock beside the work that goes on, in slices. */
async function looks(seconds: number, holdsSnapshot: boolean, keeps: boolean): Promise<void> {
  const name = `${holdsSnapshot ? "beside a backup" : "ordinary"}, plans ${keeps ? "kept" : "made anew"}`;
  keepsPlans = keeps;
  const load = await startLoad(name, true);
  const holding = holdsSnapshot ? patient.transaction(async (session) => {
    await session.query({ text: "SET TRANSACTION ISOLATION LEVEL REPEATABLE READ" });
    await session.query({ text: "SELECT count(*) FROM bpmn_platform.instance_look" });
    while (isLoading) await pause(500);
  }) : Promise.resolve();
  holding.catch(() => undefined);
  const from = Date.now();
  const watching = watch();
  // Of a backup each slice has five minutes, and the plans are told at the beginning of each.
  const slices = holdsSnapshot ? 8 : 5;
  const [server, clock, searched] = await Promise.all([
    serve({ how: "people", people, seconds }), serve({ how: "clock", people, seconds, plansEveryMs: seconds * 1_000 / (holdsSnapshot ? slices : 2), restMs: isTry ? 200 : 400 }), holdsSnapshot ? search(from + seconds * 1_000) : Promise.resolve([]),
  ]);
  const use = await watching.stop();
  await load.stop();
  await holding;
  const inSlice = <One extends Readonly<{ at: number }>>(all: readonly One[], index: number): readonly One[] => all.filter(({ at }) => at >= from + index * seconds * 1_000 / slices && at < from + (index + 1) * seconds * 1_000 / slices);
  for (let index = 0; index < slices; index += 1) {
    const own = `${name}, slice ${String(index + 1)} of ${String(slices)}`;
    tell(`${own}: the page ${shown(of(inSlice(clock.looks, index), "page"))}; beside it ${shown(of(inSlice(clock.looks, index), "beside"))}; what is shared ${shown(of(thatRead(inSlice(clock.looks, index)), "shared"))}`);
    tellTaken(own, inSlice(clock.statements, index));
    tellForms(own, inSlice(clock.forms, index));
    for (const [who] of searchers) {
      const some = inSlice(searched, index).filter((one) => one.who === who);
      if (some.length > 0) tell(`${own}: a search with ${who} ${some.map(({ ms, what, failure }) => `${ms.toFixed(0)} ms (${failure === undefined ? what : `CUT OFF, ${failure}`})`).toString()}`);
    }
  }
  for (const { at, name: statement, text } of clock.plans) tell(`${name}: plan after ${((at - from) / 1_000).toFixed(0)} s of ${statement}: ${text}`);
  for (const which of ["first", "next", "claimed"] as const) tell(`${name}, ${which} pages: ${shown(of(clock.looks.filter(({ kind: own }) => own === which), "page"))}`);
  tell(`${name}: SELECT 1 beside them ${shown(clock.nothing)}; a whole look of the 200 people ${shown(server.looks.map(({ ms }) => ms))}, ${(server.bytes / Math.max(1, server.looks.length) / 1_000).toFixed(0)} KB each`);
  tellUse(name, use);
  if (!clock.isWaitKnown) tell(`${name}: NOT KNOWN how long the statements waited for a processor, so their own times say nothing`);
  const pageShares = clock.looks.map(({ shares }) => shares.page);
  tell(`${name}: the page without waiting for a processor ${shown(ownOf(clock.looks, "page"))}; PostgreSQL's own processor for it ${shown(pageShares.map(({ ranMs }) => ranMs))}; the waiting of both sides ${shown(pageShares.map(({ waitedMs }) => waitedMs))}`);
  if (server.looks.length < 0.9 * people.length * seconds / 5.5) short.push(`${name}: THE PEOPLE WERE NOT THERE, ${String(server.looks.length)} looks`);
  if (clock.forms.length === 0 || clock.looks.length === 0 || server.looks.length === 0) unexpected.push(`${name}: ${String(server.looks.length)} looks of people, ${String(clock.looks.length)} of the clock and ${String(clock.forms.length)} comparisons of the two forms`);
  if (clock.plans.length === 0) results.push(`${name}: no plan was told`);
  for (const one of clock.plans.filter(({ text }) => text.startsWith("NO PLAN"))) results.push(`${name}: ${one.name} has ${one.text}`);
  const empty = clock.looks.filter(({ kind: own, tasks }) => own === "first" && tasks === 0).length;
  if (empty > 0) unexpected.push(`${name}: ${String(empty)} first pages were empty`);
  const bound = holdsSnapshot ? inSlice(clock.looks, slices - 1) : clock.looks;
  const where = holdsSnapshot ? `${name}, in the last of ${String(slices)} slices` : name;
  const own = (purpose: Purpose, some = bound) => clock.isWaitKnown ? ownOf(some, purpose) : undefined;
  timeBar(`${holdsSnapshot ? "b2" : "b1"}, ${where}: a page of 100 with its count within 20 ms`, of(bound, "page"), 20, use, own("page"));
  timeBar(`${holdsSnapshot ? "b4b" : "b4"}, ${where}: what each look reads beside the page within 10 ms`, of(bound, "beside"), 10, use, own("beside"));
  const sharing = thatRead(bound);
  timeBar(`${holdsSnapshot ? "b6b" : "b6"}, ${where}: what is read every 5 seconds within 50 ms`, of(sharing, "shared"), 50, use, own("shared", sharing));
  const forms = holdsSnapshot ? inSlice(clock.forms, slices - 1) : clock.forms;
  const proposed = askedOf(forms, "behind", "proposed");
  // The same looks, each with the next answer of the proposed statement in place of its own one.
  const cured = sharing.flatMap(({ at, ms, of: taken }) => {
    const asked = clock.statements.find((one) => one.name === "behind" && one.at > at - ms - 5 && one.at <= at);
    const instead = proposed.find((one) => one.at >= at) ?? proposed.at(-1);
    return asked === undefined || instead === undefined ? [] : [taken.shared - asked.ms + instead.ms];
  });
  timeBar(`${holdsSnapshot ? "p6b" : "p6"}, ${where}: the same with the proposed form of "behind" within 50 ms`, cured, 50, use);
  formBar(`${holdsSnapshot ? "p4b" : "p4"}, ${where}: the proposed form of "done since" within 10 ms`, forms, "done since", 10, use);
  const share = server.cpuMs / server.tookMs;
  bar(`${holdsSnapshot ? "b11b" : "b11"}, ${name}: the server of 200 people uses at most half of a thread`, share <= 0.5, `${(100 * share).toFixed(1)} % of a processor for ${String(server.looks.length)} looks in ${(server.tookMs / 1_000).toFixed(0)} s, without HTTP`);
}

/** The list as every server has it until the pages are there, one person after the other, beside the same work. It reads all open instances for each look. */
async function today(seconds: number): Promise<void> {
  const load = await startLoad("today's list", true);
  const watching = watch();
  let number = 0;
  const onLook = (some: readonly Whole[]): void => {
    for (const { limitMs, ms, statements, tasks, memoryMb, failure } of some) {
      tell(`today's list, look ${String(number += 1)}, a statement may take ${String(limitMs / 1_000)} s: ${failure === undefined ? `${(ms / 1_000).toFixed(1)} s for ${String(tasks)} tasks` : `NO LIST after ${(ms / 1_000).toFixed(1)} s: ${failure}`}; its statements ${statements.map((one) => `${(one.ms / 1_000).toFixed(1)} s ${one.name}`).toString()}; the server then has ${memoryMb.toFixed(0)} MB`);
    }
  };
  try {
    await serve({ how: "today", people, seconds, mayFail: true }, onLook);
  } catch (error: unknown) {
    tell(`today's list: THE SERVER ENDED: ${String(error)}`);
  }
  if (number === 0) unexpected.push("today's list: no look was told");
  tellUse("today's list", await watching.stop());
  await load.stop();
}

/** As after an outage or after Temporal was put back: of so many instances the list shows a step that nobody has read, for longer than a reading may be old. */
async function outage(many: number, seconds: number): Promise<void> {
  const began = Date.now();
  const ids = Array.from({ length: many }, (_, index) => idAt(open - 1 - index));
  for (let from = 0; from < many; from += 5_000) await tellOfSteps(ids.slice(from, from + 5_000));
  const dueSql = "SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL";
  const due = await count(dueSql);
  if (due === 0) unexpected.push("outage: no instance is due");
  else if (due < 0.99 * many) short.push(`outage: ${String(due)} instances are due, and not ${String(many)}`);
  tell(`outage: the list told of ${String(many)} instances in ${((Date.now() - began) / 1_000).toFixed(0)} s, ${String(due)} are due`);
  const oldAt = Date.now() + maxAgeMs + 5_000;
  while (Date.now() < oldAt) { await keepLook(); await pause(Math.min(5_000, Math.max(1, oldAt - Date.now()))); }
  const load = await startLoad("outage", true);
  const watching = watch();
  const clock = await serve({ how: "clock", people, seconds, plansEveryMs: seconds * 1_000, mayFail: true });
  const use = await watching.stop();
  const left = await count(dueSql);
  await load.stop();
  tellUse("outage", use);
  tell(`outage: ${String(left)} are still due at its end; the page ${shown(of(clock.looks, "page"))}; beside it ${shown(of(clock.looks, "beside"))}; what is shared ${shown(of(thatRead(clock.looks), "shared"))}`);
  for (const failure of [...clock.failures, ...clock.reported]) tell(`outage: the list told: ${failure}`);
  tellTaken("outage", clock.statements);
  tellForms("outage", clock.forms);
  for (const { name: statement, text } of clock.plans) tell(`outage: plan of ${statement}: ${text}`);
  bar(`o1, with ${String(many)} behind every look at the list as it is gives a page`, clock.failed === 0 && clock.looks.length > 0, `${String(clock.failed)} failed and ${String(clock.looks.length)} gave one`);
  if (clock.forms.length === 0 || clock.looks.length === 0) unexpected.push(`outage: ${String(clock.looks.length)} looks and ${String(clock.forms.length)} comparisons of the two forms`);
  formBar(`o2, with ${String(many)} behind the proposed form of "behind" within 50 ms`, clock.forms, "behind", 50, use);
  formBar(`o3, with ${String(many)} behind the proposed form of "done since" within 100 ms`, clock.forms, "done since", 100, use);
  formBar(`o4, with ${String(many)} behind the proposed form of "ages" within 1 s`, clock.forms, "ages", 1_000, use);
}

async function until(what: string, isSo: () => boolean | Promise<boolean>, longestMs: number): Promise<void> {
  for (const ends = Date.now() + longestMs; !await isSo();) {
    if (Date.now() > ends) throw new Error(`${what}: not within ${String(longestMs)} ms`);
    await pause(5);
  }
}

/** What PostgreSQL wrote to its log on the disk until now: how often it waited until the disk had it, and for how long in all. */
async function logWrites(): Promise<Readonly<{ times: number; ms: number }>> {
  await pause(500);
  const { rows: [row] } = await statistics.query({ text: "SELECT sum(fsyncs) AS times, sum(fsync_time) AS ms FROM pg_stat_io WHERE object = 'wal'" });
  return { times: Number(row?.times), ms: Number(row?.ms) };
}

/**
 * How many recorded actions come through in a second where nothing else is done: each takes the one row that numbers them, and holds it until it is committed. As the product has it and with
 * that row taken last, with 1, 4, 16 and 32 connections. Then the same without waiting for the disk, which tells how much of it is the disk and is no way to run the product, and at last with a
 * disk that takes 5 ms longer. PostgreSQL itself plays that one: with `commit_siblings` at 0 each commit waits `commit_delay` while it holds the lock for writing the log, and then writes what has
 * come until then. Of a real slow disk the last part differs, as there only the next writing would take the others along. So it holds only where the disk is waited for once for each entry,
 * which is told.
 */
async function actions(seconds: number): Promise<void> {
  const free = await freeTasks();
  const disks = {
    own: { text: "", settings: [] },
    none: { text: ", WITHOUT WAITING FOR THE DISK (a diagnosis)", settings: ["synchronous_commit = off"] },
    slow: { text: ", A DISK THAT TAKES 5 MS LONGER", settings: ["commit_delay = 5000", "commit_siblings = 0"] },
  } as const;
  const steps = [...[1, 4, 16, 32].map((lanes) => [lanes, "own"] as const), ...[1, 16].map((lanes) => [lanes, "none"] as const), ...[1, 4, 16].map((lanes) => [lanes, "slow"] as const)]
    .flatMap(([lanes, disk]) => [false, true].map((takesHeadLast) => ({ lanes, disk, takesHeadLast })));
  for (const takesHeadLast of [false, true]) await twins(takesHeadLast, free.slice(takesHeadLast ? 3 : 0, takesHeadLast ? 6 : 3));
  // They go round, and every step has them all.
  let tasks = free.slice(6);
  const twinned = new Set(free.slice(0, 6).map(({ hosting }) => hosting));
  await statistics.query({ text: "ALTER SYSTEM SET track_wal_io_timing = on" });
  await statistics.query({ text: "SELECT pg_reload_conf()" });
  try {
    for (const [index, { lanes, disk, takesHeadLast }] of steps.entries()) {
      const name = `recorded actions, ${String(lanes)} connections, the row that numbers them taken ${takesHeadLast ? "last" : "as today"}${disks[disk].text}`;
      await statistics.query({ text: "ALTER ROLE trial_doer RESET ALL" });
      for (const setting of disks[disk].settings) await statistics.query({ text: `ALTER ROLE trial_doer SET ${setting}` });
      const [claimed, released]: [Claimed[], Claimed[]] = [[], []];
      let tookMs = 0;
      const doer = await startDoer((report) => { claimed.push(...report.claimed); released.push(...report.released); tookMs = report.lanesTookMs ?? tookMs; }, takesHeadLast, lanes);
      await countStatements();
      const [watching, before] = [watch(), await logWrites()];
      doer.send({ inLanes: { name: `action-${String(index)}`, lanes, forMs: seconds * 1_000, tasks } });
      await until(`${name}: it came to its end`, () => tookMs > 0, seconds * 1_000 + 15_000);
      const use = await watching.stop();
      // A backend that rests tells its last numbers only after ten seconds, and one that ends at once.
      await doer.end();
      const after = await logWrites();
      if (lanes === 16 && disk === "own") await tellStatements(name, tookMs / 1_000, 24);
      tellUse(name, use);
      const [writes, wroteMs] = [after.times - before.times, after.ms - before.ms];
      const entries = claimed.length + released.length;
      tell(`${name}: ${(entries * 1_000 / tookMs).toFixed(0)} entries a second, ${String(entries)} in ${(tookMs / 1_000).toFixed(1)} s, each claim ${shown(claimed.map(({ ms }) => ms))}, each release ${shown(released.map(({ ms }) => ms))}; the disk was waited for ${String(writes)} times, each ${(wroteMs / Math.max(1, writes)).toFixed(2)} ms${disk === "slow" ? " and 5 ms more" : ""}, for ${(entries / Math.max(1, writes)).toFixed(2)} entries at a time`);
      const refused = [...claimed.filter(({ outcome }) => outcome !== "claimed"), ...released.filter(({ outcome }) => outcome !== "released")];
      if (refused.length > 0) (refused.length === entries ? unexpected : results).push(`${name}: ${String(refused.length)} of ${String(entries)} were refused, the first: ${refused[0]!.outcome}`);
      tasks = (await freeTasks()).filter(({ hosting }) => !twinned.has(hosting));
      if (tasks.length < free.length - twinned.size) results.push(`${name}: ${String(free.length - twinned.size - tasks.length)} tasks have not become free again`);
    }
  } finally {
    await statistics.query({ text: "ALTER ROLE trial_doer RESET ALL" });
    await statistics.query({ text: "ALTER SYSTEM RESET track_wal_io_timing" });
    await statistics.query({ text: "SELECT pg_reload_conf()" });
  }
  // The thousands of changes in a few minutes are the trial's, and the next part is not to clear them up.
  await patient.query({ text: "VACUUM (ANALYZE) bpmn_platform.work_open_tasks, bpmn_platform.work_claims, bpmn_platform.work_audit_outbox" });
}

const outcomesOfTwins: string[] = [];
/**
 * The same action sent twice at the same time, while somebody else holds the row that numbers the entries, so that neither of the two can have seen the entry of the other. What the callers are told
 * and what is stored has to be the same in both ways.
 */
async function twins(takesHeadLast: boolean, tasks: readonly FreeTask[]): Promise<void> {
  const [held, other, untouched] = tasks;
  assert.ok(held !== undefined && other !== undefined && untouched !== undefined, "there have to be three free tasks for the same action sent twice");
  const name = `the same action twice at the same time, the row that numbers the entries taken ${takesHeadLast ? "last" : "as today"}`;
  const claimed: Claimed[] = [];
  const doer = await startDoer((report) => { claimed.push(...report.claimed); }, takesHeadLast);
  const send = async (claims: readonly Claim[], whileBothWait: boolean): Promise<readonly string[]> => {
    claimed.length = 0;
    await patient.transaction(async (session) => {
      if (whileBothWait) await session.query({ text: "SELECT head FROM bpmn_platform.work_audit_source_head WHERE singleton = true FOR UPDATE" });
      doer.send({ claims });
      if (whileBothWait) await until(`${name}: both wait`, async () => await count("SELECT count(*) AS count FROM pg_stat_activity WHERE usename = 'trial_doer' AND wait_event_type = 'Lock'") === claims.length, 1_800);
    });
    await until(`${name}: both are answered`, () => claimed.length === claims.length, 15_000);
    return claimed.map(({ outcome }) => outcome).toSorted();
  };
  const claimOf = (actionId: string, task: FreeTask, person: string): Claim => ({ ...task, actionId: `${actionId}${takesHeadLast ? "-last" : "-first"}`, person, activation: 1 });
  await send([claimOf("twin-holder-1", held, "holder"), claimOf("twin-holder-2", other, "holder")], false);
  const told: string[] = [];
  for (const [what, actionId, these] of [["refused, for two tasks", "twin-two", [held, other]], ["refused, for the same task", "twin-same", [held, held]], ["taken, for the same task", "twin-taken", [untouched, untouched]]] as const) {
    const claims = these.map((task) => claimOf(actionId, task, "twin"));
    const outcomes = await send(claims, true);
    const { rows } = await patient.query({ text: "SELECT action_outcome AS outcome, count(*) AS count FROM bpmn_platform.work_audit_outbox WHERE action_id = convert_to($1, 'UTF8') GROUP BY action_outcome ORDER BY action_outcome", values: [claims[0]!.actionId] });
    told.push(`${what}: told ${outcomes.toString().replaceAll(/-(?:last|first)\b/gu, "")}, stored ${rows.map((row) => `${String(row.count)} ${String(row.outcome)}`).toString()}`);
  }
  await doer.end();
  for (const one of told) tell(`${name}: ${one}`);
  outcomesOfTwins.push(told.join("; "));
  if (new Set(outcomesOfTwins).size > 1) unexpected.push(`${name}: it is not as today`);
}

/** Claims of tasks of one instance with a thousand tasks that is read again and again. */
async function crowd(seconds: number): Promise<void> {
  const id = "crowd-0";
  /** The number of the first task that the engine has, and of the first one that is stored. */
  let [first, storedFrom] = [1, 1];
  const { lists, readOnce } = readingOver(product, () => Array.from({ length: 1_000 }, (_, index) => ({ activation: first + index, group: groupOf(id) })));
  await lists.start(id);
  await readOnce(id);
  const load = await startLoad("a claim beside a large reading", false);
  const watching = watch();
  const readings: Readonly<{ how: "next" | "same"; from: number; to: number }>[] = [];
  const made: Claimed[] = [];
  const doer = await startDoer((report) => { made.push(...report.claimed); });
  const ends = Date.now() + seconds * 1_000;
  let isReading = true;
  const reading = (async () => {
    for (let round = 0; Date.now() < ends; round += 1) {
      const how = round % 2 === 0 ? "next" : "same";
      if (how === "next") first += 1_000;
      const from = Date.now();
      await readOnce(id);
      storedFrom = first;
      readings.push({ how, from, to: Date.now() });
    }
  })().finally(() => { isReading = false; });
  reading.catch(() => undefined);
  // None waits for the one before it, or a long one would hide those that should have come meanwhile.
  for (let number = 0; isReading; number += 1) {
    doer.send({ claims: [{ actionId: `crowd-${String(number)}`, person: `person-${String(number % 200)}`, hosting: id, activation: storedFrom + number * 7 % 1_000, generation: 0 }] });
    await pause(50);
  }
  await reading;
  await doer.end();
  const use = await watching.stop();
  await load.stop();
  // The engine's list shows now what was read of it, so that it is not due for ever.
  const { rows: [stored] } = await product.query({ text: "SELECT read_mark AS mark FROM bpmn_platform.instance_readings WHERE process_instance_id = $1", values: [Buffer.from(id)] });
  const mark = stored?.mark;
  if (typeof mark === "string") await inTurn(async () => { await tellMarks([[id, mark]]); });
  tellUse("a claim beside a large reading", use);
  for (const how of ["next", "same"] as const) tell(`a reading of 1,000 tasks, ${how === "next" ? "each of them another one" : "all as before"}: ${shown(readings.filter((one) => one.how === how).map(({ from, to }) => to - from))}`);
  const metBy = (how: "next" | "same") => made.filter(({ at, ms }) => readings.some((one) => one.how === how && at < one.to && at + ms > one.from)).map(({ ms }) => ms);
  tell(`outcomes of the claims: ${JSON.stringify(Object.fromEntries(Object.entries(Object.groupBy(made, ({ outcome }) => outcome)).map(([outcome, all = []]) => [outcome, all.length])))}`);
  const [met, unchanged] = [metBy("next"), metBy("same")];
  // The one of the two that is worse decides.
  timeBar("b3, a claim that meets a reading of an instance with 1,000 tasks within 200 ms", isWithin(met, 200) ? unchanged : met, 200, use, undefined, `where every task is another one ${shown(met)}; where all are as before ${shown(unchanged)}`);
  if (!made.some(({ outcome }) => outcome === "claimed")) unexpected.push("no claim of the large instance came through");
  for (const failure of lists.reported) results.push(`the large instance: ${String(failure)}`);
}

/** So many instances of the list nothing was heard of for longer than it may be old, by the stored rows and not by the product's view. The look at the engine's list stands still. */
const notHeardOf = async (): Promise<number> => await count(`
  SELECT count(*) AS count FROM bpmn_platform.work_processes AS process JOIN bpmn_platform.instance_readings AS reading USING (process_instance_id) JOIN bpmn_platform.work_instance_readings AS part USING (process_instance_id)
  WHERE process.observation IN ('active', 'indeterminate') AND part.unread_cause IS NULL
    AND COALESCE(reading.behind_since_epoch_ms, GREATEST(reading.read_at_epoch_ms, reading.listed_at_epoch_ms)) < extract(epoch FROM clock_timestamp()) * 1000 - ${String(maxAgeMs)}`);

/** Servers from their start until all is counted, once while the engine's list goes on and once while it has stood still for ten minutes. */
async function starts(many: number): Promise<void> {
  const load = await startLoad("starts", false);
  const [watching, beganAt] = [watch(), Date.now()];
  const inOrder = await serve({ how: "starts", people, starts: many, seconds: 120 });
  isStandingStill = true;
  await pause(1_000);
  await patient.query({ text: "UPDATE bpmn_platform.instance_look SET began_at_epoch_ms = began_at_epoch_ms - 600000, rests_until_epoch_ms = rests_until_epoch_ms - 600000" });
  const [beforeIt, from] = [await notHeardOf(), Date.now()];
  const standing = await serve({ how: "starts", people, starts: many, seconds: 120 });
  // While the list stands still every look reads all ages, so both forms are asked here too.
  const both = await formsOf(maxAgeMs);
  const forms: Asked[] = [];
  for (let round = 0; round < (isTry ? 4 : 20); round += 1) forms.push(...await askForms(product, both, round));
  const plans = await Promise.all(formNames.map(async (form) => [form, planText(await explain(patient, "ANALYZE, BUFFERS", both.ages[form], "SET LOCAL jit = off"))] as const));
  const expected = [beforeIt, await notHeardOf()];
  // Meanwhile some are read and others become old, each at the pace of the load.
  const moved = Math.ceil((Date.now() - from) / 1_000 + 1) * 2 * readingsASecond;
  isStandingStill = false;
  await keepLook();
  // Few servers start in less time than the Workers need to come to their pace.
  await pause(Math.max(0, beganAt + 15_000 - Date.now()));
  const use = await watching.stop();
  await load.stop();
  tellUse("starts", use);
  tellForms("starts, the list stands still", forms);
  for (const [form, text] of plans) tell(`starts, the list stands still: plan of the ages, ${form}: ${text}`);
  const all = [...inOrder.starts, ...standing.starts];
  if (inOrder.starts.length === 0 || standing.starts.length === 0) unexpected.push("starts: no start was measured");
  else if (inOrder.starts.length < many || standing.starts.length < many) short.push(`starts: ${String(inOrder.starts.length)} and ${String(standing.starts.length)} of ${String(many)} were measured`);
  if (all.some((one) => one.lost !== lost)) unexpected.push(`starts: another number of lost records than ${String(lost)}: ${all.map((one) => one.lost).toString()}`);
  const agedTold = standing.starts.map(({ aged }) => aged);
  tell(`starts: told as old ${agedTold.toString()}; by the stored rows ${expected.toString()} before and after, of ${String(open)}`);
  if (agedTold.some((aged) => aged === 0 || aged < Math.min(...expected) - moved || aged > Math.max(...expected) + moved)) unexpected.push(`starts: ${agedTold.toString()} instances were told as old, by the stored rows ${expected.toString()}`);
  const lostMs = all.map((one) => one.lostMs);
  bar("b8, the first count of the lost records within 1 s, each of them", isWithin(lostMs, 1_000) && Math.max(...lostMs) <= 1_000, shown(lostMs));
  const agesMs = standing.starts.map((one) => one.agesMs);
  bar("b7, the full reading of all ages within 1 s, each of them", isWithin(agesMs, 1_000) && Math.max(...agesMs) <= 1_000, shown(agesMs));
  formBar("p7, the proposed form of the ages within 1 s", forms, "ages", 1_000, use);
  tellTaken("starts, a server's first look", all.flatMap(({ statements }) => statements));
  tellTaken("starts, the first look of another list over the same connections", all.flatMap(({ statementsAgain }) => statementsAgain));
  tell(`starts: the first look of another list over the same connections ${shown(all.map(({ againMs }) => againMs))}`);
  const waited = all.map(({ firstLookMs, ownMs }) => firstLookMs - ownMs);
  const pagesMs = all.map(({ pageMs }) => pageMs);
  tell(`starts: the page of a server's first look ${shown(pagesMs)}, while the processors were used to ${(100 * (use.share + use.steal)).toFixed(0)} %`);
  bar("b9, the first look waits for neither, and its page keeps its 20 ms", all.length > 0 && Math.max(...waited) <= 50 && isWithin(pagesMs, 20) && all.every(({ saysNotCounted }) => saysNotCounted),
    `it took ${shown(all.map(({ firstLookMs }) => firstLookMs))}, beyond its own statements ${shown(waited)}; ${String(all.filter(({ saysNotCounted }) => saysNotCounted).length)} of ${String(all.length)} said that the lost records are not counted yet`);
}

/** As after an outage: with a hundred thousand instances something was done that no reading knows yet. */
async function owed(many: number, seconds: number): Promise<void> {
  // What an earlier part left behind is owed as well.
  const before = await count("SELECT count(DISTINCT hosting_process_instance_id) AS count FROM bpmn_platform.work_audit_outbox WHERE reading_owed AND action_outcome = 'committed'");
  await completeReview(source.runtime, nameOf(0, 0), "committed");
  const { rows: [event] } = await source.runtime.query({ text: "SELECT to_jsonb(stored)::text AS row FROM bpmn_platform.work_audit_outbox AS stored WHERE action_outcome = 'committed'" });
  const { rows } = await patient.query({ text: "SELECT column_name::text AS name, data_type::text AS type FROM information_schema.columns WHERE table_schema = 'bpmn_platform' AND table_name = 'work_audit_outbox' AND is_generated = 'NEVER'" });
  const copied = `'t' || lpad((number % ${String(templates)})::text, 2, '0') || '-' || (number / ${String(templates)})`;
  const own = nameOf(0, 0);
  const columns = rows.map(({ name, type }): readonly [string, string] => {
    const column = `event.${String(name)}`;
    return [String(name), name === "ordinal" ? "head.head + number" : type === "text" ? `replace(${column}, '${own}', ${copied})` : type !== "bytea" ? column
      : `CASE WHEN position('${own}'::bytea IN ${column}) > 0 THEN convert_to(replace(convert_from(${column}, 'UTF8'), '${own}', ${copied}), 'UTF8') ELSE ${column} END`];
  });
  await patient.transaction(async (session) => {
    await session.query({ text: "SET LOCAL session_replication_role = replica" });
    await session.query({
      text: `INSERT INTO bpmn_platform.work_audit_outbox (${columns.map(([name]) => name).toString()}) OVERRIDING SYSTEM VALUE
        SELECT ${columns.map(([, value]) => value).toString()}
        FROM jsonb_populate_record(NULL::bpmn_platform.work_audit_outbox, $1::jsonb) AS event, bpmn_platform.work_audit_source_head AS head, generate_series($2::bigint, $3::bigint) AS number`,
      values: [event!.row, open - many, open - 1],
    });
    await session.query({ text: "UPDATE bpmn_platform.work_audit_source_head SET head = head + $1", values: [open] });
  });
  await patient.query({ text: "VACUUM (ANALYZE) bpmn_platform.work_audit_outbox" });
  const stored = -before + await count("SELECT count(DISTINCT hosting_process_instance_id) AS count FROM bpmn_platform.work_audit_outbox WHERE reading_owed AND action_outcome = 'committed'");
  if (stored !== many) (stored === 0 ? unexpected : short).push(`owed: ${String(stored)} instances are owed a reading, and not ${String(many)}`);
  const load = await startLoad("owed", false);
  const watching = watch();
  const { looks: seen, isWaitKnown, forms, plans, statements } = await serve({ how: "clock", people, seconds, plansEveryMs: seconds * 1_000 });
  const use = await watching.stop();
  await load.stop();
  // Each of them made a step when its task was done, which the engine's list shows from now on.
  for (let number = open - many; number < open; number += 1) notShown.steps.set(idAt(number), Date.now());
  tellUse("owed", use);
  timeBar(`b5, with ${String(many)} instances owed a reading what each look reads beside the page within 100 ms`, of(seen, "beside"), 100, use, isWaitKnown ? ownOf(seen, "beside") : undefined);
  formBar(`p5, the same with the proposed form of "done since" within 100 ms`, forms, "done since", 100, use);
  tellTaken("owed", statements);
  tellForms("owed", forms);
  for (const { name: statement, text } of plans) tell(`owed: plan of ${statement}: ${text}`);
  tell(`with ${String(many)} owed: the page ${shown(of(seen, "page"))}; what is shared ${shown(of(thatRead(seen), "shared"))}`);
}

/** Once nobody works any more the pages have the same tasks with the same content in the same order as the list that reads everything. */
async function same(): Promise<void> {
  const some = [...people.filter((_, index) => index < 3 || index === 14 || index % 40 === 21), { id: "nobody", groups: [] }];
  const left = await count("SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL");
  await comparePagesWithWholeList(connect("pages-compare", 8, 60_000), 86_400_000, some, { shownTasks: 100 });
  tell(`the pages of ${String(some.length)} people have the same tasks in the same order and with the same content as the whole list, field by field, while ${String(left)} instances were due`);
}

// ---- The course of the trial

/** The parts of the small trial that each large job has as well. Beside them each needs the fill, and that the pages agree with the whole list. */
const partsOfJobs = { people: ["people", "people, plans kept"], backup: ["backup"], others: ["crowd", "starts", "today", "owed"], outage: ["outage"] } as const;

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  const run = async (name: string, minutes: number, measure: () => Promise<void>): Promise<void> => {
    keepsPlans = false;
    await part(`what came before ${name}`, 240_000, async () => { await settle(name, isTry ? 40_000 : 180_000); });
    [keepsPlans, shortBefore] = [false, short.length];
    await part(name, minutes * 60_000, measure);
  };
  if (await part("the fill", 22 * 60_000, async () => { await fill(); return true; }) === true) {
    switch (kind) {
      case "people":
        await run("people", 14, async () => { await looks(600, false, false); });
        await run("people, plans kept", 14, async () => { await looks(600, false, true); });
        break;
      case "backup": await run("backup", 48, async () => { await looks(2_400, true, true); }); break;
      case "others":
        await run("crowd", 3, async () => { await crowd(60); });
        await run("starts", 6, async () => { await starts(20); });
        await run("today", 8, async () => { await today(300); });
        // More than the Workers read in the time that is left is owed after it, so it is the last one.
        await run("owed", 6, async () => { await owed(100_000, 90); });
        break;
      case "outage": await run("outage", 15, async () => { await outage(300_000, 240); }); break;
      // No job asks for it any more: run 53281455981 has its answer.
      case "actions": await run("actions", 8, async () => { await actions(8); }); break;
      case "try":
        await run("people", 2, async () => { await looks(20, false, false); });
        await run("people, plans kept", 2, async () => { await looks(20, false, true); });
        await run("backup", 2, async () => { await looks(24, true, true); });
        await run("same", 2, same);
        await run("crowd", 2, async () => { await crowd(15); });
        await run("starts", 3, async () => { await starts(3); });
        await run("today", 2, async () => { await today(30); });
        await run("owed", 2, async () => { await owed(1_500, 15); });
        await run("outage", 4, async () => { await outage(Math.floor(open * 2 / 3), 20); });
    }
  }
  for (const one of short) tell(`TOO LITTLE: ${one}`);
  for (const one of results.slice(0, 40)) tell(`RESULT: ${one}`);
  for (const { part: name, what } of worthless.slice(0, 40)) tell(`UNEXPECTED, ${name}: ${what}`);
  tell(`measured to its end; cut off or failed: ${cutOff.length === 0 ? "nothing" : cutOff.toString()}; parts with too little work: ${String(short.length)}; results beside the bars: ${String(results.length)}; unexpected: ${String(worthless.length)}`);
  if (isTry) {
    // A part that was not measured holds its large job back as well, but not the reading between two parts.
    const failed = new Set([...worthless.map(({ part: name }) => name), ...cutOff]);
    for (const [job, parts] of Object.entries(partsOfJobs)) {
      const why = ["the fill", "same", ...parts].filter((name) => failed.has(name));
      tell(why.length === 0 ? `the large job ${job} may begin` : `the large job ${job} is HELD BACK by ${why.toString()}`);
    }
  }
  if (cutOff.length > 0 || worthless.length > 0) process.exitCode = 1;
} finally {
  for (const forked of children) forked.kill("SIGKILL");
  await Promise.allSettled([patient.close(), product.close(), statistics.close()]);
  await Promise.allSettled([source.drop(), target.drop()]);
}
// A connection that a part left open would keep the process.
process.exit();
