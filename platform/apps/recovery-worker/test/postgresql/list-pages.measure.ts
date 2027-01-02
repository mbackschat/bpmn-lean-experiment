/**
 * Whether the lists, the readings and the claims keep their bars at 450,000 open instances (`.github/list-pages.md` has the question, the parts, the bars and what each result means).
 * usage: node list-pages.measure.ts <parts> <open> <ended> <seconds that the whole may take> <file of the costs>. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { EndedLookService, isOpenSql, PostgresqlEndedLookRepository, PostgresqlInstanceLookRepository, recordPage } from "@bpmn-lean/platform-recovery-runtime";

import { copyStored, migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { copyInstance, tablesOfOne } from "../support/statement-plans.ts";
import type { Claim, Claimed, FreeTask } from "./list-pages.claims.ts";
import type { DoerMessage, DoerReport } from "./list-pages.doer.ts";
import { groupOf, readingOver, templates } from "./list-pages.engine.ts";
import { ProcessorUse } from "./list-pages.processors.ts";
import type { Use } from "./list-pages.processors.ts";
import { operations, places, purposeOf, users } from "./list-pages.server.ts";
import type { Look, Person, ServerReport, ServerTask, Taken } from "./list-pages.server.ts";
import { LongStatementSampler, WaitSampler } from "./list-pages.waits.ts";
import type { LongStatements, Waits } from "./list-pages.waits.ts";
import { firstReadings } from "./list-pages.events.ts";
import type { Event } from "./list-pages.events.ts";
import type { Reason, Stored, WorkerMessage, WorkerReport, WorkerTask } from "./list-pages.worker.ts";

const [kind = "", openText, endedText, secondsText, costsFile = ""] = process.argv.slice(2);
const [open, ended] = [Number(openText), Number(endedText)];
/** What one part has: how many readings a second come, how long a flush of the log takes, and how the recovery Workers and the servers are. */
type Part = Readonly<{
  name: string; rate: number; flushMs: number; places: number; flushes: boolean; keepsPlans: boolean; servers: number; people: number;
  /** Whether the bars hold for it, or it is only told beside another one. */ isBarred: boolean;
  /** Whether it also looks at what long statements wait for, which costs time itself. */ isSampled: boolean;
}>;
/** As the product is to be: four places, each commit waits for the disk, the server keeps its plans. */
const ordinary = { places: 4, flushes: true, keepsPlans: true, servers: 1, people: 200, isBarred: true, isSampled: false } as const;
const [quick, slow] = [0.5, 2.5];
const diskOf = (flushMs: number): string => flushMs === quick ? "quick disk" : "slow disk";
const waysToStore = [["4 places", {}], ["6 places", { places: 6 }], ["4 places without a flush", { flushes: false }]] as const;
const readingsOn = (flushMs: number): readonly Part[] => [...waysToStore.map((way) => [80, way] as const), ...waysToStore.toReversed().map((way) => [67, way] as const)]
  .map(([rate, [way, own]]) => ({ ...ordinary, rate, flushMs, ...own, name: `${diskOf(flushMs)}, ${String(rate)} a second, ${way}` }));
const few = (flushMs: number): Part => ({ ...ordinary, rate: 35, flushMs, name: `${diskOf(flushMs)}, 35 a second, 4 places` });
const planned = (keepsPlans: boolean, what: string): Part => ({ ...ordinary, rate: 67, flushMs: quick, keepsPlans, isBarred: keepsPlans, name: `quick disk, 67 a second, ${what}` });
const nobody: Part = { ...ordinary, rate: 67, flushMs: quick, people: 0, isBarred: false, name: "quick disk, 67 a second, nobody looks" };
const twoServers: Part = { ...ordinary, rate: 67, flushMs: quick, servers: 2, people: 340, name: "quick disk, 67 a second, two servers for 340 people" };
const sampled = (flushMs: number): Part => ({ ...few(flushMs), isBarred: false, isSampled: true, name: `${diskOf(flushMs)}, 35 a second, its long statements` });
const partsOf = {
  "readings-quick": readingsOn(quick), "readings-slow": readingsOn(slow),
  people: [few(quick), nobody, planned(false, "each plan anew"), planned(true, "the server keeps its plans"), planned(false, "each plan anew once more"), twoServers],
  "few-open": [few(quick)],
  waits: [few(quick), few(slow), sampled(quick), sampled(slow)],
  // One of each kind, the two that differ most on the slow disk, where a flush is seen best.
  small: [readingsOn(slow)[0]!, readingsOn(slow)[1]!, readingsOn(slow)[2]!, nobody, planned(false, "each plan anew"), twoServers, few(quick), sampled(slow)],
} as const satisfies Record<string, readonly Part[]>;
assert.ok(Object.hasOwn(partsOf, kind) && open % templates === 0 && open >= 18_000 && ended >= 1_000);
const isTry = kind === "small";
const parts: readonly Part[] = partsOf[kind as keyof typeof partsOf];
/** How long each part is measured, after its programs came to their pace. A bar for 99 of 100 needs more than 100 looks at what somebody has. */
const [measuredFor, warmFor] = isTry ? [25, 4] : [150, 15];
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
/** From this file the stand-in for the disk takes how long a flush lasts (`.github/flush.c`). */
const flushFile = process.env.TRIAL_FLUSH_FILE!;
/** So many instances each template stands for. */
const each = open / templates;
const maxAgeMs = 60_000;
const recoveryWorkers = 3;
/** So many free tasks are claimed a second through the connections of the servers that the people look at, whatever the part. */
const claimsASecond = 5;

const label = `${kind}, ${String(open)} open`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => {
  console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}${short.length > shortBefore ? " (TOO LITTLE was done beside it, so it decides nothing)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`);
};
const inMs = (times: readonly number[], share: number): number => times.toSorted((a, b) => a - b)[Math.min(times.length - 1, Math.floor(times.length * share))] ?? 0;
const shown = (times: readonly number[]): string => times.length === 0 ? "none"
  : `half under ${inMs(times, 0.5).toFixed(1)} ms, 95 % under ${inMs(times, 0.95).toFixed(1)} ms, 99 % under ${inMs(times, 0.99).toFixed(1)} ms, longest ${inMs(times, 1).toFixed(1)} ms (${String(times.length)})`;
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
function tellUse(name: string, { share, steal, processors, programs, memory, called, unseen, nameless }: Use): void {
  const busy = programs.filter(([, used]) => used >= 0.005);
  tell(`${name}: of ${String(processors)} processors ${(100 * share).toFixed(0)} % were used, which is ${(share * processors).toFixed(2)}, and ${(100 * steal).toFixed(1)} % were taken from the computer; in parts of one processor: ${busy.map(([program, used]) => `${program} ${used.toFixed(2)}`).toString()}; beside them ${called.toFixed(2)} when the disk and the network called, ${unseen.toFixed(2)} in programs that began and ended between two looks, and ${nameless.toFixed(2)} without a name`);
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
  const [report] = await serve({ seconds: 6, claims: [], some: [people[19]!, people[2]!, { id: "nobody", groups: ["group-rare"] }], keepsPlans: true, servers: 1 }) as readonly [ServerReport];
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
/** One of twenty operates the server, so that enough looks go to what somebody has, and with two servers as many at each. */
const people: readonly Person[] = Array.from({ length: 340 }, (_, index) => ({
  id: `person-${String(index)}`,
  groups: index % 40 === 19 || index % 40 === 20 ? [operations, "group-1"] : index < 12 ? ordinaryGroups.filter((_, group) => group !== index) : index < 17 ? ["group-rare"]
    : index % 3 === 0 ? ["group-0", ordinaryGroups[1 + index % 20]!, ordinaryGroups[1 + (index + 7) % 20]!] : [1, 6, 13].map((more) => ordinaryGroups[1 + (index + more) % 20]!),
}));

function child(file: string, what: string, own: readonly string[] = []): ChildProcess {
  const forked = fork(fileURLToPath(new URL(file, import.meta.url)), own);
  children.add(forked);
  if (forked.pid !== undefined) purposesOfChildren.set(forked.pid, what);
  forked.once("exit", () => { children.delete(forked); });
  return forked;
}
type Serving = Readonly<{ seconds: number; claims: readonly Claim[]; some: readonly Person[]; keepsPlans: boolean; servers: number }>;
/** One server or more, which share the people and the claims. */
async function serve({ seconds, claims, some, keepsPlans, servers }: Serving): Promise<readonly ServerReport[]> {
  return await Promise.all(Array.from({ length: servers }, async (_, index) => {
    const server = child("list-pages.server.ts", "the servers of the people");
    const report = new Promise<ServerReport>((resolve, reject) => {
      server.once("message", (message: ServerReport) => { resolve(message); });
      server.once("exit", (code, signal) => { reject(new Error(`a server ended with ${String(code ?? signal)} before it told everything`)); });
    });
    const own = <One>(all: readonly One[]): readonly One[] => all.filter((_one, place) => place % servers === index);
    // Too long for the command line.
    server.send(JSON.stringify({ connectionString: connectionOf("people"), people: own(some), seconds, maxAgeMs, keepsPlans, claims: own(claims), claimsASecond: claimsASecond / servers } satisfies ServerTask));
    return await report;
  }));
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
 * A whole look at 450,000 instances asks for 900 pages of 500, three in a second, and rests for 149 seconds afterwards. Each part begins such a look anew and ends before it has come to its rest,
 * so in each of them the look is in the same state, the one with the most work. Only such a look finds out what is gone, so an instance that ended stays for 5 to 12 minutes, by its place in the list.
 */
const [pageOfLook, looksEveryMs] = [500, 333];
const goneIsLateMs = (id: string): number => isTry ? 5_000 : 300_000 + 1_000 * (Number(id.split("-")[1]) % 420);
/** What Temporal shows as closed, each from when on. */
const closedInList = new Map<string, number>();
/** The near look at ends as the product has it. Its question is answered here. */
const endedLook = new EndedLookService({
  repository: new PostgresqlEndedLookRepository(product), turn: async () => true, isRefusal: () => false,
  listEnded: async (sinceEpochMs) => ({ instances: [...closedInList].filter(([, at]) => at >= sinceEpochMs && at + listIsLateMs <= Date.now()).map(([processInstanceId]) => ({ processInstanceId })), next: null }),
});
const endedLookFailures: string[] = [];
async function lookAtEnds(): Promise<void> {
  const cause = await endedLook.step(Date.now() + 5_000).catch((error: unknown) => ({ error }));
  if (cause !== null) endedLookFailures.push(String(cause.error).slice(0, 300));
  for (const [id, at] of closedInList) if (Date.now() - at > 120_000) closedInList.delete(id);
}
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

/** The place of the whole look that confirms what is at rest, in the order of the identities. */
let [confirmedTo, confirmed] = [Buffer.alloc(0), 0];
/** One page of that look. The product writes each of its rows anew, although nothing in it has changed but the time. */
async function confirmPage(): Promise<void> {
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
async function startWorkers(one: Pick<Part, "places" | "flushes">, onReport: (report: WorkerReport) => void) {
  let areMeantToEnd = false;
  const own = await Promise.all(Array.from({ length: recoveryWorkers }, async (_, index) => {
    const worker = child("list-pages.worker.ts", "the recovery Workers with their engine stand-ins", [JSON.stringify({ connectionString: connectionOf("worker"), number: index + 1, places: one.places, flushes: one.flushes } satisfies WorkerTask)]);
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
  const workers = await startWorkers(ordinary, (report) => { failures.push(...report.failures); });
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

type Loaded = Readonly<{ seconds: number; events: readonly Event[]; stored: readonly Stored[]; /** How many were still to be read, every ten seconds. */ waiting: readonly (readonly [at: number, many: number])[] }>;
type Load = Readonly<{ stop: () => Promise<Loaded> }>;
/**
 * The recovery Workers of the product and what gives them `rate` readings a second, in the mixture of the trials before: 33 of 80 are tasks done at the front of the list, after which every other
 * instance ends and the rest go on to their next task, as many new ones begin as end, and the others make a step anywhere, which the engine's list shows. Once a second one ends by itself.
 */
async function startLoad(one: Part): Promise<Load> {
  const { name, rate } = one;
  const share = rate / 80;
  let [notStored, tasksDone] = [0, 0];
  const [failures, stored, events, waiting]: [string[], Stored[], Event[], (readonly [number, number])[]] = [[], [], [], []];
  const reasons = new Map<Reason, number>();
  const workers = await startWorkers(one, (report) => {
    notStored += report.notStored;
    stored.push(...report.stored);
    for (const [reason, times] of Object.entries(report.reasons)) reasons.set(reason as Reason, (reasons.get(reason as Reason) ?? 0) + times);
    failures.push(...report.failures);
  });
  const ending = new Set<string>();
  const endByItself = (id: string): void => {
    const at = Date.now();
    events.push({ id, kind: "ended", at });
    closedInList.set(id, at);
    notShown.ended.set(id, at);
    workers.tell({ ends: [id] });
  };
  const somebodyElses: string[] = [];
  const doerFailures: string[] = [];
  const doer = await startDoer((report) => {
    const now = Date.now();
    tasksDone += report.done.length;
    for (const id of report.done) {
      events.push({ id, kind: "done", at: report.at });
      const isOver = ending.delete(id);
      if (isOver) closedInList.set(id, now);
      notShown[isOver ? "ended" : "steps"].set(id, now);
    }
    // Somebody had the task from the beginning, so the engine makes this step by itself.
    for (const id of report.refused) {
      somebodyElses.push(id);
      notShown.steps.set(id, now);
      if (ending.delete(id)) endByItself(id);
    }
    for (const id of report.started) { events.push({ id, kind: "started", at: report.at }); notShown.started.set(id, now); }
    doerFailures.push(...report.failures);
  });
  isLoading = true;
  confirmedTo = Buffer.alloc(0);
  const began = Date.now();
  const beside = (async () => {
    for (let round = 0; isLoading; round += 1) {
      const at = Date.now();
      await lookAtEnds();
      await steerDisk();
      if (round % 2 === 1) { const { due, owed } = await toBeRead(); waiting.push([Date.now(), due + owed]); }
      while (isLoading && Date.now() < at + 5_000) await pause(100);
    }
  })();
  beside.catch(() => undefined);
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
    let [lookedAt, listedAt, scatteredSent, done, started, over] = [0, 0, 0, 0, 0, 0];
    for (let tick = 1; isLoading; tick += 1) {
      const before = performance.now();
      const seconds = (Date.now() - began) / 1_000;
      if (Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
      const first = Array.from({ length: Math.floor(seconds * 33 * share) - done }, () => idAt(front += 1));
      const ends = first.filter((_, index) => (done + index) % 2 === 0);
      for (const id of ends) ending.add(id);
      workers.tell({ endsWhenDone: ends });
      const fresh = Array.from({ length: Math.floor(seconds * 16.5 * share) - started }, () => idAt(open + (begun += 1)));
      doer.send({ done: first, starts: fresh });
      const others = [...new Set(nextScattered(Math.floor(seconds * 29.5 * share) - scatteredSent))];
      for (const id of others) events.push({ id, kind: "told", at: Date.now() });
      await tellOfSteps(others);
      for (const id of nextScattered(Math.floor(seconds * share) - over)) { over += 1; endByItself(id); }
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
      await beside;
      await doer.end();
      await workers.end(name);
      tell(`${name}, ${String(recoveryWorkers)} recovery Workers: in ${seconds.toFixed(0)} s with the time before the measuring ${String(stored.length)} readings were stored, by why ${JSON.stringify(Object.fromEntries(reasons))}, ${String(notStored)} attempts stored nothing; the work came at most ${latestMs.toFixed(0)} ms at a time`);
      tell(`${name}: a whole look wrote ${((confirmed - confirmedBefore) / seconds).toFixed(0)} rows a second of instances at rest anew${notConfirmed.length === 0 ? "" : `, and ${String(notConfirmed.length)} of its pages failed, the first: ${notConfirmed[0]!}`}`);
      if (endedLookFailures.length > 0) results.push(`${name}: the near look at ends failed ${String(endedLookFailures.length)} times, the first: ${endedLookFailures.splice(0)[0]!}`);
      const left = await toBeRead();
      tell(`${name}: ${(tasksDone / seconds).toFixed(1)} tasks a second were done by people, ${String(somebodyElses.length)} more steps were made where somebody else had the task; at its end ${String(left.due)} instances are due and ${String(left.owed)} owed a reading, and the list has yet to show ${String(notShown.steps.size)} steps, ${String(notShown.started.size)} new instances and that ${String(notShown.ended.size)} are gone`);
      if (confirmed === confirmedBefore) unexpected.push(`${name}: the whole look wrote nothing`);
      if (tasksDone < 0.9 * 32 * share * seconds) short.push(`${name}: THE TASKS WERE NOT DONE, ${String(tasksDone)} in ${seconds.toFixed(0)} s`);
      if (tasksDone === 0) unexpected.push(`${name}: nobody did a task`);
      for (const failure of new Set(doerFailures)) results.push(`${name}, those who do tasks, ${String(doerFailures.filter((other) => other === failure).length)} times: ${failure}`);
      for (const failure of new Set(failures)) tell(`${name}: the recovery Worker told ${String(failures.filter((other) => other === failure).length)} times: ${failure}`);
      if (stored.length === 0) unexpected.push(`${name}: the recovery Workers read nothing`);
      if (front >= open * 0.3) short.push(`${name}: the front of the list has come to the instances that are read anywhere`);
      if (failures.length > stored.length / 100) results.push(`${name}: ${String(failures.length)} failures of the recovery Worker`);
      return { seconds, events, stored, waiting };
    },
  };
}


// ---- What a recorded action takes

/** What PostgreSQL has counted until now: the actions that got a number, the transactions, and how often and how long somebody waited until the disk had the log. */
type Counted = Readonly<{ numbers: number; commits: number; syncs: number; syncMs: number; logMb: number; /** Checkpoints that ended, and how long they wrote. */ checkpoints: number; checkpointMs: number }>;
async function counted(): Promise<Counted> {
  // A process tells its counts a second later.
  await pause(1_500);
  const { rows: [log] } = await statistics.query({ text: "SELECT sum(fsyncs) AS syncs, sum(fsync_time) AS sync_ms, (SELECT wal_bytes FROM pg_stat_wal) / 1048576 AS log_mb, (SELECT num_done FROM pg_stat_checkpointer) AS checkpoints, (SELECT write_time + sync_time FROM pg_stat_checkpointer) AS checkpoint_ms FROM pg_stat_io WHERE object = 'wal'" });
  const { rows: [own] } = await patient.query({ text: "SELECT (SELECT head FROM bpmn_platform.work_audit_source_head) AS numbers, xact_commit AS commits FROM pg_stat_database WHERE datname = current_database()" });
  return { numbers: Number(own!.numbers), commits: Number(own!.commits), syncs: Number(log!.syncs), syncMs: Number(log!.sync_ms), logMb: Number(log!.log_mb), checkpoints: Number(log!.checkpoints), checkpointMs: Number(log!.checkpoint_ms) };
}
function tellNumbers(name: string, before: Counted, after: Counted, seconds: number, waits: Waits): void {
  const [numbers, syncs, syncMs] = [after.numbers - before.numbers, after.syncs - before.syncs, after.syncMs - before.syncMs];
  const inParts = (all: Waits["all"], of: number, most: number): string => all.slice(0, most).map(([what, times]) => `${(100 * times / Math.max(1, of)).toFixed(0)} % ${what}`).reduce((some, one) => `${some} | ${one}`, "");
  tell(`${name}: ${(numbers / seconds).toFixed(1)} actions a second got a number, beside ${((after.commits - before.commits) / seconds).toFixed(0)} transactions a second; PostgreSQL waited ${(syncs / seconds).toFixed(1)} times a second until the disk had the log, each ${(syncMs / Math.max(1, syncs)).toFixed(2)} ms, together ${(100 * syncMs / seconds / 1_000).toFixed(0)} % of the time; ${((after.logMb - before.logMb) / seconds).toFixed(1)} MB a second of log; ${String(after.checkpoints - before.checkpoints)} checkpoints ended meanwhile, which wrote for ${((after.checkpointMs - before.checkpointMs) / 1_000).toFixed(0)} s`);
  const holders = waits.holders.reduce((sum, [, times]) => sum + times, 0);
  tell(`${name}: in ${String(waits.contended)} of ${String(waits.samples)} samples somebody waited for the row that gives the numbers, ${waits.waiting.toFixed(1)} on average then${waits.failure === null ? "" : `; A SAMPLE FAILED: ${waits.failure}`}`);
  const kinds = new Map<string, number>();
  for (const [what, times] of waits.holders) { const own = what.slice(0, what.indexOf(" (")); kinds.set(own, (kinds.get(own) ?? 0) + times); }
  tell(`${name}: what the one that had the row was at meanwhile: ${inParts([...kinds], holders, 8)}`);
  tell(`${name}: the same by its program and statement: ${inParts(waits.holders, holders, 12)}`);
  tell(`${name}: what every process was at, in parts of one process all the time: ${waits.all.slice(0, 24).map(([what, times]) => `${(times / Math.max(1, waits.samples)).toFixed(2)} ${what}`).reduce((some, one) => `${some} | ${one}`, "")}`);
}

// ---- The parts

/** What of a part another one is compared with: of one processor, what the servers of the people and PostgreSQL for them took, and the looks. */
type Measured = Readonly<{ people: number; used: number; looksASecond: number; costMs: number; pageMs: number }>;
const measured = new Map<string, Measured>();

/** Each statement of these by its name, with the waiting for a connection. */
function tellTaken(name: string, statements: readonly Taken[]): void {
  for (const [statement, some = []] of Object.entries(Object.groupBy(statements, (one) => one.name))) {
    const failed = some.filter((one) => one.failed).length;
    tell(`${name}: ${statement} ${shown(some.map(({ ms }) => ms))}${failed === 0 ? "" : `, FAILED ${String(failed)} times`}`);
  }
}
/** How long one reading for everybody took from its first statement to the end of its last one. It asks them one after the other and begins with the state of the looks. */
function sharedTimes(statements: readonly Taken[]): readonly number[] {
  const spans: [from: number, to: number][] = [];
  for (const { name, purpose, at, ms } of statements.toSorted((one, other) => one.at - other.at)) {
    if (purpose !== "shared") continue;
    if (name === "the state of the looks" || spans.length === 0) spans.push([at, at + ms]);
    else spans.at(-1)![1] = Math.max(spans.at(-1)![1], at + ms);
  }
  return spans.map(([from, to]) => to - from);
}
const mean = (numbers: readonly number[]): number => numbers.reduce((sum, one) => sum + one, 0) / Math.max(1, numbers.length);
/** Whether `share` of them are within `mostMs`. Of too few to say so, all have to be. */
const areWithin = (times: readonly number[], share: number, mostMs: number): boolean => times.length > 0 && inMs(times, share) <= mostMs;

/** A page that takes longer than this is looked at. */
const longFromMs = 20;
function tellLong(name: string, { samples, everyMs, statements, long, failure }: LongStatements): void {
  tell(`${name}: PostgreSQL was asked ${String(samples)} times what the servers' statements are at, every ${everyMs.toFixed(1)} ms; of ${String(statements)} that were seen ${String(long.length)} ran for ${String(longFromMs)} ms or longer${failure === null ? "" : `; A SAMPLE FAILED: ${failure}`}`);
  for (const [what, some = []] of Object.entries(Object.groupBy(long, (one) => one.what))) {
    const [ms, ranMs, readyMs] = [mean(some.map((one) => one.ms)), mean(some.map((one) => one.ranMs)), mean(some.map((one) => one.readyMs))];
    const waits = new Map<string, number>();
    for (const one of some) for (const [wait, times] of one.waits) waits.set(wait, (waits.get(wait) ?? 0) + times / one.samples / some.length);
    tell(`${name}: LONG, ${what}: ${String(some.length)} of them, on average ${ms.toFixed(1)} ms, of which ${ranMs.toFixed(1)} on a processor and ${readyMs.toFixed(1)} ready without one; what PostgreSQL says they waited for: ${
      [...waits].toSorted(([, one], [, other]) => other - one).slice(0, 6).map(([wait, part]) => `${wait} ${(100 * part).toFixed(0)} %`).toString()}`);
  }
}
/** PostgreSQL writes the plan of every long statement of the servers to its log, from the next connection on. Its module comes with its image. */
async function explainLong(isOn: boolean): Promise<void> {
  const settings = { session_preload_libraries: "auto_explain", "auto_explain.log_min_duration": "20ms", "auto_explain.log_analyze": "on", "auto_explain.log_buffers": "on", "auto_explain.log_wal": "on", "auto_explain.log_format": "json", track_io_timing: "on" };
  for (const [setting, value] of Object.entries(settings)) await statistics.query({ text: `ALTER ROLE trial_people ${isOn ? `SET ${setting} = '${value}'` : `RESET ${setting}`}` });
}

/**
 * From the file the stand-in for the disk reads at each flush how long it lasts, in microseconds. What a process takes to wake up comes on top, and more on a full computer, so
 * every five seconds the number is corrected by what PostgreSQL measured since.
 */
const disk = { meantMs: quick, micros: 0, syncs: 0, syncMs: 0 };
function setDisk(flushMs: number): void {
  [disk.meantMs, disk.micros] = [flushMs, flushMs * 1_000 - 50];
  writeFileSync(flushFile, `${String(Math.round(disk.micros))}\n`);
}
async function steerDisk(): Promise<void> {
  const { rows: [log] } = await statistics.query({ text: "SELECT sum(fsyncs) AS syncs, sum(fsync_time) AS sync_ms FROM pg_stat_io WHERE object = 'wal'" });
  const [syncs, syncMs] = [Number(log!.syncs) - disk.syncs, Number(log!.sync_ms) - disk.syncMs];
  const isFirst = disk.syncs === 0;
  [disk.syncs, disk.syncMs] = [disk.syncs + syncs, disk.syncMs + syncMs];
  if (isFirst || syncs < 50) return;
  disk.micros = Math.min(disk.meantMs * 1_000, Math.max(50, disk.micros + 500 * (disk.meantMs - syncMs / syncs)));
  writeFileSync(flushFile, `${String(Math.round(disk.micros))}\n`);
}
/** What still is a quick or a slow disk, on average over a part. */
const isDiskOf = (flushMs: number, had: number): boolean => flushMs === quick ? had >= 0.4 && had <= 0.65 : had >= 2.3 && had <= 2.8;

async function measure(one: Part): Promise<void> {
  const { name, rate } = one;
  const some = people.slice(0, one.people);
  const free = (await freeTasks()).slice(0, Math.ceil(measuredFor * claimsASecond * 1.2));
  const claims = free.map((task, index): Claim => ({ ...task, actionId: `claim-${String(parts.indexOf(one))}-${String(index)}`, person: `person-${String(index % 200)}` }));
  setDisk(one.flushMs);
  // What was flushed before does not count for it.
  [disk.syncs, disk.syncMs] = [0, 0];
  // Each part begins behind a checkpoint, after which every page is written whole to the log once.
  await patient.query({ text: "CHECKPOINT" });
  if (one.isSampled) await explainLong(true);
  const load = await startLoad(one);
  // The Workers come to their pace, and every connection is there.
  await pause(warmFor * 1_000);
  await countStatements();
  const before = await counted();
  const database = new URL(target.connectionString).pathname.slice(1);
  const [from, watching, sampler] = [Date.now(), watch(), new WaitSampler(async (query) => await statistics.query(query), database)];
  const long = one.isSampled ? new LongStatementSampler(async (query) => await patient.query(query), [database, "pages-people"], (statement) => purposeOf(statement)?.name ?? `another: ${statement.replaceAll(/\s+/gu, " ").trim().slice(0, 60)}`) : null;
  const servers = await serve({ seconds: measuredFor, claims, some, keepsPlans: one.keepsPlans, servers: one.servers });
  const [to, longOnes] = [Date.now(), await long?.stop(longFromMs)];
  const took = (to - from) / 1_000;
  const [use, waits] = [await watching.stop(), await sampler.stop()];
  const after = await counted();
  if (one.isSampled) await explainLong(false);
  await tellStatements(name, took);
  const { events, stored, waiting } = await load.stop();
  tellUse(name, use);
  tellNumbers(name, before, after, took, waits);

  const flush = (after.syncMs - before.syncMs) / Math.max(1, after.syncs - before.syncs);
  const isDisk = isDiskOf(one.flushMs, flush);
  if (!isDisk) short.push(`${name}: THE DISK WAS NOT AS MEANT, a flush took ${flush.toFixed(2)} ms for ${String(one.flushMs)}`);
  const readings = stored.filter(({ storedAt }) => storedAt >= from && storedAt < to).length / took;
  // What happened in the last ten seconds may still be under way.
  const { waits: told, repeats } = firstReadings(events, stored, from, to - 10_000);
  tell(`${name}: ${readings.toFixed(1)} readings a second were stored, of which ${(repeats / (took - 10)).toFixed(1)} were the first one of nothing that happened`);
  const inWords = { done: "since somebody completed a task", started: "since a program started it", told: "since Temporal's list showed a step of the engine", ended: "since it ended by itself" } as const;
  for (const kind of ["done", "started", "told", "ended"] as const) {
    const open = told[kind].filter((ms) => ms === Infinity).length;
    tell(`${name}: the first reading ${inWords[kind]}: ${shown(told[kind])}${open === 0 ? "" : `, of which ${String(open)} got none until the end`}`);
  }
  const inMeasuring = waiting.filter(([at]) => at >= from && at <= to).map(([, many]) => many);
  const third = Math.max(1, Math.floor(inMeasuring.length / 3));
  const [waitedFirst, waitedLast] = [mean(inMeasuring.slice(0, third)), mean(inMeasuring.slice(-third))];
  tell(`${name}: still to be read, every ten seconds: ${inMeasuring.toString()}`);

  const looks = servers.flatMap((server) => server.looks);
  const taken = servers.flatMap((server) => server.taken);
  const claimed = servers.flatMap((server) => server.claimed);
  const failures = servers.flatMap((server) => server.failures);
  for (const [index, server] of servers.entries()) {
    const { of, atLeast } = server.places;
    tell(`${name}: server ${String(index + 1)}: of its ${String(places)} connections asked at the same time, with those that waited for one: ${users.map((user) => `${user} ${of[user].mean.toFixed(2)} on average and ${String(of[user].most)} at the most`).toString()}; ${atLeast.map(([many, share]) => `${String(many)} or more in ${(100 * share).toFixed(1)} % of the time`).toString()}`);
    tell(`${name}: server ${String(index + 1)}: its program came ${server.late[0].toFixed(1)} ms late to half of what was due, ${server.late[1].toFixed(1)} to 1 of 100 and ${server.late[2].toFixed(1)} at the most; ${(100 * server.cpuMs / server.tookMs).toFixed(1)} % of a processor, ${(server.bytes / Math.max(1, server.looks.length) / 1_000).toFixed(0)} KB for each look, without HTTP`);
    for (const failure of server.reported) if (!failure.includes("Records of Process instances are gone")) results.push(`${name}, reported: ${failure}`);
    if (server.ranOut) short.push(`${name}: THE FREE TASKS RAN OUT after ${String(server.claimed.length)} claims`);
  }
  for (const [failure, times] of failures) results.push(`${name}: ${String(times)} times: ${failure}`);
  tellTaken(name, taken);
  for (const which of ["first", "next", "claimed"] as const) tell(`${name}: a whole look at ${which} pages ${shown(looks.filter((look: Look) => look.kind === which).map(({ ms }) => ms))}`);
  if (longOnes !== undefined) tellLong(name, longOnes);

  const ofPeople = use.programs.filter(([program]) => program === "PostgreSQL for pages-people" || program === "the servers of the people").reduce((sum, [, share]) => sum + share, 0);
  const pageMs = mean(taken.filter(({ purpose }) => purpose === "page").map(({ ms }) => ms));
  const own = { people: ofPeople, used: (use.share + use.steal) * use.processors, looksASecond: looks.length / took, costMs: looks.length === 0 ? 0 : 1_000 * ofPeople * took / looks.length, pageMs };
  measured.set(name, own);
  if (looks.length === 0 && some.length > 0) unexpected.push(`${name}: nobody saw a page`);
  if (claimed.length === 0) unexpected.push(`${name}: nobody claimed a task`);
  if (looks.length < 0.9 * some.length * measuredFor / 5.5) short.push(`${name}: THE PEOPLE WERE NOT THERE, ${String(looks.length)} looks`);
  if (isTry) checkCounts(name, one, { looks: looks.length, claimed: claimed.length, told, readings, flush, nameless: use.nameless, sampled: longOnes?.samples ?? 0 });
  if (!one.isBarred) return;

  const failed = failures.reduce((sum, [, times]) => sum + times, 0);
  const pages = looks.filter(({ kind: which }) => which !== "claimed").map(({ ms }) => ms);
  const ofHolders = looks.filter(({ kind: which }) => which === "claimed").map(({ ms }) => ms);
  bar(`P1, ${name}: 99 of 100 whole looks at a page within 500 ms, and none fails`, areWithin(pages, 0.99, 500) && failed === 0, `${shown(pages)}; ${String(failed)} failed`);
  bar(`P1, ${name}: 99 of 100 whole looks at claimed tasks within 500 ms`, areWithin(ofHolders, 0.99, 500), `${shown(ofHolders)}${ofHolders.length < 100 ? "; fewer than 100, so all of them have to be" : ""}`);
  const refused = claimed.filter(({ outcome }) => outcome !== "claimed");
  const why = Object.entries(Object.groupBy(refused, ({ outcome }) => outcome)).map(([outcome, all = []]) => `${String(all.length)} ${outcome}`);
  bar(`P2, ${name}: 99 of 100 claims within 1 s, and none is refused`, areWithin(claimed.map(({ ms }) => ms), 0.99, 1_000) && refused.length === 0, `${shown(claimed.map(({ ms }) => ms))}; ${String(refused.length)} refused${why.length === 0 ? "" : ` (${why.toString()})`}`);
  const fromTold = [...told.done, ...told.started, ...told.told];
  bar(`P3, ${name}: 95 of 100 first readings are stored within 5 s after the platform was told`, areWithin(fromTold, 0.95, 5_000), shown(fromTold));
  const wholeWay = [...told.done, ...told.started, ...told.ended];
  bar(`P3, ${name}: 95 of 100 within 10 s after a person's act, a start or an end by itself`, areWithin(wholeWay, 0.95, 10_000) && areWithin(told.ended, 0.95, 10_000), `${shown(wholeWay)}; ends by themselves alone ${shown(told.ended)}`);
  bar(`K1, ${name}: a whole look costs at most 20 ms of a processor`, looks.length > 0 && own.costMs <= 20, `${own.costMs.toFixed(1)} ms, from ${ofPeople.toFixed(2)} processors for ${own.looksASecond.toFixed(1)} looks a second, the claims among them`);
  const shared = servers.flatMap((server) => sharedTimes(server.taken));
  bar(`K2, ${name}: what is read every 5 s for everybody ends within 1 s`, areWithin(shared, 0.99, 1_000), shown(shared));
  if (rate === 80) bar(`I1, ${name}: 72 of 80 readings a second are stored`, readings >= 72, `${readings.toFixed(1)} a second`);
  else bar(`I1, ${name}: the queue does not grow`, waitedLast - waitedFirst <= rate, `${waitedFirst.toFixed(0)} were to be read in the first third of the time and ${waitedLast.toFixed(0)} in the last, where ${String(rate)} are one second of work; ${readings.toFixed(1)} a second were stored`);
  // Temporal's own PostgreSQL takes 4.45 ms of a processor for a step (run 53193693751) and is not in this trial.
  const withTemporal = own.used + rate * 0.00445;
  bar(`I2, ${name}: at most 85 % of the processors are used`, own.used <= 0.85 * use.processors, `${(100 * own.used / use.processors).toFixed(0)} %, which is ${own.used.toFixed(2)} of ${String(use.processors)}; with Temporal's database on the same computer it would be ${(100 * withTemporal / use.processors).toFixed(0)} %, calculated`);
}

/** The small job proves that everything that the large ones count is counted at all. */
function checkCounts(name: string, { rate, people: many, flushMs, isSampled }: Part, had: Readonly<{ looks: number; claimed: number; told: ReturnType<typeof firstReadings>["waits"]; readings: number; flush: number; nameless: number; sampled: number }>): void {
  if (many > 0 && had.looks < many) unexpected.push(`${name}: ${String(had.looks)} looks for ${String(many)} people`);
  for (const [kind, waits] of Object.entries(had.told)) if (waits.filter((ms) => ms !== Infinity).length === 0) unexpected.push(`${name}: of the events "${kind}" none was read, ${String(waits.length)} there were`);
  if (had.readings < 0.5 * rate) unexpected.push(`${name}: only ${had.readings.toFixed(1)} readings a second`);
  if (had.flush < 0.7 * flushMs || had.flush > 1.6 * flushMs) unexpected.push(`${name}: a flush took ${had.flush.toFixed(2)} ms for ${String(flushMs)}, so the stand-in for the disk does not work`);
  if (Math.abs(had.nameless) > 0.15) results.push(`${name}: ${had.nameless.toFixed(2)} of a processor have no name`);
  if (isSampled && had.sampled < 500) unexpected.push(`${name}: only ${String(had.sampled)} samples of the long statements`);
}

/** What only two parts together tell. */
function compare(): void {
  const of = (one: Part): Measured | undefined => measured.get(one.name);
  const [anew, kept, again, two, none] = [of(planned(false, "each plan anew")), of(planned(true, "the server keeps its plans")), of(planned(false, "each plan anew once more")), of(twoServers), of(nobody)];
  const inFigures = ({ people: ofPeople, costMs, pageMs, used }: Measured): string => `${ofPeople.toFixed(2)} processors for the people, ${costMs.toFixed(1)} ms for each look, a page ${pageMs.toFixed(1)} ms on average, ${used.toFixed(2)} processors in all`;
  for (const [what, one] of [["nobody looks", none], ["each plan anew", anew], ["the server keeps its plans", kept], ["each plan anew once more", again], ["two servers", two]] as const) if (one !== undefined) tell(`COMPARED, ${what}: ${inFigures(one)}`);
  if (kept !== undefined && two !== undefined) bar("K3, two servers carry 1.7 times the people of one: P1 above holds for them, and there are 1.7 times the looks", two.looksASecond >= 1.7 * kept.looksASecond * 0.98, `${two.looksASecond.toFixed(1)} looks a second beside ${kept.looksASecond.toFixed(1)}, each ${two.costMs.toFixed(1)} ms beside ${kept.costMs.toFixed(1)}`);
  const own = of(few(quick));
  if (own === undefined || costsFile === "") return;
  if (existsSync(costsFile)) {
    const other = JSON.parse(readFileSync(costsFile, "utf8")) as Readonly<{ open: number; costMs: number }>;
    bar(`K3, a look at ${String(open)} open instances costs at most 1.5 times that at ${String(other.open)}`, own.costMs <= 1.5 * other.costMs, `${own.costMs.toFixed(1)} ms beside ${other.costMs.toFixed(1)}`);
  } else writeFileSync(costsFile, JSON.stringify({ open, costMs: own.costMs }));
}

// ---- The course of the trial

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  setDisk(quick);
  if (await part("the fill", 12 * 60_000, async () => { await fill(); return true; }) === true) {
    await statistics.query({ text: "ALTER SYSTEM SET track_wal_io_timing = on" });
    await statistics.query({ text: "SELECT pg_reload_conf()" });
    for (const one of parts) {
      await part(`what came before ${one.name}`, 75_000, async () => { await settle(one.name, 60_000); });
      shortBefore = short.length;
      await part(one.name, (measuredFor + warmFor + 90) * 1_000, async () => { await measure(one); });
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
