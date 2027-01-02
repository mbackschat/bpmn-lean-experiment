/**
 * Whether the pages of open tasks keep their bars at 450,000 open (`.github/list-pages.md` has the question, the parts and the bars).
 * usage: node list-pages.measure.ts try|people|backup|others|reading <open> <ended> <seconds that the whole may take>. A result begins with READING, a verdict with BAR.
 * `LIST_PAGES_BEFORE` names the checkout of the release before the pages, for the parts `try` and `reading`.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { cpus } from "node:os";
import { dirname, join } from "node:path";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { claimInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeReview, reviewOf } from "../support/open-lists.ts";
import { comparePagesWithWholeList } from "../support/pages-beside-whole-list.ts";
import { copyInstance, copyStored, tablesOfOne } from "../support/statement-plans.ts";
import { groupOf, readingOver, templates } from "./list-pages.engine.ts";
import type { How, Kind, Round, RoundReport, Told } from "./list-pages.reading.ts";
import { ProcessorUse } from "./list-pages.processors.ts";
import type { Use } from "./list-pages.processors.ts";
import { operations } from "./list-pages.server.ts";
import type { Look, Person, Purpose, ServerReport, ServerTask } from "./list-pages.server.ts";
import type { WorkerMessage, WorkerReport, WorkerTask } from "./list-pages.worker.ts";

const [kind, openText, endedText, secondsText] = process.argv.slice(2);
const [open, ended] = [Number(openText), Number(endedText)];
assert.ok(["try", "people", "backup", "others", "reading"].includes(kind!) && open >= 9_000 && open % templates === 0 && ended >= 1_000);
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
const bar = (name: string, holds: boolean, figures: string) => { console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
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
const cutOff: string[] = [];
/** What makes a part say nothing. Any of it keeps the small trial from letting the large ones begin. */
const unexpected: string[] = [];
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
const count = async (text: string): Promise<number> => Number((await patient.query({ text })).rows[0]?.count);

/** Who uses the processors from now on, until it is stopped and told. */
function watch(): ProcessorUse {
  return new ProcessorUse(() => purposesOfChildren, async () => {
    const { rows } = await patient.query({ text: "SELECT pid, COALESCE(NULLIF(application_name, ''), backend_type) AS name FROM pg_stat_activity" });
    return new Map(rows.map(({ pid, name }) => [Number(pid), String(name).replace(/-\d+$/u, "")]));
  });
}
function tellUse(name: string, { share, steal, processors, programs }: Use): void {
  const busy = programs.filter(([, used]) => used >= 0.005);
  tell(`${name}: of ${String(processors)} processors ${(100 * share).toFixed(0)} % were used, which is ${(share * processors).toFixed(2)}, and ${(100 * steal).toFixed(1)} % were taken from the computer; in parts of one processor: ${busy.map(([program, used]) => `${program} ${used.toFixed(2)}`).toString()}`);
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
async function serve(task: Omit<ServerTask, "connectionString" | "maxAgeMs">): Promise<ServerReport> {
  const server = child("list-pages.server.ts", { ...task, connectionString: target.connectionString, maxAgeMs } satisfies ServerTask);
  const report = await new Promise<ServerReport>((resolve, reject) => {
    server.once("message", (message: ServerReport) => { resolve(message); });
    server.once("exit", (code) => { reject(new Error(`a server ended with ${String(code)} before it told anything`)); });
  });
  for (const failure of report.failures) unexpected.push(`${task.how}: ${failure}`);
  // That records are lost is told once by each list, as it should be.
  for (const failure of report.reported) if (!failure.includes("Records of Process instances are gone")) unexpected.push(`${task.how}, reported: ${failure}`);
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
/** Each of them makes a step, and a page of the engine's list tells it. */
async function tellOfSteps(ids: readonly string[]): Promise<void> {
  if (ids.length === 0) return;
  const { rows } = await product.query({ text: "SELECT process_instance_id AS id, listed_mark AS mark FROM bpmn_platform.instance_readings WHERE process_instance_id = ANY ($1::bytea[])", values: [ids.map((id) => Buffer.from(id))] });
  assert.equal(rows.length, ids.length);
  const now = Date.now();
  await look.writePage(lookBegan, {
    beganAtEpochMs: now, endedAtEpochMs: now + 1,
    listed: rows.map(({ id, mark }) => ({ processInstanceId: Buffer.from(id as Uint8Array).toString(), mark: `run:${String(Number(String(mark).slice("run:".length)) + 1)}`, listedAtEpochMs: now })),
  });
}

/** The front of the list, where work is done first, goes on with every part, and so do the new instances. */
let [front, begun, scattered] = [templates, 0, 0];
/** Instances from the middle of the list, all others before any comes again. */
const nextScattered = (many: number): readonly string[] => Array.from({ length: many }, () => idAt(Math.floor(open * 0.3) + (scattered += 1) * 7_919 % Math.floor(open * 0.4)));

const { lists: writing } = readingOver(product, () => []);
async function claim(actionId: string, person: string, hosting: string, activation: number): Promise<string> {
  const task = reviewOf(hosting, activation);
  const own = <Event extends object>(event: Event) => ({ ...event, ...task });
  const { audit: { claimed, idempotent, conflict }, ...input } = claimInput(actionId, person, 0, actionId);
  return (await writing.work.claimTask({ ...input, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } })).kind;
}

/** Recovery Workers as processes of their own, each of which tells every second what it did. */
async function startWorkers(connectionString: string, many: number, readsOnlyNamed: boolean, onReport: (report: WorkerReport, index: number) => void, file = fileURLToPath(new URL("list-pages.worker.ts", import.meta.url))) {
  const own = await Promise.all(Array.from({ length: many }, async (_, index) => {
    const worker = fork(file, [JSON.stringify({ connectionString, readsOnlyNamed, number: index + 1 } satisfies WorkerTask)]);
    children.add(worker);
    if (worker.pid !== undefined) purposesOfChildren.set(worker.pid, `recovery Worker ${String(index + 1)} with its engine stand-in`);
    const gone = new Promise<void>((resolve) => { worker.once("exit", () => { children.delete(worker); resolve(); }); });
    await new Promise<void>((resolve, reject) => {
      worker.on("message", (report: WorkerReport) => {
        onReport(report, index);
        if (report.isReady === true) resolve();
      });
      void gone.then(() => { reject(new Error("a recovery Worker ended before it began")); });
    });
    return { worker, gone };
  }));
  const tellEach = (messageOf: (index: number) => WorkerMessage): void => { for (const [index, { worker }] of own.entries()) worker.send(messageOf(index)); };
  return {
    tellEach, tell: (message: WorkerMessage) => { tellEach(() => message); },
    end: async (name: string): Promise<void> => {
      for (const { worker } of own) if (worker.connected) worker.send({ stop: true } satisfies WorkerMessage);
      const timer = setTimeout(() => { for (const { worker } of own) worker.kill("SIGKILL"); unexpected.push(`${name}: a recovery Worker did not stop by itself`); }, 20_000);
      await Promise.all(own.map(async ({ gone }) => { await gone; }));
      clearTimeout(timer);
    },
  };
}

/** Instances whose first task is open and nobody has, in an order by chance. They lie where neither the front of the list comes nor `nextScattered`. */
async function freeTasks(): Promise<readonly string[]> {
  const ids = Array.from({ length: Math.floor(open * 0.2) }, (_, index) => idAt(Math.floor(open * 0.75) + index * 7_919 % Math.floor(open * 0.2)));
  const { rows } = await patient.query({
    text: "SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.work_open_tasks WHERE process_instance_id = ANY ($1::bytea[]) AND activation = 1 AND holder IS NULL", values: [ids.map((id) => Buffer.from(id))],
  });
  const isFree = new Set(rows.map(({ id }) => String(id)));
  return ids.filter((id) => isFree.has(id));
}

type Load = Readonly<{ stop: () => Promise<Readonly<{ stored: number; seconds: number }>> }>;
let isStandingStill = false;
/**
 * The recovery Workers of the product with 80 readings a second, or with `pace` and as many less of everything. `isWhole`: 33 a second are of instances at the front of the list, of which every other one ends and the rest
 * go on to their next task, as many new ones begin as end, 30 a second make a step anywhere, and 5 tasks a second are claimed. Without it the Workers read 80 instances a second
 * that the trial names, and look at nothing else that is due.
 */
async function startLoad(name: string, isWhole: boolean, pace = readingsASecond): Promise<Load> {
  let [stored, notStored] = [0, 0];
  const [waits, failures]: [number[], string[]] = [[], []];
  const workers = await startWorkers(target.connectionString, recoveryWorkers, !isWhole, (report) => {
    [stored, notStored] = [stored + report.stored, notStored + report.notStored];
    waits.push(...report.waits);
    failures.push(...report.failures);
  });
  const free = isWhole ? await freeTasks() : [];
  isLoading = true;
  const began = Date.now();
  let [latestMs, claims] = [0, 0];
  const refused = new Map<string, number>();
  const working = (async () => {
    let [lookedAt, sent, done, started] = [0, 0, 0, 0];
    for (let tick = 1; isLoading; tick += 1) {
      const before = performance.now();
      const seconds = (Date.now() - began) / 1_000;
      if (!isStandingStill && Date.now() - lookedAt > 5_000) { lookedAt = Date.now(); await keepLook(); }
      if (isWhole) {
        const first = Array.from({ length: Math.floor(seconds * pace * 33 / readingsASecond) - done }, () => idAt(front += 1));
        const ends = first.filter((_, index) => (done + index) % 2 === 0);
        workers.tell({ ends });
        const fresh = Array.from({ length: Math.floor(seconds * pace * 16.5 / readingsASecond) - started }, () => idAt(open + (begun += 1)));
        for (const id of fresh) await writing.start(id);
        const others = nextScattered(Math.max(0, Math.floor(seconds * pace) - sent - first.length - fresh.length));
        // In portions, as a page of the engine's list tells of them.
        await tellOfSteps([...new Set([...first, ...others])]);
        [done, started, sent] = [done + first.length, started + fresh.length, sent + first.length + fresh.length + others.length];
        for (const due = Math.floor(seconds * pace * 5 / readingsASecond); claims < due; claims += 1) {
          const outcome = await claim(`claim-${name}-${String(claims)}`, `person-${String(claims % 200)}`, free[claims]!, 1);
          if (outcome !== "claimed") refused.set(outcome, (refused.get(outcome) ?? 0) + 1);
        }
      } else {
        const named = nextScattered(Math.floor(seconds * pace) - sent);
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
      await workers.end(name);
      const refusals = [...refused.values()].reduce((sum, times) => sum + times, 0);
      if (refusals > 0) unexpected.push(`${name}: ${String(refusals)} of ${String(claims)} claims of free tasks were refused: ${JSON.stringify(Object.fromEntries(refused))}`);
      tell(`${name}, ${String(recoveryWorkers)} recovery Workers: ${(stored / seconds).toFixed(1)} readings a second were stored, ${String(notStored)} attempts stored nothing, from told to stored ${shown(waits)}; ${String(claims)} claims, ${String(refusals)} of them refused; the work came at most ${latestMs.toFixed(0)} ms at a time`);
      for (const failure of new Set(failures)) tell(`${name}: the recovery Worker told ${String(failures.filter((other) => other === failure).length)} times: ${failure}`);
      if (stored < 0.9 * pace * seconds) unexpected.push(`${name}: THE WORK WAS NOT THERE, ${String(stored)} readings in ${seconds.toFixed(0)} s`);
      if (front >= open * 0.3) unexpected.push(`${name}: the front of the list has come to the instances that are read anywhere`);
      if (failures.length > stored / 100) unexpected.push(`${name}: ${String(failures.length)} failures of the recovery Worker`);
      return { stored, seconds };
    },
  };
}

// ---- The parts

const of = (looks: readonly Look[], purpose: Purpose): readonly number[] => looks.map(({ of: taken }) => taken[purpose]);

const ownOf = (looks: readonly Look[], purpose: Purpose): readonly number[] => looks.map(({ of: taken, shares }) => Math.max(0, taken[purpose] - shares[purpose].waitedMs));
/** How many processors were used at each pace of the readings. */
const usedAt = new Map<number, number>();

/** 200 people at one server and a clock beside the work that goes on, in slices. The bars are for the pace of 80 readings a second. */
async function looks(seconds: number, holdsSnapshot: boolean, pace = readingsASecond): Promise<void> {
  const name = holdsSnapshot ? "beside a backup" : pace === readingsASecond ? "ordinary" : `with ${String(pace)} readings a second`;
  const load = await startLoad(name, true, pace);
  const holding = holdsSnapshot ? patient.transaction(async (session) => {
    await session.query({ text: "SET TRANSACTION ISOLATION LEVEL REPEATABLE READ" });
    await session.query({ text: "SELECT count(*) FROM bpmn_platform.instance_look" });
    while (isLoading) await pause(500);
  }) : Promise.resolve();
  holding.catch(() => undefined);
  const from = Date.now();
  const watching = watch();
  const [server, clock] = await Promise.all([serve({ how: "people", people, seconds }), serve({ how: "clock", people, seconds })]);
  const use = await watching.stop();
  await load.stop();
  await holding;
  const slices = 5;
  const inSlice = (index: number): readonly Look[] => clock.looks.filter(({ at }) => at >= from + index * seconds * 1_000 / slices && at < from + (index + 1) * seconds * 1_000 / slices);
  for (let index = 0; index < slices; index += 1) tell(`${name}, slice ${String(index + 1)}: the page ${shown(of(inSlice(index), "page"))}; beside it ${shown(of(inSlice(index), "beside"))}; what is shared ${shown(of(inSlice(index), "shared"))}`);
  for (const which of ["first", "next", "claimed"] as const) tell(`${name}, ${which} pages: ${shown(of(clock.looks.filter(({ kind: own }) => own === which), "page"))}`);
  tell(`${name}: SELECT 1 beside them ${shown(clock.nothing)}; a whole look of the 200 people ${shown(server.looks.map(({ ms }) => ms))}, ${(server.bytes / Math.max(1, server.looks.length) / 1_000).toFixed(0)} KB each`);
  tellUse(name, use);
  usedAt.set(pace, use.share * use.processors);
  if (!clock.isWaitKnown) tell(`${name}: NOT KNOWN how long the statements waited for a processor, so their own times say nothing`);
  const pageShares = clock.looks.map(({ shares }) => shares.page);
  tell(`${name}: the page without waiting for a processor ${shown(ownOf(clock.looks, "page"))}; PostgreSQL's own processor for it ${shown(pageShares.map(({ ranMs }) => ranMs))}; the waiting of both sides ${shown(pageShares.map(({ waitedMs }) => waitedMs))}`);
  if (server.looks.length < 0.9 * people.length * seconds / 5.5) unexpected.push(`${name}: THE PEOPLE WERE NOT THERE, ${String(server.looks.length)} looks`);
  const empty = clock.looks.filter(({ kind: own, tasks }) => own === "first" && tasks === 0).length;
  if (empty > 0) unexpected.push(`${name}: ${String(empty)} first pages were empty`);
  if (pace !== readingsASecond) return;
  const bound = holdsSnapshot ? inSlice(slices - 1) : clock.looks;
  const where = holdsSnapshot ? "beside a backup, in the last fifth" : "ordinary";
  timeBar(`${holdsSnapshot ? "b2" : "b1"}, ${where}: a page of 100 with its count within 20 ms`, of(bound, "page"), 20, use, clock.isWaitKnown ? ownOf(bound, "page") : undefined);
  timeBar(`${holdsSnapshot ? "b4b" : "b4"}, ${where}: what each look reads beside the page within 10 ms`, of(bound, "beside"), 10, use, clock.isWaitKnown ? ownOf(bound, "beside") : undefined);
  timeBar(`${holdsSnapshot ? "b6b" : "b6"}, ${where}: what is read every 5 seconds within 50 ms`, of(bound, "shared"), 50, use, clock.isWaitKnown ? ownOf(bound, "shared") : undefined);
  const share = server.cpuMs / server.tookMs;
  bar(`${holdsSnapshot ? "b11b" : "b11"}, ${where}: the server of 200 people uses at most half of a thread`, share <= 0.5, `${(100 * share).toFixed(1)} % of a processor for ${String(server.looks.length)} looks in ${(server.tookMs / 1_000).toFixed(0)} s, without HTTP`);
}

/** From which pace on the page needs longer, and how many processors 80 readings a second would need if there were enough of them. */
async function ladder(seconds: number): Promise<void> {
  for (const pace of [20, 40]) await looks(seconds, false, pace);
  const [slow, faster, whole] = [20, 40, readingsASecond].map((pace) => usedAt.get(pace));
  if (slow === undefined || faster === undefined) return;
  const eachMs = 1_000 * (faster - slow) / 20;
  tell(`ladder: ${slow.toFixed(2)} processors were used with 20 readings a second, ${faster.toFixed(2)} with 40 and ${whole?.toFixed(2) ?? "an unknown number"} with ${String(readingsASecond)}. By the first two each reading a second costs ${eachMs.toFixed(0)} ms of a processor in all programs together, so ${String(readingsASecond)} need ${(slow + (readingsASecond - 20) * eachMs / 1_000).toFixed(1)} processors and the 200 people without any reading ${(slow - 20 * eachMs / 1_000).toFixed(1)}`);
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
  const claims: Promise<Readonly<{ at: number; ms: number; outcome: string }>>[] = [];
  const ends = performance.now() + seconds * 1_000;
  let isReading = true;
  const reading = (async () => {
    for (let round = 0; performance.now() < ends; round += 1) {
      const how = round % 2 === 0 ? "next" : "same";
      if (how === "next") first += 1_000;
      const from = performance.now();
      await readOnce(id);
      storedFrom = first;
      readings.push({ how, from, to: performance.now() });
    }
  })().finally(() => { isReading = false; });
  reading.catch(() => undefined);
  // None waits for the one before it, or a long one would hide those that should have come meanwhile.
  for (let number = 0; isReading; number += 1) {
    const at = performance.now();
    claims.push(claim(`crowd-${String(number)}`, `person-${String(number % 200)}`, id, storedFrom + number * 7 % 1_000).then(
      (outcome) => ({ at, ms: performance.now() - at, outcome }), (error: unknown) => ({ at, ms: performance.now() - at, outcome: String(error).slice(0, 200) }),
    ));
    await pause(50);
  }
  await reading;
  const made = await Promise.all(claims);
  const use = await watching.stop();
  await load.stop();
  tellUse("a claim beside a large reading", use);
  for (const how of ["next", "same"] as const) tell(`a reading of 1,000 tasks, ${how === "next" ? "each of them another one" : "all as before"}: ${shown(readings.filter((one) => one.how === how).map(({ from, to }) => to - from))}`);
  const metBy = (how: "next" | "same") => made.filter(({ at, ms }) => readings.some((one) => one.how === how && at < one.to && at + ms > one.from)).map(({ ms }) => ms);
  tell(`outcomes of the claims: ${JSON.stringify(Object.fromEntries(Object.entries(Object.groupBy(made, ({ outcome }) => outcome)).map(([outcome, all = []]) => [outcome, all.length])))}`);
  const [met, unchanged] = [metBy("next"), metBy("same")];
  // The one of the two that is worse decides.
  timeBar("b3, a claim that meets a reading of an instance with 1,000 tasks within 200 ms", isWithin(met, 200) ? unchanged : met, 200, use, undefined, `where every task is another one ${shown(met)}; where all are as before ${shown(unchanged)}`);
  if (!made.some(({ outcome }) => outcome === "claimed")) unexpected.push("no claim of the large instance came through");
  for (const failure of lists.reported) unexpected.push(`the large instance: ${String(failure)}`);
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
  const all = [...inOrder.starts, ...standing.starts];
  if (inOrder.starts.length < many || standing.starts.length < many) unexpected.push("starts: not every start was measured");
  if (all.some((one) => one.lost !== lost)) unexpected.push(`starts: another number of lost records than ${String(lost)}: ${all.map((one) => one.lost).toString()}`);
  const agedTold = standing.starts.map(({ aged }) => aged);
  tell(`starts: told as old ${agedTold.toString()}; by the stored rows ${expected.toString()} before and after, of ${String(open)}`);
  if (agedTold.some((aged) => aged === 0 || aged < Math.min(...expected) - moved || aged > Math.max(...expected) + moved)) unexpected.push(`starts: ${agedTold.toString()} instances were told as old, by the stored rows ${expected.toString()}`);
  const lostMs = all.map((one) => one.lostMs);
  bar("b8, the first count of the lost records within 1 s, each of them", isWithin(lostMs, 1_000) && Math.max(...lostMs) <= 1_000, shown(lostMs));
  const agesMs = standing.starts.map((one) => one.agesMs);
  bar("b7, the full reading of all ages within 1 s, each of them", isWithin(agesMs, 1_000) && Math.max(...agesMs) <= 1_000, shown(agesMs));
  const waited = all.map(({ firstLookMs, ownMs }) => firstLookMs - ownMs);
  const pagesMs = all.map(({ pageMs }) => pageMs);
  tell(`starts: the page of a server's first look ${shown(pagesMs)}, while the processors were used to ${(100 * (use.share + use.steal)).toFixed(0)} %`);
  bar("b9, the first look waits for neither, and its page keeps its 20 ms", all.length > 0 && Math.max(...waited) <= 50 && isWithin(pagesMs, 20) && all.every(({ saysNotCounted }) => saysNotCounted),
    `it took ${shown(all.map(({ firstLookMs }) => firstLookMs))}, beyond its own statements ${shown(waited)}; ${String(all.filter(({ saysNotCounted }) => saysNotCounted).length)} of ${String(all.length)} said that the lost records are not counted yet`);
}

/** As after an outage: with a hundred thousand instances something was done that no reading knows yet. */
async function owed(many: number, seconds: number): Promise<void> {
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
  const stored = await count("SELECT count(DISTINCT hosting_process_instance_id) AS count FROM bpmn_platform.work_audit_outbox WHERE reading_owed AND action_outcome = 'committed'");
  if (stored !== many) unexpected.push(`owed: ${String(stored)} instances are owed a reading, and not ${String(many)}`);
  const load = await startLoad("owed", false);
  const watching = watch();
  const { looks: seen, isWaitKnown } = await serve({ how: "clock", people, seconds });
  const use = await watching.stop();
  await load.stop();
  tellUse("owed", use);
  timeBar(`b5, with ${String(many)} instances owed a reading what each look reads beside the page within 100 ms`, of(seen, "beside"), 100, use, isWaitKnown ? ownOf(seen, "beside") : undefined);
  tell(`with ${String(many)} owed: the page ${shown(of(seen, "page"))}; what is shared ${shown(of(seen, "shared"))}`);
}

/** Once nobody works any more the pages have the same tasks with the same content in the same order as the list that reads everything. */
async function same(): Promise<void> {
  const some = [...people.filter((_, index) => index < 3 || index === 14 || index % 40 === 21), { id: "nobody", groups: [] }];
  const left = await count("SELECT count(*) AS count FROM bpmn_platform.instance_readings WHERE due_at_epoch_ms IS NOT NULL");
  await comparePagesWithWholeList(connect("pages-compare", 8, 60_000), 86_400_000, some, { shownTasks: 100 });
  tell(`the pages of ${String(some.length)} people have the same tasks in the same order and with the same content as the whole list, field by field, while ${String(left)} instances were due`);
}

// ---- The reading beside the one of the release before

async function readingBeside(opened: number, rounds: number): Promise<void> {
  const before = process.env.LIST_PAGES_BEFORE;
  assert.ok(before !== undefined, "LIST_PAGES_BEFORE names the checkout of the release before the pages");
  const own = "platform/apps/recovery-worker/test/postgresql/list-pages.reading.ts";
  const sides = [["before", join(before, own)], ["pages", fileURLToPath(new URL("list-pages.reading.ts", import.meta.url))]] as const;
  const ask = async (asked: ChildProcess, round: Round | Told | null): Promise<RoundReport> => await new Promise<RoundReport>((resolve, reject) => {
    const onExit = (code: number | null) => { reject(new Error(`the side of a reading ended with ${String(code)}`)); };
    asked.once("exit", onExit);
    asked.once("message", (report: RoundReport) => { asked.off("exit", onExit); if (report.failure === undefined) resolve(report); else reject(new Error(report.failure)); });
    if (round !== null) asked.send(round);
  });
  const started = new Map<string, ChildProcess>();
  const databases = new Map<string, string>();
  for (const [side, file] of sides) {
    const forked = fork(file, [`reading-${side}`, String(opened)], { cwd: side === "before" ? before : process.cwd() });
    children.add(forked);
    forked.once("exit", () => { children.delete(forked); });
    started.set(side, forked);
    // One after the other, as both fill a database.
    const { filled, connectionString } = await ask(forked, null);
    databases.set(side, connectionString!);
    tell(`reading, ${side}: filled with ${String(filled)} open, counted`);
  }
  const ratios: Readonly<{ name: string; ratio: number; hasBar: boolean }>[] = [];
  for (const which of ["one", "three", "hundred"] as const satisfies readonly Kind[]) {
    for (const how of ["next", "same", "many"] as const satisfies readonly How[]) {
      const [times, cpu] = [new Map<string, number[]>(sides.map(([side]) => [side, []])), new Map<string, number>()];
      for (let round = 0; round <= rounds; round += 1) {
        for (const [side] of round % 2 === 0 ? sides : sides.toReversed()) {
          const report = await ask(started.get(side)!, { kind: which, how });
          // The first round of each warms both up.
          if (round === 0) continue;
          times.get(side)!.push(...report.times);
          cpu.set(side, (cpu.get(side) ?? 0) + report.cpuMs / report.times.length / rounds);
        }
      }
      const mean = (side: string): number => { const all = times.get(side)!; return all.reduce((sum, ms) => sum + ms, 0) / all.length; };
      const ratio = mean("pages") / mean("before");
      const name = `${which} task${which === "one" ? "" : "s"}, ${how === "next" ? "one of them another" : how === "same" ? "all as before" : "one of them another, eight at once"}`;
      tell(`reading, ${name}: before the pages ${mean("before").toFixed(2)} ms on average, ${shown(times.get("before")!)}; with them ${mean("pages").toFixed(2)} ms, ${shown(times.get("pages")!)}; ${ratio.toFixed(2)} times; the Worker's own processor ${cpu.get("before")!.toFixed(2)} and ${cpu.get("pages")!.toFixed(2)} ms`);
      ratios.push({ name, ratio, hasBar: which !== "hundred" && how !== "many" });
    }
  }
  const held = ratios.filter(({ hasBar }) => hasBar);
  bar("b10, a reading takes at most 1.5 times as long as before the pages", held.length === 4 && held.every(({ ratio }) => ratio <= 1.5), held.map(({ name, ratio }) => `${name} ${ratio.toFixed(2)}`).join("; "));
  // At last, as the Worker gives each instance one task, those with a hundred too.
  const [dueAtOnce, paceSeconds] = [Math.min(opened - 1, 20_000), isTry ? 15 : 30];
  let steps = 1;
  for (const many of [1, recoveryWorkers]) {
    const rates = new Map<string, number[]>(sides.map(([side]) => [side, []]));
    for (const round of [0, 1]) {
      for (const [side, file] of round === 0 ? sides : sides.toReversed()) {
        if (side === sides[round]![0]) steps += 1;
        await ask(started.get(side)!, { instances: dueAtOnce, steps });
        rates.get(side)!.push(await paceOf(databases.get(side)!, many, paceSeconds, join(dirname(file), "list-pages.worker.ts")));
      }
    }
    const mean = (side: string): number => rates.get(side)!.reduce((sum, rate) => sum + rate, 0) / rates.get(side)!.length;
    const eachTakesMs = (side: string): string => (4_000 * many / mean(side)).toFixed(0);
    tell(`pace, ${String(many)} recovery Worker${many === 1 ? "" : "s"} with ${String(dueAtOnce)} due: before the pages ${mean("before").toFixed(1)} readings a second (${rates.get("before")!.map((rate) => rate.toFixed(1)).toString()}), a place is taken for ${eachTakesMs("before")} ms; with them ${mean("pages").toFixed(1)} (${rates.get("pages")!.map((rate) => rate.toFixed(1)).toString()}), ${eachTakesMs("pages")} ms`);
    bar(`b12, ${String(many)} recovery Worker${many === 1 ? " stores" : "s store"} at least 9/10 as many readings as before the pages`, mean("pages") >= 0.9 * mean("before"), `${(mean("pages") / mean("before")).toFixed(2)} times as many`);
  }
  for (const forked of started.values()) forked.send({ stop: true });
}

/** How many readings `many` Workers store in a second while more is due than they can read, each from one of its reports to another. */
async function paceOf(connectionString: string, many: number, seconds: number, file: string): Promise<number> {
  const counted = Array.from({ length: many }, (): { from: number; to: number; stored: number } => ({ from: 0, to: 0, stored: 0 }));
  const failures: string[] = [];
  let [warmFrom, isOver] = [Infinity, false];
  const workers = await startWorkers(connectionString, many, false, (report, index) => {
    failures.push(...report.failures);
    const own = counted[index]!;
    const now = Date.now();
    if (own.from === 0) { if (now >= warmFrom) own.from = now; }
    else if (!isOver) [own.to, own.stored] = [now, own.stored + report.stored];
  }, file);
  warmFrom = Date.now() + 3_000;
  await pause(3_000 + seconds * 1_000);
  isOver = true;
  await workers.end("pace");
  if (failures.length > 0) unexpected.push(`pace: ${String(failures.length)} failures of the recovery Workers, the first: ${failures[0]!}`);
  return counted.reduce((sum, { from, to, stored }) => sum + stored * 1_000 / (to - from), 0);
}

// ---- The course of the trial

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  const run = async (name: string, minutes: number, measure: () => Promise<void>): Promise<void> => { await part(name, minutes * 60_000, measure); };
  if (kind === "reading") await run("reading", 40, async () => { await readingBeside(open, 10); });
  else if (await part("the fill", 22 * 60_000, async () => { await fill(); return true; }) === true) {
    switch (kind) {
      case "people":
        await run("people", 13, async () => { await looks(600, false); });
        await run("ladder", 5, async () => { await ladder(90); });
        break;
      case "backup": await run("backup", 13, async () => { await looks(600, true); }); break;
      case "others":
        await run("crowd", 3, async () => { await crowd(60); });
        await run("starts", 5, async () => { await starts(20); });
        await run("owed", 5, async () => { await owed(100_000, 90); });
        break;
      case "try":
        await run("people", 2, async () => { await looks(20, false); });
        await run("ladder", 2, async () => { await ladder(15); });
        await run("backup", 2, async () => { await looks(20, true); });
        await run("same", 2, same);
        await run("crowd", 2, async () => { await crowd(15); });
        await run("starts", 2, async () => { await starts(3); });
        await run("owed", 2, async () => { await owed(1_500, 15); });
        await run("reading", 8, async () => { await readingBeside(5_000, 2); });
    }
  }
  for (const one of unexpected.slice(0, 40)) tell(`UNEXPECTED: ${one}`);
  tell(`measured to its end; cut off or failed: ${cutOff.length === 0 ? "nothing" : cutOff.toString()}; unexpected: ${String(unexpected.length)}`);
  if (cutOff.length > 0 || unexpected.length > 0) process.exitCode = 1;
} finally {
  for (const forked of children) forked.kill("SIGKILL");
  await Promise.allSettled([patient.close(), product.close()]);
  await Promise.allSettled([source.drop(), target.drop()]);
}
// A connection that a part left open would keep the process.
process.exit();
