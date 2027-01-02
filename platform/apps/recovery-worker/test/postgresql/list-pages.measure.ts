/**
 * Whether the database can pick the page of open tasks (`.github/list-pages.md` has the question, the parts and the bars).
 * usage: node list-pages.measure.ts try|today|people|backup|depth|servers|same <open> <ended> <seconds that the whole may take>. A result begins with READING, a verdict with BAR.
 */
import assert from "node:assert/strict";
import { fork } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import { cpus } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual } from "node:util";

import { decodeWorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentSnapshotReader } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkSnapshotReader, PostgresqlWorkSnapshotService } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { openLists } from "../support/open-lists.ts";
import { copyInstance, copyStored, explain, rowsSeen, tablesOfOne } from "../support/statement-plans.ts";
import type { PlanNode } from "../support/statement-plans.ts";
import { claimedQuery, columns, cursorOf, FakeActorResolver, groupsOf, indexes, joinStored, operations, OperationsAuthorizationPolicy, pageQuery, readPage, readStoredPage, searchQuery, shownTexts, storedPageQuery, TaskAuthorizationPolicy } from "./list-pages.sketch.ts";
import type { Cursor, PageRow, Person } from "./list-pages.sketch.ts";
import type { ServerReport, ServerTask } from "./list-pages.server.ts";

const [kind, openText, endedText, secondsText] = process.argv.slice(2);
const [open, ended] = [Number(openText), Number(endedText)];
assert.ok(["try", "today", "people", "backup", "depth", "servers", "same"].includes(kind!) && open >= 5_000 && ended >= 1);
const isTry = kind === "try";
const endsAt = Date.now() + Number(secondsText) * 1_000;
const baseUrl = process.env.BPMN_TEST_POSTGRES_URL!;
const tasks = "bpmn_platform.work_open_tasks";

const label = `${kind} ${String(open)} open`;
const tell = (text: string) => { console.log(`READING ${label}: ${text}`); };
const bar = (name: string, holds: boolean, figures: string) => { console.log(`BAR ${label}${isTry ? " (too small to decide, shows that the trial works)" : ""}: ${name}: ${holds ? "HOLDS" : "FALLS"}: ${figures}`); };
const at = (sorted: readonly number[], share: number): number => sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? 0;
const ascending = (times: readonly number[]) => times.toSorted((a, b) => a - b);
const inMs = (times: readonly number[], share: number): number => at(ascending(times), share);
const shown = (times: readonly number[]): string => times.length === 0 ? "none"
  : `half under ${inMs(times, 0.5).toFixed(1)} ms, 95 % under ${inMs(times, 0.95).toFixed(1)} ms, 99 % under ${inMs(times, 0.99).toFixed(1)} ms, longest ${inMs(times, 1).toFixed(1)} ms (${String(times.length)})`;
async function timed<Value>(run: () => Promise<Value>): Promise<Readonly<{ ms: number; value: Value }>> {
  const began = performance.now();
  const value = await run();
  return { ms: performance.now() - began, value };
}

const children = new Set<ChildProcess>();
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

const source = migratedDatabase(baseUrl, "pages-source");
const target = migratedDatabase(baseUrl, "pages");
/** The product ends a statement after 5 seconds. Filling in and reading whole lists may take longer. */
const patient: PostgresqlRuntime = createPostgresqlRuntime({
  connectionString: target.connectionString, applicationName: "pages-patient", maxConnections: 8, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000, queryTimeoutMs: 910_000,
  statementTimeoutMs: 900_000, lockTimeoutMs: 120_000, idleInTransactionSessionTimeoutMs: 1_800_000,
});
const count = async (text: string): Promise<number> => Number((await patient.query({ text })).rows[0]?.count);

// ---- The fill

const registrations = ["operate_process_instances", "work_processes"] as const;
const crowdedInstance = "open-3";
/** Somebody without a group, whom the model of one task in a thousand names. */
const ofNobody: Person = { id: "person-named", groups: [] };

async function fill(): Promise<void> {
  await source.createMigrated();
  const p = openLists(source.runtime);
  await p.start("open-0", "past-0");
  await p.turn();
  await p.look();
  await p.turn();
  assert.deepEqual(await p.turn(), [], "the instance that is copied has to be at rest");
  await target.createMigrated();
  // Of the ended one only its registrations stay, and the open ones come behind all that ended.
  await source.runtime.query({ text: "DELETE FROM bpmn_platform.instance_readings WHERE process_instance_id = 'past-0'::bytea" });
  await copyStored(source.runtime, patient, [...tablesOfOne, "operate_incident_snapshot_control", "work_snapshot_control", "instance_look"]);
  await seedInPortions({ first: 1, last: ended - 1 }, async (first, last) => { await copyInstance(patient, "past-0", first, last, 0, registrations); });
  await seedInPortions({ first: 1, last: open - 1 }, async (first, last) => { await copyInstance(patient, "open-0", first, last, ended + 5); });
  for (const [control, table] of [["work_snapshot_control", registrations[1]], ["operate_incident_snapshot_control", registrations[0]]] as const) {
    await patient.query({ text: `UPDATE bpmn_platform.${control} SET population_head = ${String(open + ended + 10)}, settled_losses = ${String(open + ended + 10)} - (SELECT count(*) FROM bpmn_platform.${table})` });
  }
  await patient.query({ text: columns });
  for (const text of shownTexts) await patient.query({ text });
  const { ms: filledInMs } = await timed(async () => await patient.query({
    text: `UPDATE ${tasks} AS task SET group_id = convert_to(made.name, 'UTF8'), place = made.number + 1, search_text = concat_ws(E'\\n', 'review', 'order-' || made.number, convert_from(made.id, 'UTF8'), made.name),
        holder = CASE WHEN made.is_named THEN '${ofNobody.id}'::bytea END, named_person = CASE WHEN made.is_named THEN '${ofNobody.id}'::bytea END,
        task_json = CASE WHEN made.is_named THEN left(replace(task_json, '"id":"reviewers"', '"id":"' || made.name || '"'), -1) || ',"namedPerson":"${ofNobody.id}"}' WHEN made.name = '' THEN replace(task_json, ',"metadata":{"assignment":{"candidates":[{"kind":"group","id":"reviewers"}]}}', '') ELSE replace(task_json, '"id":"reviewers"', '"id":"' || made.name || '"') END
      FROM (
        SELECT id, number, number % 1000 = 11 AS is_named, CASE WHEN number % 500 = 9 THEN '' WHEN number % ${String(open / 10)} = 5 THEN 'group-rare' WHEN number % 3 = 0 THEN 'group-0' ELSE 'group-' || (1 + number % 29) END AS name
        FROM (SELECT process_instance_id AS id, split_part(convert_from(process_instance_id, 'UTF8'), '-', 2)::bigint AS number FROM ${tasks}) AS numbered
      ) AS made WHERE made.id = task.process_instance_id`,
  }));
  tell(`the columns of all open tasks were filled in ${(filledInMs / 1_000).toFixed(1)} s, before the indexes were made, as one statement of a migration would, and with the stored texts, which a migration leaves out`);
  // One instance of the largest group with 437 tasks, near its front.
  await patient.query({
    text: `INSERT INTO ${tasks} (process_instance_id, task_process_instance_id, element_id, activation, task_json, group_id, place, search_text)
      SELECT process_instance_id, task_process_instance_id, element_id, number, replace(task_json, '"activation":1', '"activation":' || number), group_id, place, search_text
      FROM ${tasks}, generate_series(2, 437) AS number WHERE process_instance_id = '${crowdedInstance}'::bytea`,
  });
  await patient.query({
    text: `UPDATE ${tasks} SET holder = convert_to('person-' || (place / 100 % 200), 'UTF8') WHERE place % 100 = 8 AND process_instance_id <> '${crowdedInstance}'::bytea`,
  });
  await patient.query({
    text: `INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id)
      SELECT process_instance_id, task_process_instance_id, element_id, activation, 1, holder FROM ${tasks} WHERE holder IS NOT NULL AND named_person IS NULL`,
  });
  for (const index of indexes) await patient.query({ text: index });
  for (const table of [...tablesOfOne, "work_claims", "work_task_texts"]) await patient.query({ text: `VACUUM (ANALYZE) bpmn_platform.${table}` });
  const [openNow, endedNow, tasksNow] = [
    await count("SELECT count(*) AS count FROM bpmn_platform.open_instances"), await count("SELECT count(*) AS count FROM bpmn_platform.work_processes WHERE observation = 'closed'"), await count(`SELECT count(*) AS count FROM ${tasks}`),
  ];
  assert.ok(openNow === open && endedNow === ended && tasksNow === open + 436, `THE FILL IS WRONG, nothing was measured: ${String(openNow)} open, ${String(endedNow)} ended, ${String(tasksNow)} tasks`);
  const sizes = (await patient.query({ text: `SELECT pg_size_pretty(pg_table_size('${tasks}')) AS tasks, pg_size_pretty(pg_relation_size('bpmn_platform.work_open_tasks_free_idx')) AS free, pg_size_pretty(pg_table_size('bpmn_platform.work_task_texts')) AS texts` })).rows[0];
  tell(`filled and counted by the program under test: ${String(openNow)} open beside ${String(endedNow)} ended, ${String(tasksNow)} tasks; sizes ${JSON.stringify(sizes)}`);
}

/** Lets the rule for more than 20 tasks of one instance and group hold, or nobody stand back. */
async function standBack(from: number): Promise<void> {
  await patient.query({
    text: `UPDATE ${tasks} AS task SET stands_back = placed.number > ${String(from)}
      FROM (SELECT process_instance_id, task_process_instance_id, element_id, activation, row_number() OVER (PARTITION BY process_instance_id, group_id ORDER BY rank, task_process_instance_id, element_id, activation) AS number FROM ${tasks} WHERE process_instance_id = '${crowdedInstance}'::bytea) AS placed
      WHERE (task.process_instance_id, task.task_process_instance_id, task.element_id, task.activation) = (placed.process_instance_id, placed.task_process_instance_id, placed.element_id, placed.activation)`,
  });
}

// ---- The people

const ordinaryGroups = Array.from({ length: 30 }, (_, index) => `group-${String(index)}`);
const people: readonly Person[] = Array.from({ length: 200 }, (_, index) => ({
  id: `person-${String(index)}`,
  groups: index < 2 ? [operations, "group-1"] : index < 12 ? ordinaryGroups.slice(index, index + 20 > 30 ? 30 : index + 20) : index < 17 ? ["group-rare"]
    : index % 3 === 0 ? ["group-0", ordinaryGroups[1 + index % 29]!, ordinaryGroups[1 + (index + 7) % 29]!] : [1, 9, 20].map((more) => ordinaryGroups[1 + (index + more) % 29]!),
}));
const ofLargest: Person = { id: "nobody", groups: ["group-0"] };
const ofVeryMany: Person = { id: "person-of-many", groups: [...ordinaryGroups, ...Array.from({ length: 270 }, (_, index) => `empty-${String(index)}`)] };

async function serve(task: Omit<ServerTask, "connectionString">): Promise<ServerReport> {
  const child = fork(fileURLToPath(new URL("list-pages.server.ts", import.meta.url)), [JSON.stringify({ ...task, connectionString: target.connectionString } satisfies ServerTask)]);
  children.add(child);
  try {
    return await new Promise<ServerReport>((resolve, reject) => {
      child.once("message", (report: ServerReport) => { resolve(report); });
      child.once("exit", (code) => { reject(new Error(`a server ended with ${String(code)} before it told anything`)); });
    });
  } finally {
    children.delete(child);
  }
}

// ---- The work that goes on

let [done, claimed, latestMs] = [0, 0, 0];
/** 33 tasks a second are done at the front of a group and as many come, half of them as those of new instances, and 5 a second are claimed. */
async function work(): Promise<void> {
  const began = Date.now();
  const nameOf = (place: number): string => place < 10 ? "group-0" : `group-${String(1 + place % 29)}`;
  for (let tick = 1; isLoading; tick += 1) {
    const before = performance.now();
    const wanted = Math.floor((Date.now() - began) / 1_000 * 33) - done;
    for (let left = wanted; left > 0; left -= 1) {
      const [from, to] = [nameOf((done * 7) % 30), nameOf((done * 11 + 5) % 30)];
      const { rowCount } = await patient.query({
        text: `WITH ready AS (DELETE FROM ${tasks} WHERE ctid = ANY (ARRAY(SELECT ctid FROM ${tasks} WHERE holder IS NULL AND group_id = $1::bytea ORDER BY rank, stands_back, place, task_process_instance_id, element_id, activation LIMIT 1 FOR UPDATE SKIP LOCKED)) RETURNING *)
          INSERT INTO ${tasks} (process_instance_id, task_process_instance_id, element_id, activation, task_json, group_id, place, search_text)
          SELECT process_instance_id, task_process_instance_id, element_id, activation + 1000, replace(replace(task_json, '"activation":' || activation, '"activation":' || (activation + 1000)), '"id":"' || $3::text || '"', '"id":"' || $4::text || '"'),
            $2::bytea, CASE WHEN $5::boolean THEN place ELSE $6::bigint END, search_text FROM ready`,
        values: [Buffer.from(from), Buffer.from(to), from, to, done % 2 === 0, open + 1_000 + done],
      });
      if (rowCount !== 1) unexpected.push("a task that was to be done was not there");
      done += 1;
    }
    for (const due = Math.floor((Date.now() - began) / 1_000 * 5); claimed < due; claimed += 1) {
      await patient.transaction(async (session) => {
        const { rows: [row] } = await session.query({
          text: `UPDATE ${tasks} SET holder = $1 WHERE ctid = ANY (ARRAY(SELECT ctid FROM ${tasks} WHERE holder IS NULL AND group_id = $2::bytea AND (rank, stands_back, place) > (50, false, $3::bigint) ORDER BY rank, stands_back, place LIMIT 1 FOR UPDATE SKIP LOCKED))
            RETURNING process_instance_id, task_process_instance_id, element_id, activation`,
          values: [Buffer.from(`person-${String(claimed % 200)}`), Buffer.from(nameOf(claimed % 30)), (claimed * 7_919) % Math.floor(open / 2)],
        });
        if (row === undefined) return;
        await session.query({
          text: "INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id) VALUES ($1, $2, $3, $4, 1, $5) ON CONFLICT DO NOTHING",
          values: [row.process_instance_id, row.task_process_instance_id, row.element_id, row.activation, Buffer.from(`person-${String(claimed % 200)}`)],
        });
      });
    }
    latestMs = Math.max(latestMs, performance.now() - before);
    await pause(Math.max(1, began + tick * 250 - Date.now()));
  }
}

// ---- The parts

const nodesOf = (node: PlanNode): readonly PlanNode[] => [node, ...(node.Plans ?? []).flatMap(nodesOf)];
async function plan(name: string, query: PostgresqlQuery): Promise<void> {
  const explained = await explain(patient, "ANALYZE, BUFFERS", query, "SELECT 1");
  const steps = nodesOf(explained.Plan).filter((node) => node["Relation Name"] !== undefined && rowsSeen(node) > 0).map((node) => `${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"]!} ${String(rowsSeen(node))}`);
  tell(`${name}: planned in ${explained["Planning Time"].toFixed(1)} ms, ran ${explained["Execution Time"].toFixed(1)} ms, compiling took ${String(explained.JIT?.Timing.Total ?? 0)} ms: ${steps.join("; ").slice(0, 1_500)}`);
}

/** What a look consists of today. */
async function today(): Promise<void> {
  const asked: PostgresqlQuery[] = [];
  const noted = { ...patient, query: async (query: PostgresqlQuery) => { asked.push(query); return await patient.query(query); } } as unknown as PostgresqlRuntime;
  const reportUnread = (failure: unknown): void => { unexpected.push(`today: ${String(failure)}`); };
  const work = new PostgresqlWorkSnapshotReader({ runtime: noted, maxAgeMs: 86_400_000, reportUnread });
  const incidents = new PostgresqlIncidentSnapshotReader({ runtime: noted, maxAgeMs: 86_400_000, maxIncidentsPerProcess: 10, shownEntries: 500, reportUnread });
  const lists: readonly (readonly [string, () => Promise<unknown>])[] = [["open tasks", async () => await work.read()], ["incidents", async () => await incidents.read()]];
  for (const [name, read] of lists) {
    asked.length = 0;
    await read();
    const [query] = asked;
    for (let round = 1; round <= 3; round += 1) {
      const [whole, raw] = [await timed(read), await timed(async () => await patient.query(query!))];
      const explained = await explain(patient, "ANALYZE, TIMING OFF", query!, "SELECT 1");
      tell(`today, ${name}, round ${String(round)}: a look ${whole.ms.toFixed(0)} ms; of it the statement within the database ${explained["Execution Time"].toFixed(0)} ms, with the rows brought to the server ${raw.ms.toFixed(0)} ms (${String(raw.value.rows.length)} rows), so what the server makes of them ${(whole.ms - raw.ms).toFixed(0)} ms`);
    }
  }
  for (const [name, text] of [
    ["all registrations counted, which a look at either list does twice", `SELECT count(*) FROM bpmn_platform.work_processes`], ["the same of the other list", `SELECT count(*) FROM bpmn_platform.operate_process_instances`],
    ["the time of the newest listing", "SELECT max(listed_at_epoch_ms) FROM bpmn_platform.instance_readings"], ["the open ones counted", "SELECT count(*) FROM bpmn_platform.work_processes WHERE observation IN ('active', 'indeterminate')"],
  ] as const) {
    const times: number[] = [];
    for (let round = 0; round < 5; round += 1) times.push((await timed(async () => await patient.query({ text }))).ms);
    tell(`today, ${name}: ${shown(times)}`);
  }
}

/** The people and a clock beside the work that goes on, in slices. */
async function looks(seconds: number, holdsSnapshot: boolean): Promise<void> {
  const name = holdsSnapshot ? "beside a backup" : "ordinary";
  await plan(`${name}, before: a first page of ${people[18]!.groups.join(", ")}`, pageQuery(people[18]!, 500, null, 1_001));
  await plan(`${name}, before: a first page of ${String(people[2]!.groups.length)} groups`, pageQuery(people[2]!, 500, null, 1_001));
  await plan(`${name}, before: a first page of 100 in the second form, ${people[18]!.groups.join(", ")}`, storedPageQuery(people[18]!, 100, null, 1_001));
  await plan(`${name}, before: a first page of 100 in the second form, ${String(people[2]!.groups.length)} groups`, storedPageQuery(people[2]!, 100, null, 1_001));
  [isLoading, done, claimed, latestMs] = [true, 0, 0, 0];
  const working = work();
  working.catch(() => undefined);
  const holding = holdsSnapshot ? patient.transaction(async (session) => {
    await session.query({ text: "SET TRANSACTION ISOLATION LEVEL REPEATABLE READ" });
    await session.query({ text: "SELECT count(*) FROM bpmn_platform.instance_look" });
    while (isLoading) await pause(500);
  }) : Promise.resolve();
  holding.catch(() => undefined);
  const from = Date.now();
  const [server, clock] = await Promise.all([
    serve({ how: "people", people, size: 100, form: "stored", seconds }), serve({ how: "clock", people, size: 500, form: "decoded", seconds }),
  ]);
  await plan(`${name}, after: a first page of ${people[18]!.groups.join(", ")}`, pageQuery(people[18]!, 500, null, 1_001));
  await plan(`${name}, after: a first page of the largest group`, pageQuery(ofLargest, 500, null, 1_001));
  await plan(`${name}, after: a first page of 100 in the second form, ${people[18]!.groups.join(", ")}`, storedPageQuery(people[18]!, 100, null, 1_001));
  await plan(`${name}, after: a first page of 100 in the second form, the largest group`, storedPageQuery(ofLargest, 100, null, 1_001));
  isLoading = false;
  await working;
  await holding;
  const slices = 5;
  const inSlice = (all: ServerReport["looks"], index: number): readonly number[] => all.filter(({ at: when }) => when >= from + index * seconds * 1_000 / slices && when < from + (index + 1) * seconds * 1_000 / slices).map(({ ms }) => ms);
  for (let index = 0; index < slices; index += 1) tell(`${name}, slice ${String(index + 1)}: the statement for 500 ${shown(inSlice(clock.looks, index))}; the one of the second form for 100 ${shown(inSlice(clock.storedLooks, index))}; SELECT 1 beside it ${shown(inSlice(clock.nothing, index))}; a look of a person until its answer is written ${shown(inSlice(server.looks, index))}`);
  tell(`${name}: ${String(done)} tasks were done and as many came, ${String(claimed)} were claimed; the work came at most ${latestMs.toFixed(0)} ms at a time; the one server of the 200 people used ${(100 * server.cpuMs / server.tookMs).toFixed(0)} % of one processor`);
  const failures = [...server.failures, ...clock.failures];
  if (failures.length > 0) unexpected.push(`${name}: ${String(failures[0])}`);
  if (done < 0.95 * 33 * seconds) unexpected.push(`${name}: THE WORK WAS NOT THERE, ${String(done)} tasks were done`);
  if (server.looks.length < 0.9 * people.length * seconds / 5.5) unexpected.push(`${name}: THE PEOPLE WERE NOT THERE, ${String(server.looks.length)} looks`);
  if (server.unusable > 0) unexpected.push(`${name}: ${String(server.unusable)} stored texts could not be used`);
  if (holdsSnapshot) {
    const lastOf = (all: ServerReport["looks"]): readonly number[] => all.filter(({ at: when }) => when >= from + seconds * 800).map(({ ms }) => ms);
    const [last, lastStored] = [lastOf(clock.looks), lastOf(clock.storedLooks)];
    bar("p2a, beside a backup a first page of 100 in the second form takes at most 20 ms", lastStored.length > 0 && inMs(lastStored, 0.99) <= 20, `in the last fifth ${shown(lastStored)}`);
    bar("p2, beside a backup a first page takes at most 20 ms", last.length > 0 && inMs(last, 0.99) <= 20, `in the last fifth ${shown(last)}`);
    return;
  }
  bar("p1, a first page takes at most 20 ms", clock.looks.length > 0 && inMs(clock.looks.map(({ ms }) => ms), 0.99) <= 20, shown(clock.looks.map(({ ms }) => ms)));
  bar("p1a, a first page of 100 in the second form takes at most 20 ms", clock.storedLooks.length > 0 && inMs(clock.storedLooks.map(({ ms }) => ms), 0.99) <= 20, shown(clock.storedLooks.map(({ ms }) => ms)));
  bar("p3, no page has a task that the person may not see", server.looks.length > 0 && server.hidden === 0, `${String(server.hidden)} in ${String(server.looks.length)} pages`);
}

async function depth(): Promise<void> {
  const size = 500;
  const person = people.find(({ groups }) => groups.includes("group-0") && groups.length === 3)!;
  const depths = new Map<number, Cursor | null>([[0, null]]);
  let [after, seen]: [Cursor | null, number] = [null, 0];
  const wanted = [1_000, 10_000, 50_000, 100_000].filter((many) => many < open / 4);
  while (seen < (wanted.at(-1) ?? 0)) {
    const rows = await readPage(patient, person, size, after, 0);
    if (rows.length <= size) break;
    after = cursorOf(rows[size - 1]!);
    seen += size;
    if (wanted.includes(seen)) depths.set(seen, after);
  }
  const slowestOf = async (name: string, read: (cursor: Cursor | null) => Promise<unknown>): Promise<readonly number[]> => {
    const slowest: number[] = [];
    for (const [many, cursor] of depths) {
      const times: number[] = [];
      for (let round = 0; round < 20; round += 1) times.push((await timed(async () => await read(cursor))).ms);
      slowest.push(inMs(times, 1));
      tell(`${name} after ${String(many)} tasks: ${shown(times)}`);
    }
    return slowest;
  };
  const slowest = await slowestOf("a page", async (cursor) => await readPage(patient, person, size, cursor, 1_001));
  const slowestStored = await slowestOf("a page of 100 in the second form", async (cursor) => await readStoredPage(patient, person, 100, cursor, 1_001));
  await plan("the page of 100 in the second form after the most tasks", storedPageQuery(person, 100, [...depths.values()].at(-1)!, 1_001));
  bar("d1a, every next page of 100 in the second form takes at most 20 ms", depths.size === wanted.length + 1 && Math.max(...slowestStored) <= 20, `the slowest after ${[...depths.keys()].join(", ")} tasks: ${slowestStored.map((ms) => ms.toFixed(1)).join(", ")} ms`);
  await plan("the page after the most tasks", pageQuery(person, size, [...depths.values()].at(-1)!, 1_001));
  bar("d1, every next page takes at most 20 ms", depths.size === wanted.length + 1 && Math.max(...slowest) <= 20, `the slowest after ${[...depths.keys()].join(", ")} tasks: ${slowest.map((ms) => ms.toFixed(1)).join(", ")} ms`);
  const repeat = async (name: string, query: PostgresqlQuery): Promise<number> => {
    const times: number[] = [];
    let rows = 0;
    for (let round = 0; round < 5; round += 1) {
      const { ms, value } = await timed(async () => await patient.query(query));
      times.push(ms);
      rows = value.rows.length;
    }
    tell(`${name}: ${shown(times)}, ${String(rows)} rows`);
    return inMs(times, 1);
  };
  for (const [whose, person] of [["300 groups", ofVeryMany], ["no group", ofNobody]] as const) {
    await repeat(`a first page of 500 for ${whose}`, pageQuery(person, 500, null, 1_001));
    for (const many of [100, 500]) await repeat(`a first page of ${String(many)} in the second form for ${whose}`, storedPageQuery(person, many, null, 1_001));
  }
  await repeat("the claimed tasks of everybody, 500", claimedQuery(501));
  await plan("the claimed tasks of everybody", claimedQuery(501));
  for (const [whose, groups] of [["the largest group", groupsOf(ofLargest)], ["twenty groups", groupsOf(people[2]!)]] as const) {
    await repeat(`all free tasks of ${whose} counted without an end`, { text: `SELECT count(*) FROM ${tasks} WHERE holder IS NULL AND group_id = ANY ($1::bytea[])`, values: [groups] });
  }
  const forms: number[] = [];
  for (const isNarrow of [false, true]) {
    const times: number[] = [];
    for (const word of ["review", "order-299997", "nobody-has-this"]) times.push(await repeat(`search in the largest group, ${isNarrow ? "a narrow table" : "the text beside the task"}, “${word}”`, searchQuery(groupsOf(ofLargest), [word], 501, isNarrow)));
    forms.push(Math.max(...times));
    await plan(`search for a word that nobody has, ${isNarrow ? "a narrow table" : "the text beside the task"}`, searchQuery(groupsOf(ofLargest), ["nobody-has-this"], 501, isNarrow));
  }
  bar("d2, a search takes at most 300 ms in one of its forms", Math.min(...forms) <= 300, `the slowest word ${forms[0]!.toFixed(0)} ms beside the task and ${forms[1]!.toFixed(0)} ms in a narrow table`);
}

async function servers(seconds: number): Promise<void> {
  const shares: string[] = [];
  let isEnough = false;
  for (const [name, size, form] of [
    ["pages of 500", 500, "decoded"], ["pages of 100", 100, "decoded"], ["pages of 500, decoded ones kept", 500, "kept"], ["pages of 100 in the second form", 100, "stored"], ["pages of 500 in the second form", 500, "stored"],
  ] as const) {
    const perSecond: number[] = [];
    for (const many of [1, 2, 3]) {
      const reports = await Promise.all(Array.from({ length: many }, async () => await serve({ how: "all", people, size, form, seconds })));
      const all = reports.reduce((sum, { looks: own }) => sum + own.length, 0);
      const cpuMs = reports.reduce((sum, { cpuMs: own }) => sum + own, 0) / Math.max(1, all);
      perSecond.push(reports.reduce((sum, { looks: own, tookMs }) => sum + own.length / (tookMs / 1_000), 0));
      tell(`${name}, ${String(many)} server${many === 1 ? "" : "s"}: ${perSecond.at(-1)!.toFixed(1)} looks a second, each ${cpuMs.toFixed(1)} ms of a server's processor, ${(reports[0]!.bytes / Math.max(1, reports[0]!.looks.length) / 1_000).toFixed(0)} KB; ${shown(reports.flatMap(({ looks: own }) => own.map(({ ms }) => ms)))}`);
      if (reports.some(({ failures }) => failures.length > 0)) unexpected.push(`${name}: ${String(reports.flatMap(({ failures }) => failures)[0])}`);
      if (reports.some(({ unusable }) => unusable > 0)) unexpected.push(`${name}: stored texts could not be used`);
      if (many !== 1) continue;
      const share = `${name} ${(100 * cpuMs * people.length / 5 / 1_000).toFixed(0)} %`;
      if (form === "stored") {
        if (size === 100) bar("v2a, 200 people take at most half of a server's thread with pages of 100 in the second form", all > 0 && cpuMs * people.length / 5 <= 500, share);
        else tell(`200 people would take of a server's thread: ${share}`);
        continue;
      }
      shares.push(share);
      isEnough ||= cpuMs * people.length / 5 <= 500;
    }
    if (size === 100 && form === "stored") bar("v1a, two servers give 1.7 times the looks of one with pages of 100 in the second form", perSecond[1]! >= 1.7 * perSecond[0]!, perSecond.map((each) => each.toFixed(1)).join(", ") + " a second with one, two and three");
    if (size === 500 && form === "decoded") bar("v1, two servers give 1.7 times the looks of one", perSecond[1]! >= 1.7 * perSecond[0]!, perSecond.map((each) => each.toFixed(1)).join(", ") + " a second with one, two and three");
  }
  bar("v2, 200 people take at most half of a server's thread in one of the forms", isEnough, shares.join(", "));
}

/** Three tasks of the small group and one that is brought into it are spoiled in a transaction that is taken back, and the trigger that would mend them rests meanwhile. */
async function damagedTexts(): Promise<void> {
  const person: Person = { id: "nobody", groups: ["group-rare"] };
  const takenBack = new Error("taken back");
  await patient.transaction(async (session) => {
    const before = joinStored(person, await readStoredPage(session, person, 100, null), 100);
    const firstOf = async (group: string, many: number): Promise<readonly unknown[]> =>
      (await session.query({ text: `SELECT process_instance_id AS id FROM ${tasks} WHERE group_id = $1::bytea AND holder IS NULL ORDER BY place LIMIT $2`, values: [Buffer.from(group), many] })).rows.map(({ id }) => id);
    const keys = [...await firstOf("group-rare", 3), ...await firstOf("group-1", 1)];
    await session.query({ text: `ALTER TABLE ${tasks} DISABLE TRIGGER USER` });
    for (const [index, change] of ["shown_json = replace(shown_json, '\"state\":\"active\"', '\"state\":\"actxve\"')", "named_person = '${ofNobody.id}'::bytea", "shown_form = 2", "group_id = 'group-rare'::bytea"].entries()) {
      await session.query({ text: `UPDATE ${tasks} SET ${change} WHERE process_instance_id = $1`, values: [keys[index]] });
    }
    const after = joinStored(person, await readStoredPage(session, person, 100, null), 100);
    const countOf = ({ json }: Readonly<{ json: string }>): number => decodeWorkTaskSnapshot(JSON.parse(json)).tasks.length;
    const isHeld = before.damaged + before.ofOtherForm === 0 && after.damaged === 3 && after.ofOtherForm === 1 && countOf(after) === countOf(before) - 3;
    bar("x1, a changed text, a changed group, a changed person and a text of another form are recognized and not used", isHeld, `${String(countOf(before))} tasks before and ${String(countOf(after))} after; ${String(after.damaged)} damaged and ${String(after.ofOtherForm)} of another form`);
    if (!isHeld) unexpected.push("x1: a spoiled text was not recognized");
    throw takenBack;
  }).catch((error: unknown) => { if (error !== takenBack) throw error; });
}

/** Whether PostgreSQL makes of a text what the search makes of it, so that the migration could fill in the searched texts by itself. It has no bar. */
async function lowerCase(): Promise<void> {
  const given = [
    ...Array.from({ length: 0x110000 }, (_, code) => code).filter((code) => code > 0 && (code < 0xd800 || code > 0xdfff)).map((code) => String.fromCodePoint(code)).filter((each) => /[\p{L}\p{M}\p{N}\p{S}]/u.test(each)),
    "ΟΔΟΣ", "ΟΔΟΣ ΑΣ", "ΑΣ.", "Σ", "ΑΣΑ", "İstanbul", "IĞDIR", "STRASSE ẞ", "A\u030A", "e\u0301É", "ǅ ǈ", "ﬃ",
  ];
  for (const how of ['lower(normalize(pair.given, NFC) COLLATE "pg_unicode_fast")', 'lower(normalize(pair.given, NFC) COLLATE "pg_c_utf8")']) {
    try {
      const { rows } = await patient.query({
        text: `SELECT pair.given FROM unnest($1::text[], $2::text[]) AS pair(given, wanted) WHERE ${how} COLLATE "C" <> pair.wanted COLLATE "C"`, values: [given, given.map((each) => each.normalize("NFC").toLowerCase())],
      });
      tell(`${how} differs from the search for ${String(rows.length)} of ${String(given.length)} texts: ${rows.slice(0, 20).map(({ given: each }) => `${String(each)} (${[...String(each)].map((one) => one.codePointAt(0)!.toString(16)).join(" ")})`).join(", ")}`);
    } catch (error: unknown) {
      tell(`${how} could not be asked: ${String(error).slice(0, 200)}`);
    }
  }
}

async function same(): Promise<void> {
  const read = await new PostgresqlWorkSnapshotReader({ runtime: patient, maxAgeMs: 86_400_000, reportUnread: (failure) => { unexpected.push(`same: ${String(failure)}`); } }).read();
  const idOf = (id: Readonly<{ processInstanceId: string; elementId: string; activation: number }>): string => `${id.processInstanceId} ${id.elementId} ${String(id.activation)}`;
  const wantedOf = async (person: Person): Promise<readonly PublicWorkTask[]> => (await new PostgresqlWorkSnapshotService({
    actors: new FakeActorResolver(person as ConstructorParameters<typeof FakeActorResolver>[0]), authorization: new TaskAuthorizationPolicy(operations), operationsAuthorization: new OperationsAuthorizationPolicy(operations),
    shownTasks: 10_000_000, reader: { read: async () => read }, lookup: {} as never, registrations: {} as never, callersOf: () => [], withoutRecord: async () => "none",
  }).listTasks()).value.tasks;
  const pagesOf = async (person: Person, size = 500, readOne: typeof readPage = readPage): Promise<readonly (readonly PageRow[])[]> => {
    const pages: (readonly PageRow[])[] = [];
    for (let after: Cursor | null = null; ;) {
      const rows = await readOne(patient, person, size, after, 1_001);
      pages.push(rows.slice(0, size));
      if (rows.length <= size) return pages;
      after = cursorOf(rows[size - 1]!);
      if (after === null) throw new Error("a person has more than a page of own tasks, which the sketch cannot do");
    }
  };
  const keyOf = (row: PageRow): string => `${Buffer.from(row.task_process_instance_id as Uint8Array).toString()} ${Buffer.from(row.element_id as Uint8Array).toString()} ${String(row.activation)}`;
  const some = [...people.filter((_, index) => index < 2 || index % 5 === 2), ofNobody, { id: "person-of-nothing", groups: [] }, ofVeryMany];
  await standBack(1_000_000);
  let [wrongStored, allStored, firstWrong] = [0, 0, ""];
  for (const person of some) {
    const wanted = await wantedOf(person);
    // As the browser reads an answer: by the strict decoder of the contract.
    const joined = (await pagesOf(person, 100, readStoredPage)).map((rows) => joinStored(person, rows, 100));
    const got = joined.flatMap(({ json }) => decodeWorkTaskSnapshot(JSON.parse(json)).tasks);
    allStored += got.length;
    if (joined.every(({ hidden, ofOtherForm, damaged }) => hidden + ofOtherForm + damaged === 0) && isDeepStrictEqual(got, wanted)) continue;
    wrongStored += 1;
    const first = Math.max(0, wanted.findIndex((task, index) => !isDeepStrictEqual(task, got[index])));
    firstWrong ||= `${person.id}: ${String(got.length)} against ${String(wanted.length)}, ${JSON.stringify(joined.find(({ hidden, ofOtherForm, damaged }) => hidden + ofOtherForm + damaged > 0))?.slice(-60) ?? "all texts used"}, at ${String(first)} ${JSON.stringify(got[first])} against ${JSON.stringify(wanted[first])}`.slice(0, 1_500);
  }
  bar("s3, pages of 100 in the second form have the same tasks with the same content in the same order as today", wrongStored === 0 && allStored > open / 2, `${String(wrongStored)} of ${String(some.length)} people got another list, ${String(allStored)} tasks compared${firstWrong === "" ? "" : `; ${firstWrong}`}`);
  if (wrongStored > 0) unexpected.push(`same, second form: ${firstWrong}`);
  await damagedTexts();
  await lowerCase();
  for (const [name, from] of [["s1, without the rule the same tasks in the same order as today", 1_000_000], ["s2, with the rule the same tasks, each once, and the crowd behind the others", 20]] as const) {
    await standBack(from);
    let [wrong, all, example] = [0, 0, ""];
    for (const person of some) {
      const [wanted, pages] = [(await wantedOf(person)).map(({ task: { id } }) => idOf(id)), await pagesOf(person)];
      const rows = pages.flat();
      const got = rows.map(keyOf);
      all += got.length;
      const isSame = from > 20 ? JSON.stringify(got) === JSON.stringify(wanted) : JSON.stringify(got.toSorted()) === JSON.stringify(wanted.toSorted());
      // Whoever stands back comes behind everybody of the same priority that does not.
      const isBehind = rows.filter(({ section }) => Number(section) === 1).every((row, index, free) => index === 0 || !(free[index - 1]!.stands_back === true && row.stands_back === false && free[index - 1]!.rank === row.rank));
      if (isSame && isBehind) continue;
      wrong += 1;
      const first = got.findIndex((id, index) => id !== wanted[index]);
      example ||= `${person.id}: ${String(got.length)} against ${String(wanted.length)}, the first difference at ${String(first)}: ${String(got[first])} against ${String(wanted[first])}`;
    }
    bar(name, wrong === 0 && all > open / 2, `${String(wrong)} of ${String(some.length)} people got another list, ${String(all)} tasks compared${example === "" ? "" : `; ${example}`}`);
    if (wrong > 0) unexpected.push(`same: ${example}`);
  }
}

// ---- The course of the trial

try {
  tell(`${String(cpus().length)} processors, ${cpus()[0]?.model ?? "unknown"}`);
  const isFilled = await part("the fill", 20 * 60_000, async () => { await fill(); return true; });
  if (isFilled === true) {
    const run = async (name: string, minutes: number, measure: () => Promise<void>): Promise<void> => { await part(name, minutes * 60_000, measure); };
    switch (kind) {
      case "today": await run("today", 10, today); break;
      case "people": await run("people", 13, async () => { await standBack(20); await looks(600, false); }); break;
      case "backup": await run("backup", 13, async () => { await standBack(20); await looks(600, true); }); break;
      case "depth": await run("depth", 10, async () => { await standBack(20); await depth(); }); break;
      case "servers": await run("servers", 10, async () => { await standBack(20); await servers(20); }); break;
      case "same": await run("same", 10, same); break;
      case "try":
        await run("same", 5, same);
        await run("today", 3, today);
        await run("depth", 3, depth);
        await run("people", 2, async () => { await looks(15, false); });
        await run("backup", 2, async () => { await looks(15, true); });
        await run("servers", 3, async () => { await servers(3); });
    }
  }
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
