/** How PostgreSQL carries out a look at the action history once it is long. The plan of a few events says nothing of it. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import { ActionHistoryCheck, PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { incidentItem, wholeEvents, workItem } from "../support/audit-repository-contract.ts";
import { createOwnDatabase, filledBeforeIndexed, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** Operators act far less often than people do their tasks. */
const streams = { work: { ...storedStreams.work, events: 200_000 }, incident: { ...storedStreams.incident, events: 20_000 } } as const;
const portion = 10_000;
const people = 200;
const instances = 1_000;
const page = { order: "newestFirst", limit: 51 } as const;
/** The newest ten thousand entries in both records, and a little for the page, what is known to be damaged and the heads. */
const mostRowsRead = 25_000;
const limits = { maxEvents: 1_000, maxStoredBytes: 10_000_000 };
const wait = { limitMs: 40, intervalMs: 10 };
/** The one who did everything for a while, from the first to the last of these entries of the longer stream. */
const [busyPerson, busyFrom, busyTo] = ["person-busy", 50_001, 100_000];
/** The person and the instance of the event behind the last one of each stream. */
const [lastPerson, lastInstance] = ["person-1", "start:36:0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b:2:17:18:StartEvent_Invoice-1"];

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Temp Read Blocks"?: number; "Temp Written Blocks"?: number;
  "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number; "Rows Removed by Index Recheck"?: number; Plans?: readonly PlanNode[];
}>;
type Look = Readonly<{
  name: string;
  stream: (typeof streams)[keyof typeof streams];
  /** False where the event behind the last one of the stream does not belong to it. */
  showsLast?: boolean;
  /** Two of its filters have an index, and only the statistics tell PostgreSQL which one selects less. */
  needsStatistics?: true;
  read: (database: PostgresqlRuntime) => Promise<readonly number[]>;
}>;

/** Each `<name>` of an event's JSON is replaced by the column of that name. */
const workJson = JSON.stringify(workItem(1, {
  eventId: "work-event-<ordinal>", actorId: "<person>", recordedAt: "2026-12-29T10:00:00.000Z", hostingProcessInstanceId: "<instance>",
  taskId: { processInstanceId: "<instance>", elementId: "Activity_CheckInvoice", activation: 1 }, action: { kind: "claim", actionId: "work-action-<ordinal>", outcome: "claimed" },
}).event);
const incidentJson = JSON.stringify(incidentItem(1, {
  eventId: "incident-event-<ordinal>", actorId: "<person>", recordedAt: "2026-12-29T10:00:00.000Z", hostingProcessInstanceId: "<instance>",
  incidentId: { effectId: { processInstanceId: "<instance>", elementId: "Activity_BookInvoice", activation: 1 }, generation: 1 }, actionId: "incident-action-<ordinal>",
}).event);
/** The events $1 to $2 with the JSON $3. */
const stored = `
  SELECT ordinal, convert_to(person, 'UTF8') AS person, convert_to(instance, 'UTF8') AS instance,
    replace(replace(replace($3::text, '<ordinal>', ordinal::text), '<person>', person), '<instance>', instance) AS json
  FROM (
    SELECT ordinal, CASE WHEN ordinal BETWEEN ${busyFrom} AND ${busyTo} THEN '${busyPerson}' ELSE 'person-' || (ordinal % ${people}) END AS person,
      'start:36:0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b:2:17:18:StartEvent_Invoice-' || (ordinal % ${instances}) AS instance
    FROM generate_series($1::bigint, $2::bigint) AS ordinal
  ) AS named`;
const identity = (name: string) => `convert_to('${name}-' || ordinal, 'UTF8')`;

const looks: readonly Look[] = [
  {
    name: "a person's task actions", stream: streams.work,
    read: async (database) => (await wholeEvents(new PostgresqlAuditRepository(database, wait).search({ actorId: lastPerson, ...page }))).map(({ ordinal }) => ordinal),
  },
  {
    name: "a filter that nothing of a person matches", stream: streams.work,
    read: async (database) => (await wholeEvents(new PostgresqlAuditRepository(database, wait).search({ actorId: lastPerson, actionKind: "release", ...page }))).map(({ ordinal }) => ordinal),
  },
  {
    name: "one instance's task actions", stream: streams.work,
    read: async (database) => (await new PostgresqlAuditRepository(database, wait).snapshotHostingProcessInstance(lastInstance, limits)).events.map(({ eventId }) => Number(eventId.split("-").at(-1))),
  },
  {
    name: "all operator actions", stream: streams.incident,
    read: async (database) => (await wholeEvents(new PostgresqlIncidentAuditRepository(database, wait).search(page))).map(({ ordinal }) => ordinal),
  },
  {
    name: "one operator's actions", stream: streams.incident,
    read: async (database) => (await wholeEvents(new PostgresqlIncidentAuditRepository(database, wait).search({ actorId: lastPerson, ...page }))).map(({ ordinal }) => ordinal),
  },
  {
    name: "one instance's operator actions", stream: streams.incident,
    read: async (database) => (await new PostgresqlIncidentAuditRepository(database, wait).snapshotHostingProcessInstance(lastInstance, limits)).events.map(({ eventId }) => Number(eventId.split("-").at(-1))),
  },
  {
    name: "what a busy person did in one instance", stream: streams.work, showsLast: false, needsStatistics: true,
    read: async (database) => (await wholeEvents(new PostgresqlAuditRepository(database, wait).search({ actorId: busyPerson, taskProcessInstanceId: lastInstance, ...page }))).map(({ ordinal }) => ordinal),
  },
  {
    name: "one incident's operator actions", stream: streams.incident,
    read: async (database) => (await wholeEvents(new PostgresqlIncidentAuditRepository(database, wait)
      .search({ incidentId: { effectId: { processInstanceId: lastInstance, elementId: "Activity_BookInvoice", activation: 1 }, generation: 1 }, ...page }))).map(({ ordinal }) => ordinal),
  },
];

if (baseUrl === undefined) {
  test("the plans of the action history require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  let database: Awaited<ReturnType<typeof createOwnDatabase>>;
  const run = async (text: string, values: readonly unknown[] = []) => (await database.runtime.query({ text, values })).rows;

  /** The events `first` to `last` of a stream as its producer stores them. */
  const storeSource = async (stream: Look["stream"], first: number, last: number) => {
    if (stream === streams.work) await run(`INSERT INTO ${stream.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
      SELECT ordinal, ${identity("work-event")}, ${identity("work-action")}, 'claimed', json, true, instance FROM (${stored}) AS stored`, [first, last, workJson]);
    else {
      await run(`INSERT INTO bpmn_platform.operate_incident_actions (
        action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind, binding_json, state, result_json)
      SELECT ${identity("incident-action")}, person, instance, instance, 'Activity_BookInvoice'::bytea, 1, 1, 'retryIncident', '{}', 'committed', '{}'
      FROM (${stored}) AS stored`, [first, last, incidentJson]);
      await run(`INSERT INTO ${stream.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
      SELECT ordinal, ${identity("incident-event")}, ${identity("incident-action")}, 'reserved', json, true, instance FROM (${stored}) AS stored`, [first, last, incidentJson]);
    }
    await run(`UPDATE ${stream.sourceHead} SET head = $1`, [last]);
  };
  const deliver = async (stream: Look["stream"], first: number, last: number) => {
    if (stream === streams.work) await run(`INSERT INTO ${stream.sink} (
        ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json)
      SELECT ordinal, ${identity("work-event")}, person, instance, instance, 'Activity_CheckInvoice'::bytea, 1, 'claim', ${identity("work-action")}, 'claimed', json
      FROM (${stored}) AS stored`, [first, last, workJson]);
    else await run(`INSERT INTO ${stream.sink} (
        ordinal, event_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind, action_id, outcome, event_json)
      SELECT ordinal, ${identity("incident-event")}, person, instance, instance, 'Activity_BookInvoice'::bytea, 1, 1, 'retryIncident', ${identity("incident-action")}, 'reserved', json
      FROM (${stored}) AS stored`, [first, last, incidentJson]);
    await run(`UPDATE ${stream.sinkHead} SET head = $1`, [last]);
  };

  before(async () => {
    database = await createOwnDatabase(baseUrl);
    await run(`INSERT INTO bpmn_platform.operate_process_instances (
        process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal)
      SELECT instance, 'process'::bytea, 1, repeat('0', 64), '{}', 'locator'::bytea, 'closed', ordinal FROM (${stored}) AS stored`, [1, instances, ""]);
    for (const stream of Object.values(streams)) {
      await filledBeforeIndexed(database.runtime, [stream.source, stream.sink], async () => {
        for (let first = 1; first <= stream.events; first += portion) {
          await storeSource(stream, first, first + portion - 1);
          await deliver(stream, first, first + portion - 1);
        }
      });
      for (const table of [stream.source, stream.sink]) await run(`VACUUM (ANALYZE) ${table}`);
    }
  });
  after(async () => { await database.drop(); });

  /** The statements of `read` with `part` as the product sends them, and what their plans do together after `setting`, which is undone. */
  const carriedOut = async ({ stream, read }: Pick<Look, "stream" | "read">, setting = "SELECT 1", part = "") => {
    const sent: PostgresqlQuery[] = [];
    const watched = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await database.runtime.query<Row>(query); },
      transaction: async () => assert.fail("a look opens no transaction"),
    } as unknown as PostgresqlRuntime;
    const answer = await read(watched).catch((error: unknown) => error);
    const rowsOf = new Map<string, number>([[stream.source, 0], [stream.sink, 0]]);
    const nodes: string[] = [];
    let [temporaryBlocks, ms] = [0, 0];
    const visit = (node: PlanNode): void => {
      const rows = (node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0) + (node["Rows Removed by Index Recheck"] ?? 0)) * node["Actual Loops"];
      const table = `bpmn_platform.${node["Relation Name"]}`;
      if (rowsOf.has(table)) rowsOf.set(table, rowsOf.get(table)! + rows);
      nodes.push(`${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""} ${rows}`);
      for (const child of node.Plans ?? []) visit(child);
    };
    for (const { text, values = [] } of sent.filter(({ text: statement }) => statement.includes(part))) {
      const explained = await database.runtime.withDedicatedSession(async (session) => {
        await session.query({ text: "BEGIN" });
        try {
          await session.query({ text: setting });
          return (await session.query({ text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${text}`, values })).rows[0];
        } finally {
          await session.query({ text: "ROLLBACK" });
        }
      });
      const [{ Plan: plan, "Execution Time": took }] = (explained as { "QUERY PLAN": [{ Plan: PlanNode; "Execution Time": number }] })["QUERY PLAN"];
      visit(plan);
      temporaryBlocks += (plan["Temp Read Blocks"] ?? 0) + (plan["Temp Written Blocks"] ?? 0);
      ms += took;
    }
    return { answer, statements: sent.length, source: rowsOf.get(stream.source)!, sink: rowsOf.get(stream.sink)!, temporaryBlocks, told: `${setting}: ${ms} ms, ${temporaryBlocks} temporary blocks: ${nodes}` };
  };
  const tables = Object.values(storedStreams).flatMap(({ source, sink }) => [source, sink]);
  const isStored = `ANY (ARRAY[${tables.map((table) => `'${table}'::regclass`)}])`;
  /** What an installation may have otherwise than this one, each of which makes PostgreSQL prefer other plans; the last has no statistics. */
  const settings = [
    "SELECT 1",
    "SET LOCAL work_mem = '1MB'",
    "SET LOCAL work_mem = '1GB'",
    "SET LOCAL max_parallel_workers_per_gather = 0",
    "SET LOCAL enable_seqscan = off",
    "SET LOCAL random_page_cost = 1",
    `WITH forgotten AS (DELETE FROM pg_statistic WHERE starelid = ${isStored}) UPDATE pg_class SET relpages = 1, reltuples = 1 WHERE oid = ${isStored}`,
  ];
  const newestOf = ({ events }: Look["stream"], count: number, step: number) => Array.from({ length: count }, (_, index) => events + 1 - (index + 1) * step);

  for (const look of looks) {
    test(`${look.name}: a look reads a bounded part of the history and writes no temporary file, whatever PostgreSQL expects`, async (context) => {
      for (const setting of look.needsStatistics === true ? settings.slice(0, -1) : settings) {
        const { answer, statements, source, sink, temporaryBlocks, told } = await carriedOut(look, setting);
        context.diagnostic(told);
        assert.ok(Array.isArray(answer), String(answer));
        assert.ok(statements <= 7, String(statements));
        assert.ok(source + sink < mostRowsRead, `${source} and ${sink} rows: ${told}`);
        assert.equal(temporaryBlocks, 0, told);
      }
    });
  }

  test("the daily check reads no more than the last entry of each table to learn whether one stands behind the head", async (context) => {
    for (const [history, stream] of Object.entries(streams)) {
      const read = async (database: PostgresqlRuntime) => {
        await new ActionHistoryCheck(database).step(Buffer.from(history), { deadlineEpochMs: Date.now(), signal: new AbortController().signal });
        return [];
      };
      for (const setting of settings) {
        const { source, sink, told } = await carriedOut({ stream, read }, setting, "AS exceeds");
        context.diagnostic(told);
        assert.ok(source <= 2 && sink <= 2, told);
      }
    }
  });

  test("the daily check counts a long history through each index a part at a time, and goes on where it was", async () => {
    const { events } = streams.work;
    // Every entry is compared already.
    await run(`UPDATE bpmn_platform.action_history_checks SET through_ordinal = $1, checked_ordinal = $1, found_damaged = 0, found_missing = 0,
      counting = '{"counted":{},"under":null,"suspected":null}' WHERE history = 'work'`, [events]);
    const check = new ActionHistoryCheck(database.runtime);
    const counting = async () => (await run("SELECT counting FROM bpmn_platform.action_history_checks WHERE history = 'work'"))[0]!.counting as Readonly<{ counted: Readonly<Record<string, number>> }> | null;
    let [attempts, last]: [number, Awaited<ReturnType<typeof counting>>] = [0, null];
    for (let now = await counting(); now !== null; now = await counting()) {
      last = now;
      const { apply, damage } = await check.step(Buffer.from("work"), { deadlineEpochMs: Date.now(), signal: new AbortController().signal });
      assert.equal(damage, null);
      await database.runtime.transaction(apply);
      attempts += 1;
    }
    // All but the key that was under way in the last attempt: four of the sink and its key, and one of the outbox.
    assert.deepEqual(Object.values(last!.counted), Array.from({ length: 6 }, () => events));
    assert.ok(attempts >= 7 * events / 25_000, String(attempts));
    assert.deepEqual(await run("SELECT result_index_losses FROM bpmn_platform.action_history_checks WHERE history = 'work'"), [{ result_index_losses: [] }]);
  });

  test("a look shows the newest events of a long history", async () => {
    const { work, incident } = streams;
    const shown = [
      newestOf(work, page.limit, people), [], newestOf(work, work.events / instances, instances).toReversed(),
      newestOf(incident, page.limit, 1), newestOf(incident, page.limit, people), newestOf(incident, incident.events / instances, instances).toReversed(),
      Array.from({ length: (busyTo - busyFrom + 1) / instances }, (_, index) => busyTo - instances + 1 - index * instances), newestOf(incident, incident.events / instances, instances),
    ];
    for (const [index, look] of looks.entries()) assert.deepEqual(await look.read(database.runtime), shown[index], look.name);
  });

  test("a look that has to wait reads neither table until then, and neither what is not copied nor a key that lacks an entry hides an event", async (context) => {
    for (const stream of Object.values(streams)) await storeSource(stream, stream.events + 1, stream.events + 1);
    const shows = (events: readonly number[], { stream, showsLast = true }: Look) => !showsLast || events.length === 0 || events.includes(stream.events + 1);
    for (const look of looks) {
      const { answer, statements, source, sink, told } = await carriedOut(look, undefined, "AS exceeds");
      context.diagnostic(`${look.name}: ${told}`);
      if (Array.isArray(answer)) assert.ok(shows(answer, look), look.name);
      else assert.match(String(answer), /notCopied/u);
      assert.ok(statements > 1);
      // Each look at the heads reads the last entry of both.
      assert.ok(source <= statements && sink <= statements, told);
    }
    // An index is not written to until it is ready for it, so it lacks what is stored meanwhile, as one does that lost an entry.
    const setReady = async (ready: boolean) => { await run(`UPDATE pg_index SET indisready = $1 WHERE indrelid = ${isStored}`, [ready]); };
    await setReady(false);
    for (const stream of Object.values(streams)) await deliver(stream, stream.events + 1, stream.events + 1);
    await setReady(true);
    for (const look of looks) {
      const answer: unknown = await look.read(database.runtime).catch((error: unknown) => error);
      if (Array.isArray(answer)) assert.ok(shows(answer, look), look.name);
      else assert.ok(answer instanceof assert.AssertionError && isDeepStrictEqual(answer.actual, [1, 0]), `the entry is neither shown nor marked: ${String(answer)}`);
    }
    for (const { sink } of Object.values(streams)) await run(`REINDEX TABLE ${sink}`);
    for (const look of looks) assert.ok(shows(await look.read(database.runtime), look), look.name);
  });
}
