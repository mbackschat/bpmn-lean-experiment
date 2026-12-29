/** How PostgreSQL carries out a look at the action history once it is long. The plan of a few events says nothing of it. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { incidentItem, workItem } from "../support/audit-repository-contract.ts";
import { createTestRuntime, migrateAuditDatabase, resetDatabase, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** Operators act far less often than people do their tasks. */
const streams = { work: { ...storedStreams.work, events: 100_000 }, incident: { ...storedStreams.incident, events: 20_000 } } as const;
const portion = 10_000;
const people = 200;
const instances = 1_000;
const page = { order: "newestFirst", limit: 51 } as const;
const limits = { maxEvents: 1_000, maxStoredBytes: 10_000_000 };
const wait = { limitMs: 200, intervalMs: 50 };
/** The person and the instance of the event behind the last one of each stream. */
const [lastPerson, lastInstance] = ["person-1", "start:36:0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b:2:17:18:StartEvent_Invoice-1"];

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string;
  "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number; Plans?: readonly PlanNode[];
}>;
type Look = Readonly<{
  name: string;
  stream: (typeof streams)[keyof typeof streams];
  /** The most events that the selection may read beside the one pass over the table. */
  selected: number;
  read: (database: PostgresqlRuntime) => Promise<readonly number[]>;
  /** The index by which it selects, where that is not the order of the stream itself. */
  index: string | null;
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
    SELECT ordinal, 'person-' || (ordinal % ${people}) AS person,
      'start:36:0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b:2:17:18:StartEvent_Invoice-' || (ordinal % ${instances}) AS instance
    FROM generate_series($1::bigint, $2::bigint) AS ordinal
  ) AS named`;
const identity = (name: string) => `convert_to('${name}-' || ordinal, 'UTF8')`;

const looks: readonly Look[] = [
  {
    name: "a person's task actions", stream: streams.work, selected: streams.work.events / people, index: "audit_work_actor_ordinal_idx",
    read: async (database) => (await new PostgresqlAuditRepository(database, wait).search({ actorId: lastPerson, ...page })).map(({ ordinal }) => ordinal),
  },
  {
    name: "a filter that nothing of a person matches", stream: streams.work, selected: streams.work.events / people, index: "audit_work_actor_ordinal_idx",
    read: async (database) => (await new PostgresqlAuditRepository(database, wait).search({ actorId: lastPerson, actionKind: "release", ...page })).map(({ ordinal }) => ordinal),
  },
  {
    name: "one instance's task actions", stream: streams.work, selected: streams.work.events / instances, index: "audit_work_host_ordinal_idx",
    read: async (database) => (await new PostgresqlAuditRepository(database, wait).snapshotHostingProcessInstance(lastInstance, limits)).events.map(({ eventId }) => Number(eventId.split("-").at(-1))),
  },
  {
    name: "all operator actions", stream: streams.incident, selected: page.limit, index: null,
    read: async (database) => (await new PostgresqlIncidentAuditRepository(database, wait).search(page)).map(({ ordinal }) => ordinal),
  },
  {
    name: "one operator's actions", stream: streams.incident, selected: streams.incident.events / people, index: "audit_incident_actor_ordinal_idx",
    read: async (database) => (await new PostgresqlIncidentAuditRepository(database, wait).search({ actorId: lastPerson, ...page })).map(({ ordinal }) => ordinal),
  },
  {
    name: "one instance's operator actions", stream: streams.incident, selected: streams.incident.events / instances, index: "audit_incident_host_ordinal_idx",
    read: async (database) => (await new PostgresqlIncidentAuditRepository(database, wait).snapshotHostingProcessInstance(lastInstance, limits)).events.map(({ eventId }) => Number(eventId.split("-").at(-1))),
  },
];

if (baseUrl === undefined) {
  test("the plans of the action history require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createTestRuntime(baseUrl);
  const run = async (text: string, values: readonly unknown[] = []) => (await runtime.query({ text, values })).rows;

  /** The events `first` to `last` of a stream as its producer stores them. */
  const storeSource = async (stream: Look["stream"], first: number, last: number) => {
    if (stream === streams.work) await run(`INSERT INTO ${stream.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      SELECT ordinal, ${identity("work-event")}, ${identity("work-action")}, 'claimed', json, true FROM (${stored}) AS stored`, [first, last, workJson]);
    else {
      await run(`INSERT INTO bpmn_platform.operate_incident_actions (
        action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind, binding_json, state, result_json)
      SELECT ${identity("incident-action")}, person, instance, instance, 'Activity_BookInvoice'::bytea, 1, 1, 'retryIncident', '{}', 'committed', '{}'
      FROM (${stored}) AS stored`, [first, last, incidentJson]);
      await run(`INSERT INTO ${stream.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      SELECT ordinal, ${identity("incident-event")}, ${identity("incident-action")}, 'reserved', json, true FROM (${stored}) AS stored`, [first, last, incidentJson]);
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
    await migrateAuditDatabase(baseUrl);
    await resetDatabase(runtime);
    await run(`INSERT INTO bpmn_platform.operate_process_instances (
        process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal)
      SELECT instance, 'process'::bytea, 1, repeat('0', 64), '{}', 'locator'::bytea, 'closed', ordinal FROM (${stored}) AS stored`, [1, instances, ""]);
    for (const stream of Object.values(streams)) {
      for (let first = 1; first <= stream.events; first += portion) {
        await storeSource(stream, first, first + portion - 1);
        await deliver(stream, first, first + portion - 1);
      }
      for (const table of [stream.source, stream.sink]) await run(`VACUUM (ANALYZE) ${table}`);
    }
  });
  after(async () => {
    await resetDatabase(runtime);
    await runtime.close();
  });

  /** The first statement of `read`, sent as the product sends it, and what its plan read of each table by which index. */
  const carriedOut = async ({ stream, read }: Look) => {
    const sent: PostgresqlQuery[] = [];
    const watched = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); },
      transaction: async () => assert.fail("a look opens no transaction"),
    } as unknown as PostgresqlRuntime;
    const answer = await read(watched).catch((error: unknown) => error);
    const { text, values = [] } = sent[0]!;
    const [explained] = await run(`EXPLAIN (ANALYZE, FORMAT JSON) ${text}`, values);
    const [{ Plan: plan, "Execution Time": ms }] = (explained as { "QUERY PLAN": [{ Plan: PlanNode; "Execution Time": number }] })["QUERY PLAN"];
    const rowsOf = new Map<string, number>([[stream.source, 0], [stream.sink, 0]]);
    const indexes = new Set<string>();
    const nodes: string[] = [];
    const visit = (node: PlanNode): void => {
      const [table, rows] = [`bpmn_platform.${node["Relation Name"]}`, (node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0)) * node["Actual Loops"]];
      if (rowsOf.has(table)) rowsOf.set(table, rowsOf.get(table)! + rows);
      if (node["Index Name"] !== undefined) indexes.add(node["Index Name"]);
      nodes.push(`${node["Node Type"]} ${node["Index Name"] ?? node["Relation Name"] ?? ""} ${rows}`);
      for (const child of node.Plans ?? []) visit(child);
    };
    visit(plan);
    return { answer, statements: sent.length, source: rowsOf.get(stream.source)!, sink: rowsOf.get(stream.sink)!, indexes, told: `${ms} ms: ${nodes}` };
  };
  const newestOf = ({ events }: Look["stream"], count: number, step: number) => Array.from({ length: count }, (_, index) => events + 1 - (index + 1) * step);

  for (const look of looks) {
    test(`${look.name}: one statement reads both tables once and selects by an index`, async (context) => {
      const { answer, statements, source, sink, indexes, told } = await carriedOut(look);
      context.diagnostic(told);
      assert.ok(Array.isArray(answer), String(answer));
      assert.equal(statements, 1);
      const { events } = look.stream;
      // The rows of parallel workers are told as rounded averages.
      assert.ok(Math.abs(source - events) <= 10, told);
      assert.ok(sink >= events - 10 && sink <= events + look.selected + 10, told);
      if (look.index !== null) assert.ok(indexes.has(look.index), told);
    });
  }

  test("a look shows the newest events of a long history", async () => {
    const { work, incident } = streams;
    const shown = [
      newestOf(work, page.limit, people), [], newestOf(work, work.events / instances, instances).toReversed(),
      newestOf(incident, page.limit, 1), newestOf(incident, page.limit, people), newestOf(incident, incident.events / instances, instances).toReversed(),
    ];
    for (const [index, look] of looks.entries()) assert.deepEqual(await look.read(runtime), shown[index], look.name);
  });

  test("a look that has to wait reads neither table, and one after a delivery by a damaged index is refused until the index is made anew", async (context) => {
    for (const stream of Object.values(streams)) await storeSource(stream, stream.events + 1, stream.events + 1);
    for (const look of looks) {
      const { answer, statements, source, sink, told } = await carriedOut(look);
      context.diagnostic(`${look.name}: ${told}`);
      assert.match(String(answer), /unavailable/u);
      assert.ok(statements > 1);
      assert.deepEqual([source, sink], [0, 0], told);
    }
    // An index is not written to until it is ready for it, so it lacks what is stored meanwhile, as one does that lost an entry.
    const indexes = [...new Set(looks.flatMap(({ index }) => index ?? []))];
    const setReady = async (ready: boolean) => {
      await run("UPDATE pg_index SET indisready = $1 WHERE indexrelid = ANY (SELECT ('bpmn_platform.' || name)::regclass FROM unnest($2::text[]) AS name)", [ready, indexes]);
    };
    await setReady(false);
    try {
      for (const stream of Object.values(streams)) await deliver(stream, stream.events + 1, stream.events + 1);
    } finally {
      await setReady(true);
    }
    for (const look of looks) {
      if (look.index === null || (await look.read(runtime).catch(() => null))?.length === 0) continue;
      const refused: unknown = await look.read(runtime).then(() => null, (error: unknown) => error);
      assert.match(String((refused as Error | null)?.cause), /index does not hold every event/u, look.name);
    }
    for (const index of indexes) await run(`REINDEX INDEX bpmn_platform.${index}`);
    for (const look of looks) {
      const shown = await look.read(runtime);
      if (shown.length > 0) assert.ok(shown.includes(look.stream.events + 1), look.name);
    }
  });
}
