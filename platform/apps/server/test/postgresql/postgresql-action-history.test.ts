/** Measures what a look at the action history costs after years of use. It belongs to that decision and never to the main branch. */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";
import type { TestContext } from "node:test";

import { PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import {
  decodeIncidentAuditEvent,
  decodeWorkAuditEvent,
  OperatorAuditMaximumEventsPerStream,
  OperatorAuditMaximumStoredJsonBytesPerStream,
} from "@bpmn-lean/platform-contracts";
import type { IncidentAuditEvent, PublicProcessInstanceIdentity, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { OperatorAuditExportService, PostgresqlInstanceReleaseRepository } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

import { actionsPerCancellation, incidentEvents, people, person, workEvents } from "./action-history-population.ts";
import type { Recorded } from "./action-history-population.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** Task events; the operators' stream has one for every fifty of them. */
const events = Number(process.env.BPMN_MEASURED_EVENTS);
/** "reads": what a look costs today and by the design. "round": the design's daily round. "checks": a faster check of everything, and rules of the database. */
const part = process.env.BPMN_MEASURED_PART;
const portion = 5_000;
const pageRows = 51;
/** A task's claim is one action with one event, its completion one action with two. */
const eventsPerAction = 1.5;

const work = { source: "bpmn_platform.work_audit_outbox", sink: "bpmn_platform.audit_work_events", sourceHead: "bpmn_platform.work_audit_source_head", sinkHead: "bpmn_platform.audit_work_sink_head", outcome: "action_outcome" } as const;
const incident = {
  source: "bpmn_platform.operate_incident_action_audit_outbox", sink: "bpmn_platform.audit_incident_events",
  sourceHead: "bpmn_platform.operate_incident_action_audit_source_head", sinkHead: "bpmn_platform.audit_incident_sink_head", outcome: "outcome",
} as const;
const tables = [work.source, work.sink, incident.source, incident.sink];
const marks = "public.measured_stream_checks";

const rounded = (value: number) => Math.round(value * 100) / 100;
const middle = (values: readonly number[], share = 0.5) => rounded([...values].sort((left, right) => left - right)[Math.min(values.length - 1, Math.floor(values.length * share))]!);
const bytes = (text: string) => Buffer.from(text, "utf8");

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number;
  "Shared Hit Blocks": number; "Shared Read Blocks": number; "Temp Written Blocks"?: number; Plans?: readonly PlanNode[];
}>;

if (baseUrl === undefined || !Number.isSafeInteger(events) || (part !== "reads" && part !== "round" && part !== "checks")) {
  test("the cost of the action history requires the explicit real-database witness, BPMN_MEASURED_EVENTS and BPMN_MEASURED_PART", { skip: "not asked for" });
} else {
  /** The limits of a server in shared mode (`createDatabaseRuntime`). Everything is stored under them too. */
  const product = createPostgresqlRuntime({
    connectionString: baseUrl, applicationName: "action-history-product", maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000,
    queryTimeoutMs: 5_000, statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  /** This measurement's own connection, which waits for the end of what the product would break off. */
  const patient = createPostgresqlRuntime({
    connectionString: baseUrl, applicationName: "action-history-measurement", maxConnections: 2, connectionTimeoutMs: 5_000, idleTimeoutMs: 5_000,
    queryTimeoutMs: 200_000, statementTimeoutMs: 200_000, lockTimeoutMs: 5_000, idleInTransactionSessionTimeoutMs: 60_000,
  });
  const ask = async (text: string, values: readonly unknown[] = []) => (await patient.query({ text, values })).rows;
  const told = (context: TestContext, what: string, value: object) => { context.diagnostic(`ACTION-HISTORY ${JSON.stringify({ events, what, ...value })}`); };
  const timed = async <Result>(run: () => Promise<Result>): Promise<readonly [Result, number]> => {
    const began = performance.now();
    const result = await run();
    return [result, performance.now() - began];
  };

  const taskEvents = workEvents();
  const operatorEvents = incidentEvents();
  const take = <Event>(from: Generator<Recorded<Event>, never>, count: number) => Array.from({ length: count }, () => from.next().value);
  /** An instance from the middle of the time, one whose operator did something, and how many events the people below have. */
  let [oldInstance, repairedInstance] = ["", ""];
  let longestSeedMs = 0;

  const seedStatement = async (text: string, values: readonly unknown[]) => {
    const [, ms] = await timed(async () => await product.query({ text, values }));
    longestSeedMs = Math.max(longestSeedMs, ms);
  };
  const acknowledge = async (stream: typeof work | typeof incident, first: number, last: number) => {
    await seedStatement(`UPDATE ${stream.source} SET delivered = true WHERE ordinal BETWEEN $1 AND $2`, [first, last]);
    await seedStatement(`UPDATE ${stream.sourceHead} SET head = $1`, [last]);
    await seedStatement(`UPDATE ${stream.sinkHead} SET head = $1`, [last]);
  };
  const storeWork = async (items: readonly Recorded<WorkAuditEvent>[]) => {
    const encoded = items.map(({ event }) => JSON.stringify(event));
    // The reader refuses an event that is not written as its decoder writes it.
    assert.equal(JSON.stringify(decodeWorkAuditEvent(JSON.parse(encoded[0]!))), encoded[0]);
    const column = (of: (event: WorkAuditEvent) => string) => items.map(({ event }) => of(event));
    const shared = [items.map(({ ordinal }) => ordinal), column(({ eventId }) => eventId), column(({ action }) => action.actionId), column(({ action }) => action.outcome), encoded];
    await seedStatement(`
      INSERT INTO ${work.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      SELECT ordinal, convert_to(event, 'UTF8'), convert_to(action, 'UTF8'), outcome, json, false
      FROM unnest($1::bigint[], $2::text[], $3::text[], $4::text[], $5::text[]) AS stored (ordinal, event, action, outcome, json)`, shared);
    await seedStatement(`
      INSERT INTO ${work.sink} (ordinal, event_id, action_id, action_outcome, event_json, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind)
      SELECT ordinal, convert_to(event, 'UTF8'), convert_to(action, 'UTF8'), outcome, json, convert_to(actor, 'UTF8'), convert_to(instance, 'UTF8'), convert_to(instance, 'UTF8'), convert_to(element, 'UTF8'), 1, kind
      FROM unnest($1::bigint[], $2::text[], $3::text[], $4::text[], $5::text[], $6::text[], $7::text[], $8::text[], $9::text[]) AS stored (ordinal, event, action, outcome, json, actor, instance, element, kind)`, [
      ...shared, column(({ actorId }) => actorId), column(({ hostingProcessInstanceId }) => hostingProcessInstanceId), column(({ taskId }) => taskId.elementId), column(({ action }) => action.kind),
    ]);
    await acknowledge(work, items[0]!.ordinal, items.at(-1)!.ordinal);
  };
  const storeIncidents = async (items: readonly Recorded<IncidentAuditEvent>[]) => {
    const encoded = items.map(({ event }) => JSON.stringify(event));
    assert.equal(JSON.stringify(decodeIncidentAuditEvent(JSON.parse(encoded[0]!))), encoded[0]);
    const column = (of: (event: IncidentAuditEvent) => string) => items.map(({ event }) => of(event));
    const ordinals = items.map(({ ordinal }) => ordinal);
    const [ids, actions, outcomes] = [column(({ eventId }) => eventId), column(({ actionId }) => actionId), column(({ outcome }) => outcome)];
    const [actors, instances, kinds] = [column(({ actorId }) => actorId), column(({ hostingProcessInstanceId }) => hostingProcessInstanceId), column(({ actionKind }) => actionKind)];
    await seedStatement(`
      INSERT INTO bpmn_platform.operate_process_instances (process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal)
      SELECT convert_to(instance, 'UTF8'), 'Process_Invoice'::bytea, 1, repeat('0', 64), '{}', 'locator'::bytea, 'closed', ordinal
      FROM unnest($1::bigint[], $2::text[], $3::text[]) AS stored (ordinal, instance, outcome) WHERE outcome = 'reserved'`, [ordinals, instances, outcomes]);
    await seedStatement(`
      INSERT INTO bpmn_platform.operate_incident_actions (
        action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind, binding_json, state, result_json)
      SELECT convert_to(action, 'UTF8'), convert_to(actor, 'UTF8'), convert_to(instance, 'UTF8'), convert_to(instance, 'UTF8'), 'Activity_BookInvoice'::bytea, 1, 1, kind, '{}', 'committed', '{}'
      FROM unnest($1::text[], $2::text[], $3::text[], $4::text[], $5::text[]) AS stored (action, actor, instance, kind, outcome) WHERE outcome = 'reserved'`, [actions, actors, instances, kinds, outcomes]);
    await seedStatement(`
      INSERT INTO ${incident.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      SELECT ordinal, convert_to(event, 'UTF8'), convert_to(action, 'UTF8'), outcome, json, false
      FROM unnest($1::bigint[], $2::text[], $3::text[], $4::text[], $5::text[]) AS stored (ordinal, event, action, outcome, json)`, [ordinals, ids, actions, outcomes, encoded]);
    await seedStatement(`
      INSERT INTO ${incident.sink} (
        ordinal, event_id, action_id, outcome, event_json, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation, action_kind)
      SELECT ordinal, convert_to(event, 'UTF8'), convert_to(action, 'UTF8'), outcome, json, convert_to(actor, 'UTF8'), convert_to(instance, 'UTF8'), convert_to(instance, 'UTF8'), 'Activity_BookInvoice'::bytea, 1, 1, kind
      FROM unnest($1::bigint[], $2::text[], $3::text[], $4::text[], $5::text[], $6::text[], $7::text[], $8::text[]) AS stored (ordinal, event, action, outcome, json, actor, instance, kind)`,
    [ordinals, ids, actions, outcomes, encoded, actors, instances, kinds]);
    await acknowledge(incident, ordinals[0]!, ordinals.at(-1)!);
  };

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"].map((owner) =>
        fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url))),
    });
    await ask("CREATE EXTENSION IF NOT EXISTS pg_buffercache");
    await ask(`CREATE TABLE IF NOT EXISTS ${marks} (stream text PRIMARY KEY, checked_through bigint NOT NULL, damaged_ordinal bigint)`);
    await ask(`INSERT INTO ${marks} VALUES ('work', 0, NULL), ('incident', 0, NULL) ON CONFLICT DO NOTHING`);
  });
  after(async () => {
    await patient.close();
    await product.close();
  });

  /** Empties PostgreSQL's own cache of the four tables and, where the workflow allows it, the operating system's of all files. */
  const evict = async () => {
    await ask("CHECKPOINT");
    await ask(`SELECT pg_buffercache_evict_relation(relation) FROM (
      SELECT stored::regclass AS relation FROM unnest($1::text[]) AS stored
      UNION ALL SELECT indexrelid::regclass FROM pg_index JOIN unnest($1::text[]) AS stored ON indrelid = stored::regclass) AS relations`, [tables]);
    if (process.env.BPMN_MEASURE_EMPTIES_FILE_CACHE === "yes") execFileSync("sudo", ["-n", "sh", "-c", "sync; echo 3 > /proc/sys/vm/drop_caches"]);
  };

  /** What the plan that PostgreSQL took really did. */
  const explained = async ({ text, values = [] }: PostgresqlQuery) => {
    const [row] = await ask(`EXPLAIN (ANALYZE, BUFFERS, TIMING OFF, FORMAT JSON) ${text}`, values);
    const [{ Plan: plan, "Execution Time": ms }] = (row as { "QUERY PLAN": [{ Plan: PlanNode; "Execution Time": number }] })["QUERY PLAN"];
    const scans: string[] = [];
    let [rowsRead, spilled] = [0, 0];
    const visit = (node: PlanNode) => {
      const from = node["Index Name"] ?? node["Relation Name"];
      const children = node.Plans ?? [];
      if (from !== undefined && !children.some((child) => child["Index Name"] !== undefined)) {
        const rows = Math.round((node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0)) * node["Actual Loops"]);
        rowsRead += rows;
        scans.push(`${node["Node Type"]} ${from} ${String(rows)}`);
      } else if (/Join|Aggregate|Sort|Gather/u.test(node["Node Type"])) scans.push(node["Node Type"]);
      spilled = Math.max(spilled, node["Temp Written Blocks"] ?? 0);
      for (const child of children) visit(child);
    };
    visit(plan);
    return { ms: rounded(ms), rowsRead, hit: plan["Shared Hit Blocks"], read: plan["Shared Read Blocks"], spilled, plan: scans.reduce((all, scan) => `${all} < ${scan}`) };
  };

  type Answer = Readonly<{ rows: number } | { refused: string }>;
  const answerOf = async (run: () => Promise<number>): Promise<Answer> => {
    try {
      return { rows: await run() };
    } catch (error: unknown) {
      const { code, message } = error as Error & Readonly<{ code?: string }>;
      return { refused: code ?? message };
    }
  };
  /** The shipped reader over `runtime`, and the statements that it sends. */
  const watched = (runtime: PostgresqlRuntime) => {
    const sent: PostgresqlQuery[] = [];
    const database = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); },
      transaction: async () => assert.fail("a read opens no transaction"),
    } as unknown as PostgresqlRuntime;
    return { sent, database };
  };
  const measureRead = async (context: TestContext, what: string, read: (database: PostgresqlRuntime) => Promise<number>) => {
    const underLimits = watched(product);
    await evict();
    const [cold, coldMs] = await timed(async () => await answerOf(async () => await read(underLimits.database)));
    const statements = [...underLimits.sent];
    const warm: number[] = [];
    let answer = cold;
    for (let turn = 0; turn < 3; turn += 1) {
      const [again, ms] = await timed(async () => await answerOf(async () => await read(underLimits.database)));
      answer = again;
      warm.push(ms);
    }
    // A refused export sent one statement and never the others, so all of them are taken from a reader that is allowed to finish.
    const unlimited = watched(patient);
    const [finished, unlimitedMs] = await timed(async () => await answerOf(async () => await read(unlimited.database)));
    told(context, what, { productLimitsCold: { ...cold, ms: rounded(coldMs) }, productLimitsWarm: { ...answer, ms: middle(warm) }, withoutLimitWarm: { ...finished, ms: rounded(unlimitedMs) }, statements: unlimited.sent.length });
    assert.ok(statements.length > 0 && "rows" in finished, JSON.stringify(finished));
    for (const [index, statement] of unlimited.sent.entries()) {
      await evict();
      const coldPlan = await explained(statement);
      told(context, `${what}: plan ${String(index + 1)}`, { cold: coldPlan, warm: await explained(statement) });
    }
  };

  const limits = { maxEvents: OperatorAuditMaximumEventsPerStream, maxStoredBytes: OperatorAuditMaximumStoredJsonBytesPerStream };
  const busiest = person(1);
  const halfway = person(people / 2);

  test("the stored actions", { timeout: 360_000 }, async (context) => {
    const [stored] = await ask(`SELECT head::text FROM ${work.sinkHead}`);
    assert.equal(stored!.head, "0", "the database holds nothing yet");
    // So much is written at once that the usual size of the log would force one checkpoint after another; it is put back below.
    await ask("ALTER SYSTEM SET max_wal_size = '8GB'");
    await ask("SELECT pg_reload_conf()");
    const [, ms] = await timed(async () => {
      for (let first = 0; first < events; first += portion) {
        const items = take(taskEvents, Math.min(portion, events - first));
        if (oldInstance === "" && first + portion > events / 2) oldInstance = items[0]!.event.hostingProcessInstanceId;
        await storeWork(items);
      }
      const operatorCount = events / 50;
      for (let first = 0; first < operatorCount; first += 2_000) {
        const items = take(operatorEvents, Math.min(2_000, operatorCount - first));
        repairedInstance = items[0]!.event.hostingProcessInstanceId;
        await storeIncidents(items);
      }
    });
    await ask("ALTER SYSTEM RESET max_wal_size");
    await ask("SELECT pg_reload_conf()");
    const [, vacuumMs] = await timed(async () => { for (const table of tables) await ask(`VACUUM (ANALYZE) ${table}`); });
    const sizes = await ask(`SELECT stored, pg_table_size(stored::regclass)::text AS bytes, pg_indexes_size(stored::regclass)::text AS indexes FROM unnest($1::text[]) AS stored`, [tables]);
    const counts = await ask(`SELECT convert_from(actor_id, 'UTF8') AS actor, count(*)::text AS events, (count(*) FILTER (WHERE action_kind = 'release'))::text AS releases
      FROM ${work.sink} WHERE actor_id = ANY ($1::bytea[]) GROUP BY actor_id ORDER BY actor_id`, [[busiest, halfway, person(people)].map(bytes)]);
    told(context, "stored", { storedMs: rounded(ms), longestSeedMs: rounded(longestSeedMs), vacuumMs: rounded(vacuumMs), sizes, counts, operatorEvents: events / 50, actionsPerCancellation });
    for (const actionsADay of [200, 2_000, 20_000]) {
      told(context, "days until an installation has so many events", { actionsADay, days: rounded(events / (actionsADay * eventsPerAction)), yearsOf365Days: rounded(events / (actionsADay * eventsPerAction * 365)) });
    }
    assert.ok(longestSeedMs < 5_000);
  });

  if (part === "reads") {
    const tasksOf = (query: Readonly<{ actorId: string; actionKind?: "release" }>) => async (database: PostgresqlRuntime) =>
      (await new PostgresqlAuditRepository(database).search({ ...query, order: "newestFirst", limit: pageRows })).length;
    const operatorsOf = (query: Readonly<{ actionKind?: "cancelIncidentProcess" }>) => async (database: PostgresqlRuntime) =>
      (await new PostgresqlIncidentAuditRepository(database).search({ ...query, order: "newestFirst", limit: pageRows })).length;
    const exported = async (database: PostgresqlRuntime) => {
      const instance: PublicProcessInstanceIdentity = {
        processInstanceId: repairedInstance,
        definition: {
          processId: "Process_Invoice", version: 1, semanticProfile: "bpmn-2.0.2", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
          source: { kind: "bpmnSource", id: "invoice.bpmn", sha256: "0".repeat(64), byteLength: 512, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
        },
      };
      const none = { reconcileAll: async () => undefined };
      return (await new OperatorAuditExportService({
        workOutbox: none, incidentOutbox: none, workAudit: new PostgresqlAuditRepository(database), incidentAudit: new PostgresqlIncidentAuditRepository(database),
        releases: new PostgresqlInstanceReleaseRepository(database),
      }).create(instance)).byteLength;
    };
    // The task actions are always asked for by person, so no filter means only that one.
    const shipped: ReadonlyArray<readonly [string, (database: PostgresqlRuntime) => Promise<number>]> = [
      ["today: task actions of the busiest person, no filter", tasksOf({ actorId: busiest })],
      ["today: task actions of the busiest person, filter 'release'", tasksOf({ actorId: busiest, actionKind: "release" })],
      ["today: operator actions, no filter", operatorsOf({})],
      ["today: operator actions, filter 'cancel'", operatorsOf({ actionKind: "cancelIncidentProcess" })],
      ["today: operator history of one instance, its task actions", async (database) => {
        const { events: found } = await new PostgresqlAuditRepository(database).snapshotHostingProcessInstance(oldInstance, limits);
        assert.ok(found.length >= 6 && found.length < 20, String(found.length));
        return found.length;
      }],
      ["today: operator history and export of one repaired instance, in bytes", exported],
    ];
    for (const [what, read] of shipped) {
      test(what, { timeout: 180_000 }, async (context) => { await measureRead(context, what, read); });
    }

    /** The page as the design reads it: both heads, both ends, the mark, and each of its rows beside its source. */
    const designed = (filter: string, order: "ASC" | "DESC", limit: string) => `
      WITH status AS (
        SELECT source_head.head::text AS source_head, sink_head.head::text AS sink_head,
          (SELECT min(ordinal)::text FROM ${work.source}) AS source_first, (SELECT max(ordinal)::text FROM ${work.source}) AS source_last,
          (SELECT min(ordinal)::text FROM ${work.sink}) AS sink_first, (SELECT max(ordinal)::text FROM ${work.sink}) AS sink_last,
          (SELECT damaged_ordinal::text FROM ${marks} WHERE stream = 'work') AS damaged_ordinal
        FROM ${work.sourceHead} AS source_head CROSS JOIN ${work.sinkHead} AS sink_head
      )
      SELECT status.*, selected.*,
        (source.event_id = selected.event_id AND source.action_id = selected.action_id AND source.action_outcome = selected.action_outcome AND source.event_json = selected.event_json) IS TRUE AS equals_source
      FROM status
      LEFT JOIN LATERAL (
        SELECT ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json
        FROM ${work.sink} WHERE ${filter} ORDER BY ordinal ${order} ${limit}
      ) AS selected ON true
      LEFT JOIN ${work.source} AS source ON source.ordinal = selected.ordinal
      ORDER BY selected.ordinal ${order}`;
    const readDesigned = (query: PostgresqlQuery) => async (database: PostgresqlRuntime) => {
      const { rows } = await database.query(query);
      const status = rows[0]!;
      assert.ok(status.source_head === status.sink_head && status.sink_last === status.sink_head && status.source_last === status.source_head && status.sink_first === "1" && status.source_first === "1");
      assert.equal(status.damaged_ordinal, null);
      if (status.ordinal === null) return 0;
      for (const row of rows) requireAgreement(row);
      return rows.length;
    };
    test("the same looks as the design reads them", { timeout: 120_000 }, async (context) => {
      const newest = `LIMIT ${String(pageRows)}`;
      const releasesOf = (actor: string) => ({ text: designed("actor_id = $1 AND action_kind = 'release'", "DESC", newest), values: [bytes(actor)] });
      const rare = releasesOf(busiest);
      await measureRead(context, "design: task actions of the busiest person, no filter", readDesigned({ text: designed("actor_id = $1", "DESC", newest), values: [bytes(busiest)] }));
      await measureRead(context, "design: task actions of the busiest person, filter 'release'", readDesigned(rare));
      await measureRead(context, "design: task actions of a person in the middle, filter 'release'", readDesigned(releasesOf(halfway)));
      await measureRead(context, "design: operator history of one instance, its task actions", readDesigned({ text: designed("hosting_process_instance_id = $1", "ASC", ""), values: [bytes(oldInstance)] }));
      const [, indexMs] = await timed(async () => await ask(`CREATE INDEX measured_actor_kind ON ${work.sink} (actor_id, action_kind, ordinal)`));
      await ask(`ANALYZE ${work.sink}`);
      told(context, "an index by person and kind built", { ms: rounded(indexMs) });
      await measureRead(context, "design with that index: task actions of the busiest person, filter 'release'", readDesigned(rare));
    });
  } else {
    let head = events;
    /** One action is stored as its module stores it, delivered by the shipped repository and acknowledged; each in a transaction of its own. */
    const write = async (times: number[]) => {
      const [item] = take(taskEvents, 1);
      const [encoded, eventId, actionId] = [JSON.stringify(item!.event), bytes(item!.event.eventId), bytes(item!.event.action.actionId)];
      head += 1;
      assert.equal(item!.ordinal, head);
      const [, ms] = await timed(async () => {
        await product.transaction(async (session) => {
          await session.query({ text: `SELECT head FROM ${work.sourceHead} WHERE singleton = true FOR UPDATE` });
          await session.query({ text: `SELECT event_json FROM ${work.source} WHERE event_id = $1`, values: [eventId] });
          await session.query({ text: `SELECT event_json FROM ${work.source} WHERE action_id = $1 AND action_outcome = $2`, values: [actionId, item!.event.action.outcome] });
          await session.query({ text: `UPDATE ${work.sourceHead} SET head = head + 1 WHERE singleton = true` });
          await session.query({
            text: `INSERT INTO ${work.source} (ordinal, event_id, action_id, action_outcome, event_json, delivered) VALUES ($1, $2, $3, $4, $5, false)`,
            values: [head, eventId, actionId, item!.event.action.outcome, encoded],
          });
        });
        await product.transaction(async (session) => {
          await new PostgresqlAuditRepository(product).applyAuditRecord(session, item!);
          await session.query({ text: `UPDATE ${work.source} SET delivered = true WHERE ordinal = $1`, values: [head] });
        });
      });
      times.push(ms);
    };
    const summary = (times: readonly number[]) => ({ writes: times.length, medianMs: middle(times), slowestTwentiethMs: middle(times, 0.95), slowestMs: middle(times, 1) });
    /** Writes for as long as `beside` runs, and at least so many. */
    const writesBeside = async (beside: Promise<unknown>, atLeast: number) => {
      const times: number[] = [];
      let runs = true;
      const ended = beside.finally(() => { runs = false; });
      ended.catch(() => undefined);
      while (runs || times.length < atLeast) await write(times);
      await ended;
      return summary(times);
    };

    /** Reads every event up to the head once, `size` ordinals at a time, and compares it as the design's Worker would. */
    const round = async (size: number) => {
      const through = head;
      const [statements, decodings]: [number[], number[]] = [[], []];
      const [, ms] = await timed(async () => {
        for (let after = 0; after < through; after += size) {
          const last = Math.min(after + size, through);
          const [{ rows }, statementMs] = await timed(async () => await product.query({
            text: `
              SELECT sink.*, (source.event_id = sink.event_id AND source.action_id = sink.action_id AND source.action_outcome = sink.action_outcome AND source.event_json = sink.event_json) IS TRUE AS equals_source
              FROM (SELECT ordinal, event_id, action_id, action_outcome, event_json FROM ${work.source} WHERE ordinal > $1 AND ordinal <= $2) AS source
              FULL JOIN (SELECT ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json
                FROM ${work.sink} WHERE ordinal > $1 AND ordinal <= $2) AS sink USING (ordinal)
              ORDER BY source.ordinal`,
            values: [after, last],
          }));
          const began = performance.now();
          assert.equal(rows.length, last - after);
          for (const row of rows) requireAgreement(row);
          decodings.push(performance.now() - began);
          statements.push(statementMs);
          await product.query({ text: `UPDATE ${marks} SET checked_through = $1 WHERE stream = 'work'`, values: [last] });
        }
      });
      return { portions: statements.length, size, totalMs: rounded(ms), statementMedianMs: middle(statements), longestStatementMs: middle(statements, 1), comparisonMedianMs: middle(decodings), longestComparisonMs: middle(decodings, 1) };
    };

    const writesAlone = async () => {
      const times: number[] = [];
      for (let turn = 0; turn < 50; turn += 1) await write([]);
      for (let turn = 0; turn < 500; turn += 1) await write(times);
      return summary(times);
    };

    if (part === "round") test("the daily round, and a write beside it", { timeout: 300_000 }, async (context) => {
      told(context, "a write alone", await writesAlone());
      await evict();
      told(context, "one whole round, cold, without a pause", await round(1_000));
      const running = round(1_000);
      told(context, "a write beside a round without a pause", { ...await writesBeside(running, 200), round: await running });
      const reader = new PostgresqlAuditRepository(product);
      const looks: number[] = [];
      let refused = 0;
      const looking = (async () => {
        const until = performance.now() + 15_000;
        while (performance.now() < until) {
          const [answer, ms] = await timed(async () => await answerOf(async () => (await reader.search({ actorId: busiest, order: "newestFirst", limit: pageRows })).length));
          if ("refused" in answer) refused += 1;
          looks.push(ms);
        }
      })();
      // Between the store and the delivery of an event the reader refuses, as it promises.
      told(context, "a write beside today's page, one look after another", { ...await writesBeside(looking, 200), looks: looks.length, refused, lookMedianMs: middle(looks) });
    });

    if (part === "checks") test("a faster check of everything in each look", { timeout: 300_000 }, async (context) => {
      told(context, "a write alone", await writesAlone());
      for (const table of [work.source, work.sink]) await ask(`VACUUM (ANALYZE) ${table}`);
      const measure = async (what: string, query: PostgresqlQuery) => {
        await evict();
        const cold = await explained(query);
        const [warm, again] = [await explained(query), await explained(query)];
        const [answer] = await ask(query.text, query.values ?? []);
        assert.deepEqual([answer!.stored, answer!.first, answer!.last, answer!.whole], [String(head), "1", String(head), true]);
        told(context, what, { cold, warm: { ...warm, ms: Math.min(warm.ms, again.ms) } });
      };
      const agreed = `COALESCE(sink.actor_id = $1, false) = (strpos(sink.event_json, $2) > 0)`;
      await measure("one pass over both tables", {
        text: `
          SELECT count(*)::text AS stored, min(ordinal)::text AS first, max(ordinal)::text AS last, bool_and((
            source.event_id = sink.event_id AND source.action_id = sink.action_id AND source.action_outcome = sink.action_outcome AND source.event_json = sink.event_json AND ${agreed}) IS TRUE) AS whole
          FROM ${work.source} AS source FULL JOIN ${work.sink} AS sink USING (ordinal)`,
        values: [bytes(busiest), `"actorId":${JSON.stringify(busiest)}`],
      });

      const digest = "(md5(event_json || encode(event_id, 'hex') || encode(action_id, 'hex') || action_outcome))::uuid";
      const ownColumns = `(md5(encode(actor_id, 'hex') || ' ' || encode(task_process_instance_id, 'hex') || ' ' || encode(hosting_process_instance_id, 'hex') || ' ' || encode(task_element_id, 'hex') || ' ' || task_activation::text || action_kind))::uuid`;
      const change = async (what: string, text: string) => { const [, ms] = await timed(async () => await ask(text)); told(context, `stored once: ${what}`, { ms: rounded(ms) }); };
      // The places are for the rules in the next test; here they save writing each table a second time.
      await change("a digest and the place of a delivered event in the source", `ALTER TABLE ${work.source}
        ADD COLUMN measured_digest uuid GENERATED ALWAYS AS (${digest}) STORED, ADD COLUMN measured_delivered bigint GENERATED ALWAYS AS (CASE WHEN delivered THEN ordinal END) STORED`);
      await change("two digests and the place before in the sink", `ALTER TABLE ${work.sink}
        ADD COLUMN measured_digest uuid GENERATED ALWAYS AS (${digest}) STORED, ADD COLUMN measured_columns uuid GENERATED ALWAYS AS (${ownColumns}) STORED,
        ADD COLUMN measured_previous bigint GENERATED ALWAYS AS (NULLIF(ordinal - 1, 0)) STORED`);
      await change("an index of the source's digests", `CREATE UNIQUE INDEX measured_source_digests ON ${work.source} (ordinal) INCLUDE (measured_digest)`);
      await change("an index of the sink's digests", `CREATE UNIQUE INDEX measured_sink_digests ON ${work.sink} (ordinal) INCLUDE (measured_digest, measured_columns)`);
      for (const table of [work.source, work.sink]) await ask(`VACUUM (ANALYZE) ${table}`);
      // The shipped form would compare the columns' digest with one that the write stored; to read it costs the same.
      await measure("one pass over two indexes of digests", {
        text: `
          SELECT count(*)::text AS stored, min(ordinal)::text AS first, max(ordinal)::text AS last,
            bool_and((source.measured_digest = sink.measured_digest AND sink.measured_columns IS NOT NULL) IS TRUE) AS whole
          FROM (SELECT ordinal, measured_digest FROM ${work.source}) AS source FULL JOIN (SELECT ordinal, measured_digest, measured_columns FROM ${work.sink}) AS sink USING (ordinal)`,
      });
      told(context, "a write with the digests", await writesAlone());
    });

    if (part === "checks") test("rules of the database that let no recorded event change or go", { timeout: 300_000 }, async (context) => {
      const change = async (what: string, text: string) => { const [, ms] = await timed(async () => await ask(text)); told(context, `rule: ${what}`, { ms: rounded(ms) }); };
      await change("the source's key with its digest", `ALTER TABLE ${work.source} ADD CONSTRAINT measured_source_key UNIQUE (ordinal, measured_digest)`);
      await change("each event equals its source", `ALTER TABLE ${work.sink} ADD CONSTRAINT measured_has_source FOREIGN KEY (ordinal, measured_digest) REFERENCES ${work.source} (ordinal, measured_digest)`);
      await change("a delivered event is there", `ALTER TABLE ${work.source} ADD CONSTRAINT measured_is_delivered FOREIGN KEY (measured_delivered) REFERENCES ${work.sink} (ordinal)`);
      await change("the event before is there", `ALTER TABLE ${work.sink} ADD CONSTRAINT measured_has_previous FOREIGN KEY (measured_previous) REFERENCES ${work.sink} (ordinal)`);
      const inTheMiddle = Math.floor(events / 2);
      const refused = async (...statements: readonly string[]) => await assert.rejects(patient.transaction(async (session) => {
        for (const text of statements) await session.query({ text, values: [inTheMiddle] });
      }), { code: "23503" });
      // Nothing is indexed for the search of what refers to a row, because nothing ever deletes one; each of these reads a table once.
      await refused(`DELETE FROM ${work.sink} WHERE ordinal = $1`);
      await refused(`DELETE FROM ${work.source} WHERE ordinal = $1`);
      await refused(`UPDATE ${work.sink} SET event_json = event_json || ' ' WHERE ordinal = $1`);
      await refused(`UPDATE ${work.source} SET event_json = event_json || ' ' WHERE ordinal = $1`);
      await refused(`UPDATE ${work.source} SET delivered = false WHERE ordinal = $1`, `DELETE FROM ${work.sink} WHERE ordinal = $1`, `DELETE FROM ${work.source} WHERE ordinal = $1`);
      told(context, "a write with the digests and the rules", await writesAlone());
    });
  }
}

/** The comparison of one stored event with its own columns and with its source, as the shipped reader makes the first of them. */
function requireAgreement(row: PostgresqlRow): void {
  const encoded = String(row.event_json);
  const event = decodeWorkAuditEvent(JSON.parse(encoded));
  const text = (value: unknown) => (value as Buffer).toString("utf8");
  assert.ok(row.equals_source === true && JSON.stringify(event) === encoded && event.eventId === text(row.event_id) && event.actorId === text(row.actor_id) &&
    event.taskId.processInstanceId === text(row.task_process_instance_id) && event.hostingProcessInstanceId === text(row.hosting_process_instance_id) &&
    event.taskId.elementId === text(row.task_element_id) && String(event.taskId.activation) === String(row.task_activation) &&
    event.action.kind === row.action_kind && event.action.actionId === text(row.action_id) && event.action.outcome === row.action_outcome);
}
