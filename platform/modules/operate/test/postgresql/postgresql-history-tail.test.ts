/** Measures what decides on a recovery step that reads only what is new. It belongs to that decision and never to the main branch. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import type { TestContext } from "node:test";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { current, identity, registration } from "../execution-publication-fixture.ts";
import { executionRows } from "../stored-occurrence-pair-fixture.ts";
import { migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { headAfter, nextPage } from "./timer-cycle-input.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const rounded = (value: number) => Math.round(value * 100) / 100;
const steps = "bpmn_platform.operate_flow_node_occurrences";
const isOpen = `position('"terminal":"' in occurrence_json) = 0`;
const keyText = `split_part(occurrence_json, ',"startRevision":', 1)`;
const indexes = {
  open: `CREATE INDEX measured_open ON ${steps} (hosting_process_instance_id, start_revision, start_index) WHERE ${isOpen}`,
  key: `CREATE UNIQUE INDEX measured_key ON ${steps} (hosting_process_instance_id, md5(${keyText}))`,
  keyInOneValue: `CREATE UNIQUE INDEX measured_key_in_one_value ON ${steps} ((md5(encode(hosting_process_instance_id, 'hex') || ${keyText})::uuid))`,
} as const;
type IndexName = keyof typeof indexes;
const nameOf = (index: IndexName) => /INDEX (\w+) ON/u.exec(indexes[index])![1]!;

if (baseUrl === undefined) {
  test("the cost of a step that reads only what is new requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createPostgresqlRuntime({
    connectionString: baseUrl, applicationName: "operate-history-tail", maxConnections: 2, connectionTimeoutMs: 5_000, idleTimeoutMs: 5_000,
    queryTimeoutMs: 120_000, statementTimeoutMs: 120_000, lockTimeoutMs: 5_000, idleInTransactionSessionTimeoutMs: 60_000,
  });
  const ask = async (text: string, values: readonly unknown[] = []) => (await runtime.query({ text, values })).rows;
  const dropIndexes = async () => { for (const index of Object.keys(indexes)) await ask(`DROP INDEX IF EXISTS bpmn_platform.${nameOf(index as IndexName)}`); };
  before(async () => { await migrateOperateDatabase(baseUrl); });
  after(async () => {
    await dropIndexes();
    await ask(`ALTER TABLE ${steps} RESET (autovacuum_enabled)`);
    await ask("DROP EXTENSION IF EXISTS pg_buffercache");
    await resetOperateDatabase(runtime);
    await runtime.close();
  });

  const told = (context: TestContext, what: string, value: object) => { context.diagnostic(`HISTORY-TAIL ${JSON.stringify({ what, ...value })}`); };

  /** What the plan that PostgreSQL took really did. */
  const explained = async ({ text, values = [] }: PostgresqlQuery) => {
    const [row] = await ask(`EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${text}`, values);
    const [{ Plan: plan, "Execution Time": ms }] = (row as { "QUERY PLAN": [{ Plan: PlanNode; "Execution Time": number }] })["QUERY PLAN"];
    const nodes: string[] = [];
    let filtered = 0;
    const visit = (node: PlanNode) => {
      const by = node["Index Name"] ?? node["Relation Name"];
      nodes.push(by === undefined ? node["Node Type"] : `${node["Node Type"]} ${by}`);
      filtered += (node["Rows Removed by Filter"] ?? 0) * node["Actual Loops"];
      for (const child of node.Plans ?? []) visit(child);
    };
    visit(plan);
    return { ms: rounded(ms), rows: plan["Actual Rows"], filtered, hit: plan["Shared Hit Blocks"], read: plan["Shared Read Blocks"], nodes: nodes.join(" < ") };
  };

  /** Empties PostgreSQL's own cache of the steps; the operating system may still hold them. */
  const evict = async () => {
    await ask("CREATE EXTENSION IF NOT EXISTS pg_buffercache");
    await ask("CHECKPOINT");
    await ask(`SELECT pg_buffercache_evict_relation(relation) FROM (
      SELECT '${steps}'::regclass AS relation UNION ALL SELECT indexrelid::regclass FROM pg_index WHERE indrelid = '${steps}'::regclass) AS relations`);
  };

  const processInstanceId = registration.instance.processInstanceId;
  const key = Buffer.from(processInstanceId);

  for (const inputs of [10_000, 100_000]) {
    test(`a step of the execution after ${String(inputs)} inputs`, { timeout: 180_000 }, async (context) => {
      await resetOperateDatabase(runtime);
      await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance: registration.instance, locator: registration.locator });
      const head = headAfter(inputs);
      const [header] = executionRows({
        identity, status: "healthy" as ExecutionPublicationProjectionImage["status"], headRevision: head, producerHeadRevision: head, batches: [], gaps: [], current: current(head),
      });
      await ask(`
        INSERT INTO bpmn_platform.operate_execution_publications (process_instance_id, identity_json, status, head_revision, producer_head_revision, current_json, last_complete_observed_at_epoch_ms, current_process_status, current_stopped)
        VALUES ($1, $2, 'healthy', $3, $3, $4, 1, 'running', NULL)`, [key, header!.identity_json, head, header!.current_json]);
      // The texts have the length of real ones and no meaning: a step that read them would refuse them.
      await ask(`
        INSERT INTO bpmn_platform.operate_execution_publication_batches (process_instance_id, from_revision, through_revision, command_id, batch_json)
        SELECT $1, greatest(0, 3 * n - 2), 3 * n + 1, convert_to('timer:' || n, 'UTF8'), repeat('x', 515) FROM generate_series(0, $2::int - 1) AS n`, [key, inputs]);
      await ask(`
        INSERT INTO bpmn_platform.operate_execution_publication_records (process_instance_id, revision, batch_from_revision, record_json)
        SELECT $1, r, CASE WHEN r = 1 THEN 0 ELSE 3 * ((r + 1) / 3) - 2 END, repeat('x', 132) FROM generate_series(1, $2::int) AS r`, [key, head]);
      let [statements, rows] = [0, 0];
      const read: PostgresqlQuery[] = [];
      const through = (session: PostgresqlSession): PostgresqlSession => ({
        query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
          const result = await session.query<Row>(query);
          statements += 1;
          rows += result.rows.length;
          if (/^\s*WITH registration/u.test(query.text)) read.push(query);
          return result;
        },
      });
      const watched = {
        ...through(runtime), transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => await runtime.transaction(async (session) => await run(through(session))),
      } as unknown as PostgresqlRuntime;
      const turn = async (done: number) => {
        const began = performance.now();
        const result = await new PostgresqlExecutionRecoveryStep({ runtime: watched, gateway: { observe: async () => ({ kind: "available", page: nextPage(inputs + done) }) } as never }).prepare(key);
        if (result.kind !== "complete") return assert.fail(JSON.stringify(result));
        await watched.transaction(result.apply);
        return performance.now() - began;
      };
      told(context, "execution step before statistics", { inputs, ms: rounded(await turn(0)), plan: await explained(read[0]!) });
      for (const table of ["publications", "publication_batches", "publication_records", "history_gaps"]) await ask(`ANALYZE bpmn_platform.operate_execution_${table}`);
      [statements, rows] = [0, 0];
      const [wal] = await ask("SELECT pg_current_wal_insert_lsn()::text AS lsn");
      const times: number[] = [];
      for (let done = 1; done <= 40; done += 1) times.push(await turn(done));
      const [log] = await ask("SELECT pg_wal_lsn_diff(pg_current_wal_insert_lsn(), $1::pg_lsn)::text AS bytes", [wal!.lsn]);
      times.sort((left, right) => left - right);
      told(context, "execution step", { inputs, logBytesEach: Number(log!.bytes) / 40, medianMs: rounded(times[20]!), slowestMs: rounded(times[39]!), statementsEach: statements / 40, rowsEach: rows / 40, plan: await explained(read[0]!) });
      const [stored] = await ask("SELECT head_revision::text AS head FROM bpmn_platform.operate_execution_publications");
      assert.equal(stored!.head, String(headAfter(inputs + 41)));
    });
  }

  type Subject = Readonly<{ id: string; stepCount: number; open: number }>;
  const subjects: readonly Subject[] = [10_000, 100_000].flatMap((stepCount) => [1, 10, 1_000].map((open) => ({ id: `Subject-${String(stepCount)}-${String(open)}`, stepCount, open })));
  const [endedInstances, stepsEach] = [2_000, 500];

  /** Registers the instances whose ids `ids` selects, with the headers of a history that is whole. */
  const register = async (ids: string, values: readonly unknown[], status: "running" | "completed", ordinalAfter: number) => {
    await ask(`
      INSERT INTO bpmn_platform.operate_process_instances (process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal)
      SELECT convert_to(id, 'UTF8'), 'Process'::bytea, 1, repeat('0', 64), '{}', 'locator'::bytea, ${status === "running" ? "'active'" : "'closed'"}, ${String(ordinalAfter)} + row_number() OVER (ORDER BY id) FROM (${ids}) AS ids`, values);
    await ask(`
      INSERT INTO bpmn_platform.operate_execution_publications (process_instance_id, identity_json, status, head_revision, producer_head_revision, current_json, last_complete_observed_at_epoch_ms, current_process_status)
      SELECT convert_to(id, 'UTF8'), '{}', 'healthy', 100000, 100000, '{}', 1, '${status}' FROM (${ids}) AS ids`, values);
    await ask(`
      INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications (process_instance_id, identity_json, status, head_revision, producer_head_revision, last_complete_observed_at_epoch_ms)
      SELECT convert_to(id, 'UTF8'), '{}', 'healthy', 100000, 100000, 1 FROM (${ids}) AS ids`, values);
  };
  /** The text of step `n` of 20 elements, as `canonicalOccurrenceText` writes it. */
  const stepText = (id: string, n: string, terminal: string) => `format(
    '{"occurrence":{"processInstanceId":"%s","elementId":"Activity_Check_%s","activation":%s,"role":"element"},"startRevision":%s,"startIndex":0,"sourceType":"userTask","terminal":%s}',
    ${id}, ${n} % 20, ${n} / 20 + 1, ${n}, ${terminal})`;

  test("the steps", { timeout: 420_000 }, async (context) => {
    await resetOperateDatabase(runtime);
    await dropIndexes();
    // Statistics are collected only where this says so.
    await ask(`ALTER TABLE ${steps} SET (autovacuum_enabled = false)`);
    const began = performance.now();
    const endedIds = "SELECT 'Ended-' || n AS id FROM generate_series(1, $1::int) AS n";
    await register(endedIds, [endedInstances], "completed", 0);
    await register("SELECT unnest($1::text[]) AS id", [subjects.map(({ id }) => id)], "running", endedInstances);
    for (let first = 1; first <= endedInstances; first += 500) {
      await ask(`
        INSERT INTO ${steps} (hosting_process_instance_id, start_revision, start_index, occurrence_json)
        SELECT convert_to('Ended-' || i, 'UTF8'), n, 0, ${stepText("'Ended-' || i", "n", `'"completed"'`)}
        FROM generate_series($1::int, $1::int + 499) AS i, generate_series(1, ${String(stepsEach)}) AS n`, [first]);
    }
    for (const { id, stepCount, open } of subjects) {
      const [early, late] = [Math.floor(open / 2), Math.ceil(open / 2)];
      await ask(`
        INSERT INTO ${steps} (hosting_process_instance_id, start_revision, start_index, occurrence_json)
        SELECT convert_to($1::text, 'UTF8'), n, 0, ${stepText("$1::text", "n", `CASE WHEN n <= $3::int OR n > $2::int - $4::int THEN 'null' ELSE '"completed"' END`)}
        FROM generate_series(1, $2::int) AS n`, [id, stepCount, early, late]);
    }
    const [size] = await ask(`SELECT count(*)::text AS rows, pg_table_size('${steps}')::text AS bytes, pg_indexes_size('${steps}')::text AS primary_key FROM ${steps}`);
    told(context, "stored steps", { ...size, loadedMs: rounded(performance.now() - began) });

    const openRows = ({ id }: Subject): PostgresqlQuery => ({
      text: `SELECT start_revision, start_index, occurrence_json FROM ${steps} WHERE hosting_process_instance_id = $1 AND ${isOpen} ORDER BY start_revision, start_index`,
      values: [Buffer.from(id)],
    });
    const measureOpenRows = async (when: string, ofSubjects: readonly Subject[] = subjects) => {
      for (const subject of ofSubjects) {
        await evict();
        const { stepCount, open } = subject;
        const cold = await explained(openRows(subject));
        assert.equal(cold.rows, open);
        told(context, "open rows", { when, stepCount, open, cold, warm: await explained(openRows(subject)) });
      }
    };
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const measureList = async (when: string) => {
      const times: number[] = [];
      for (let turn = 0; turn < 3; turn += 1) {
        const beganList = performance.now();
        await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 100);
        times.push(rounded(performance.now() - beganList));
      }
      told(context, "the list of the steps' family", { when, endedInstances, stepsEach, ms: times });
    };
    const build = async (index: IndexName) => {
      const beganBuild = performance.now();
      await ask(indexes[index]);
      const ms = rounded(performance.now() - beganBuild);
      const [bytes] = await ask(`SELECT pg_relation_size('bpmn_platform.${nameOf(index)}')::text AS bytes`);
      told(context, "index built", { index, ms, ...bytes });
    };
    const drop = async (index: IndexName) => { await ask(`DROP INDEX bpmn_platform.${nameOf(index)}`); };

    /** What a step's writes cost: one stored step ends and another begins, in a transaction of its own, as the recovery writes them. */
    let written = 100_000;
    const writer = subjects.find(({ stepCount, open }) => stepCount === 100_000 && open === 1)!;
    const measureWrites = async (when: string) => {
      const id = Buffer.from(writer.id);
      const text = (n: number, terminal: string) => JSON.stringify({
        occurrence: { processInstanceId: writer.id, elementId: `Activity_Check_${String(n % 20)}`, activation: Math.floor(n / 20) + 1, role: "element" },
        startRevision: n, startIndex: 0, sourceType: "userTask", terminal: terminal === "" ? null : terminal,
      });
      const step = async () => {
        await runtime.transaction(async (session) => {
          const ended = await session.query({
            text: `UPDATE ${steps} SET occurrence_json = $1 WHERE hosting_process_instance_id = $2 AND start_revision = $3 AND start_index = 0 AND occurrence_json = $4`,
            values: [text(written, "completed"), id, written, text(written, "")],
          });
          assert.equal(ended.rowCount, 1);
          written += 1;
          await session.query({
            text: `INSERT INTO ${steps} (hosting_process_instance_id, start_revision, start_index, occurrence_json) VALUES ($1, $2, 0, $3)`, values: [id, written, text(written, "")],
          });
        });
      };
      const walAt = async () => String((await ask("SELECT pg_current_wal_insert_lsn()::text AS lsn"))[0]!.lsn);
      const writtenSince = async (lsn: string) => Number((await ask("SELECT pg_wal_lsn_diff(pg_current_wal_insert_lsn(), $1::pg_lsn)::text AS bytes", [lsn]))[0]!.bytes);
      // The first change of a page after a checkpoint writes the whole page into the log.
      await ask("CHECKPOINT");
      const afterCheckpoint = await walAt();
      for (let turn = 0; turn < 100; turn += 1) await step();
      const firstBytes = await writtenSince(afterCheckpoint) / 100;
      const wal = await walAt();
      const times: number[] = [];
      for (let turn = 0; turn < 1_000; turn += 1) {
        const beganStep = performance.now();
        await step();
        times.push(performance.now() - beganStep);
      }
      const logBytes = await writtenSince(wal) / 1_000;
      times.sort((left, right) => left - right);
      told(context, "one step ends and one begins", { when, medianMs: rounded(times[500]!), slowestTenthMs: rounded(times[900]!), logBytesAfterCheckpoint: firstBytes, logBytes });
    };

    await measureOpenRows("without an index, before statistics");
    await measureList("without an index, before statistics");
    await build("open");
    await measureOpenRows("with the index, before statistics");
    await measureList("with the index, before statistics");
    await drop("open");
    await ask(`ANALYZE ${steps}`);
    for (const table of ["process_instances", "execution_publications", "flow_node_occurrence_publications"]) await ask(`ANALYZE bpmn_platform.operate_${table}`);
    await measureOpenRows("without an index, after statistics");
    await measureList("without an index, after statistics");

    /** Whether the steps that a new input starts were started before, asked for by their keys. */
    const lookUp = ({ id, stepCount }: Subject): PostgresqlQuery => ({
      text: `SELECT 1 FROM ${steps} WHERE hosting_process_instance_id = $1 AND md5(${keyText}) = ANY ($2::text[])`,
      values: [Buffer.from(id), [`${id}/${String(stepCount)}`, "another"]],
    });
    const single = subjects.filter(({ open }) => open === 1);
    for (const subject of single) told(context, "two steps looked up by key", { when: "without an index", stepCount: subject.stepCount, ...await explained(lookUp(subject)) });

    for (const { id, stepCount } of single) {
      const counted: PostgresqlQuery = {
        text: `
          SELECT split_part(split_part(occurrence_json, '"elementId":', 2), ',"activation":', 1) AS element_json,
            count(*) FILTER (WHERE ${isOpen})::text AS open,
            count(*) FILTER (WHERE right(occurrence_json, 23) = '"terminal":"completed"}')::text AS completed,
            count(*) FILTER (WHERE right(occurrence_json, 23) = '"terminal":"cancelled"}')::text AS cancelled
          FROM ${steps}
          WHERE hosting_process_instance_id = $1
            AND starts_with(occurrence_json, $2::text) AND position('"role":"element"}' in occurrence_json) > 0
          GROUP BY element_json`,
        values: [Buffer.from(id), `{"occurrence":{"processInstanceId":${JSON.stringify(id)},"elementId":`],
      };
      const byDatabase = await ask(counted.text, counted.values);
      assert.equal(byDatabase.reduce((sum, row) => sum + Number(row.open) + Number(row.completed) + Number(row.cancelled), 0), stepCount);
      told(context, "counted by the database in one statement", { stepCount, ...await explained(counted) });
      for (const portion of [1_000, 5_000]) {
        const counts = new Map<string, [number, number]>();
        let [last, seen, longestHoldMs] = [0, 0, 0];
        const beganCount = performance.now();
        for (;;) {
          const rows = await ask(`
            SELECT start_revision::text AS last_revision, occurrence_json FROM ${steps}
            WHERE hosting_process_instance_id = $1 AND (start_revision, start_index) > ($2, 0) ORDER BY start_revision, start_index LIMIT $3`, [Buffer.from(id), last, portion]);
          const beganHold = performance.now();
          for (const { occurrence_json: encoded } of rows) {
            const step = JSON.parse(String(encoded)) as { occurrence: { elementId: string }; terminal: string | null };
            assert.ok(JSON.stringify(step) === encoded);
            const count = counts.get(step.occurrence.elementId) ?? [0, 0];
            count[step.terminal === null ? 0 : 1] += 1;
            counts.set(step.occurrence.elementId, count);
          }
          longestHoldMs = Math.max(longestHoldMs, performance.now() - beganHold);
          seen += rows.length;
          if (rows.length < portion) break;
          last = Number(rows.at(-1)!.last_revision);
          await new Promise((resolve) => { setImmediate(resolve); });
        }
        assert.equal(seen, stepCount);
        const ofDatabase = byDatabase.map((row) => [JSON.parse(String(row.element_json)) as string, [Number(row.open), Number(row.completed) + Number(row.cancelled)]] as const);
        assert.deepEqual(new Map([...counts].toSorted()), new Map(ofDatabase.toSorted()), "both count the same of each element");
        told(context, "counted by the Worker in portions", { stepCount, portion, ms: rounded(performance.now() - beganCount), longestHoldMs: rounded(longestHoldMs) });
      }
    }

    await measureWrites("without an index");
    await build("open");
    await measureOpenRows("with the index, after statistics", subjects.filter((subject) => subject !== writer));
    await measureList("with the index, after statistics");
    await measureWrites("open");
    await build("key");
    for (const subject of single) told(context, "two steps looked up by key", { when: "key", stepCount: subject.stepCount, ...await explained(lookUp(subject)) });
    await assert.rejects(runtime.transaction(async (session) => {
      await session.query({
        text: `INSERT INTO ${steps} SELECT hosting_process_instance_id, 900000, 0, replace(occurrence_json, '"startRevision":7,', '"startRevision":900000,') FROM ${steps} WHERE hosting_process_instance_id = $1 AND start_revision = 7`,
        values: [Buffer.from(writer.id)],
      });
    }), (error: Error & { code?: string; constraint?: string }) => error.code === "23505" && error.constraint === nameOf("key"), "a step that began before is refused");
    await measureWrites("open and key");
    await drop("open");
    await measureWrites("key");
    await drop("key");
    await build("keyInOneValue");
    await measureWrites("keyInOneValue");
  });
}

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Actual Rows": number; "Actual Loops": number;
  "Rows Removed by Filter"?: number; "Shared Hit Blocks": number; "Shared Read Blocks": number; Plans?: readonly PlanNode[];
}>;
