/** Measures what one reading of a long history costs on a real database. It belongs to one decision and never to the main branch. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import {
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlProcessInstanceRepository,
  readPostgresqlOccurrenceSnapshot,
  readStoredExecutionPublication,
} from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { registration } from "../execution-publication-fixture.ts";
import { storedPairRow } from "../stored-occurrence-pair-fixture.ts";
import { migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { timerCycles } from "./timer-cycle-history.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const { processInstanceId } = registration.instance;
const key = Buffer.from(processInstanceId);
const rounded = (value: number) => Math.round(value * 10) / 10;

if (baseUrl === undefined) {
  test("the cost of long histories requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createPostgresqlRuntime({
    connectionString: baseUrl, applicationName: "operate-long-histories", maxConnections: 2, connectionTimeoutMs: 5_000, idleTimeoutMs: 5_000,
    queryTimeoutMs: 60_000, statementTimeoutMs: 60_000, lockTimeoutMs: 5_000, idleInTransactionSessionTimeoutMs: 60_000,
  });
  before(async () => { await migrateOperateDatabase(baseUrl); });
  after(async () => { await resetOperateDatabase(runtime); await runtime.close(); });

  const inSlices = async (rows: readonly unknown[], text: string) => {
    for (let index = 0; index < rows.length; index += 1_000) await runtime.query({ text, values: [key, JSON.stringify(rows.slice(index, index + 1_000))] });
  };

  /** Stores the history by its rows, as the steps would have left it. */
  const store = async (inputs: number) => {
    await resetOperateDatabase(runtime);
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance: registration.instance, locator: registration.locator });
    const history = timerCycles(inputs);
    const row = storedPairRow(history.execution, history.occurrences) as Readonly<Record<string, string>>;
    await runtime.query({ text: `
      INSERT INTO bpmn_platform.operate_execution_publications (process_instance_id, identity_json, status, head_revision, producer_head_revision, current_json, last_complete_observed_at_epoch_ms, current_process_status, current_stopped)
      VALUES ($1, $2, 'healthy', $3, $3, $4, 1, 'running', NULL)`, values: [key, row.execution_identity_json, history.execution.headRevision, row.execution_current_json] });
    await runtime.query({ text: `
      INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications (process_instance_id, identity_json, status, head_revision, producer_head_revision, last_complete_observed_at_epoch_ms)
      VALUES ($1, $2, 'healthy', $3, $3, 1)`, values: [key, row.occurrence_identity_json, history.occurrences.headRevision] });
    const batches = (table: string) => `
      INSERT INTO bpmn_platform.${table} (process_instance_id, from_revision, through_revision, command_id, batch_json)
      SELECT $1, b.from_revision::bigint, b.through_revision::bigint, decode(b.command_id_hex, 'hex'), b.batch_json
      FROM jsonb_to_recordset($2::jsonb) AS b(from_revision text, through_revision text, command_id_hex text, batch_json text)`;
    await inSlices(row.execution_batches as never, batches("operate_execution_publication_batches"));
    await inSlices(row.execution_records as never, `
      INSERT INTO bpmn_platform.operate_execution_publication_records (process_instance_id, revision, batch_from_revision, record_json)
      SELECT $1, r.revision::bigint, r.batch_from_revision::bigint, r.record_json FROM jsonb_to_recordset($2::jsonb) AS r(revision text, batch_from_revision text, record_json text)`);
    await inSlices(row.occurrence_batches as never, batches("operate_flow_node_occurrence_batches"));
    await inSlices(row.occurrence_rows as never, `
      INSERT INTO bpmn_platform.operate_flow_node_occurrences (hosting_process_instance_id, start_revision, start_index, occurrence_json)
      SELECT $1, o.start_revision::bigint, o.start_index::int, o.occurrence_json FROM jsonb_to_recordset($2::jsonb) AS o(start_revision text, start_index text, occurrence_json text)`);
    for (const table of ["operate_execution_publication_batches", "operate_execution_publication_records", "operate_flow_node_occurrence_batches", "operate_flow_node_occurrences"]) {
      await runtime.query({ text: `ANALYZE bpmn_platform.${table}` });
    }
    return history;
  };

  /** Runs `work` over sessions that tell how long the statements took, what they answered, and how long a transaction stood idle at most. */
  const measured = async (work: (runtime: PostgresqlRuntime) => Promise<unknown>) => {
    let [statementsMs, statements, slowestMs, rows, bytes, longestPauseMs, counting] = [0, 0, 0, 0, 0, 0, 0];
    const through = (session: PostgresqlSession, answered: () => void = () => undefined): PostgresqlSession => ({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const began = performance.now();
        const result = await session.query<Row>(query);
        const ms = performance.now() - began;
        statementsMs += ms;
        statements += 1;
        slowestMs = Math.max(slowestMs, ms);
        const beganCounting = performance.now();
        rows += result.rows.length;
        for (const row of result.rows) for (const value of Object.values(row)) bytes += Buffer.isBuffer(value) ? value.length : value === null ? 0 : JSON.stringify(value).length;
        counting += performance.now() - beganCounting;
        answered();
        return result;
      },
    });
    const watched = {
      ...through(runtime),
      transaction: async (run: (session: PostgresqlSession) => Promise<unknown>) => await runtime.transaction(async (session) => {
        let lastAnswer = performance.now();
        const watchedSession = through(session, () => { lastAnswer = performance.now(); });
        return await run({ query: async (query) => {
          longestPauseMs = Math.max(longestPauseMs, performance.now() - lastAnswer);
          return await watchedSession.query(query);
        } });
      }),
    } as unknown as PostgresqlRuntime;
    const began = performance.now();
    await work(watched);
    const allMs = performance.now() - began - counting;
    return { allMs: rounded(allMs), statementsMs: rounded(statementsMs), slowestMs: rounded(slowestMs), statements, rows, megabytes: rounded(bytes / 1e6), longestPauseMs: rounded(longestPauseMs) };
  };

  for (const inputs of [500, 2_000, 10_000]) {
    test(`one reading of a history of ${String(inputs)} inputs`, { timeout: 120_000 }, async (context) => {
      const { execution, nextExecution, nextOccurrences } = await store(inputs);
      const { rows: [size] } = await runtime.query({ text: `
        SELECT (SELECT sum(octet_length(batch_json)) FROM bpmn_platform.operate_execution_publication_batches)::text AS execution_batches,
          (SELECT sum(octet_length(record_json)) FROM bpmn_platform.operate_execution_publication_records)::text AS execution_records,
          (SELECT sum(octet_length(batch_json)) FROM bpmn_platform.operate_flow_node_occurrence_batches)::text AS occurrence_batches,
          (SELECT sum(octet_length(occurrence_json)) FROM bpmn_platform.operate_flow_node_occurrences)::text AS occurrences` });
      const told = (what: string, value: unknown) => { context.diagnostic(`LONG-HISTORY ${JSON.stringify({ inputs, what, ...value as object })}`); };
      told("stored bytes", size);
      const step = (kind: "execution" | "steps", page: unknown) => async (watched: PostgresqlRuntime) => {
        const options = { runtime: watched, gateway: { observe: async () => ({ kind: "available", page }) } } as never;
        const result = await (kind === "execution" ? new PostgresqlExecutionRecoveryStep(options) : new PostgresqlFlowNodeOccurrenceRecoveryStep(options)).prepare(key);
        if (result.kind !== "complete") return assert.fail(JSON.stringify(result));
        await watched.transaction(result.apply);
      };
      for (const turn of [1, 2, 3]) {
        told(`execution read, turn ${String(turn)}`, await measured(async (watched) => { assert.equal((await readStoredExecutionPublication(watched, processInstanceId))?.image?.headRevision, execution.headRevision); }));
        told(`steps read, turn ${String(turn)}`, await measured(async (watched) => { assert.equal((await readPostgresqlOccurrenceSnapshot(watched, processInstanceId))?.occurrence?.headRevision, execution.headRevision); }));
      }
      told("execution step with one new input", await measured(step("execution", nextExecution)));
      told("occurrence step with one new input", await measured(step("steps", nextOccurrences)));
      told("process memory", { heapMegabytes: rounded(process.memoryUsage().heapUsed / 1e6), residentMegabytes: rounded(process.memoryUsage().rss / 1e6) });
    });
  }
}
