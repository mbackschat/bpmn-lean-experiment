/** What the database does with the steps itself since migration 0046: it finds the open ones, refuses one that is stored twice, and counts them. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, beforeEach, test } from "node:test";

import {
  countStoredSteps,
  OperatePostgresqlRecoveryFamily,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlRecoveryLeaseStore, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { countedExecution, countedOccurrences, countedText } from "../../../../modules/operate/test/counted-steps-fixture.ts";
import { firstPage, registration, secondPage } from "../../../../modules/operate/test/execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage, startEventOccurrence } from "../../../../modules/operate/test/flow-node-occurrence-fixture.ts";
import { candidateKey, observeExecution, observeOccurrence } from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";

const { mapOperateRecoveryStep } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as
  typeof import("../../src/family-loops.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the keys of the stored steps require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "step-keys");
  before(async () => {
    await create();
    await migrate();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_step_population_totals, bpmn_platform.operate_step_totals, bpmn_platform.recovery_leases CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head, next_generation) VALUES (true, 0, 1)
      `,
    });
  });

  const start = async () => {
    const { instance, locator } = registration;
    return { ordinal: await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance, locator }), instance, locator, observation: "active" as const };
  };
  const contribution = async () => (await runtime.query({ text: "SELECT contribution_json FROM bpmn_platform.operate_step_contributions" })).rows[0]?.contribution_json;

  test("the database counts the steps of an instance as recovery's pages do, whatever their ids", async () => {
    const started = await start();
    await observeExecution(runtime, started, countedExecution);
    for (const page of countedOccurrences) await observeOccurrence(runtime, started, page);
    assert.equal(await contribution(), countedText);
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_step_contributions" });
    await runtime.transaction(async (session) => { await countStoredSteps(session, started.instance.processInstanceId); });
    assert.equal(await contribution(), countedText);
  });

  test("a step that starts again under the key of one that ended is refused by the index, and its instance is given up once, with nothing stored", async () => {
    const started = await start();
    await observeExecution(runtime, started, firstPage());
    await observeOccurrence(runtime, started, occurrenceFirstPage());
    await observeExecution(runtime, started, secondPage());
    const page = occurrenceSecondPage();
    const transitions = [{ revision: 3, started: [{ occurrence: startEventOccurrence, parent: null, sourceType: "startEvent" }], ended: [] }];
    const step = new PostgresqlFlowNodeOccurrenceRecoveryStep({
      runtime, gateway: { observe: async () => ({ kind: "available", page: { ...page, batches: [{ ...page.batches[0]!, transitions }] } }) },
    });
    const candidates = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const failures: unknown[] = [];
    const loop = new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family: OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, workerId: Uint8Array.of(1), batchSize: 10, leaseDurationMs: 30_000, itemDeadlineMs: 29_999,
      retryDelayMs: 0, concurrency: 1, pollingDelayMs: 1, createLeaseToken: randomUUID,
      listCandidateKeys: async () => await candidates.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10),
      handle: async ({ itemKey }) => mapOperateRecoveryStep(await step.prepare(itemKey)),
      reportFailure: (error) => { failures.push(error); },
    });
    const stored = async () => (await runtime.query({ text: `
      SELECT head_revision::int AS head, (SELECT count(*)::int FROM bpmn_platform.operate_flow_node_occurrences) AS steps,
        (SELECT count(*)::int FROM bpmn_platform.operate_flow_node_occurrence_batches) AS batches
      FROM bpmn_platform.operate_flow_node_occurrence_publications` })).rows;
    const before = [await stored(), await contribution()];
    assert.deepEqual(await loop.runOnce(), { claimed: 1, completed: 0, retried: 0, permanentlyFailed: 1, leaseLost: 0, errors: 0 });
    assert.deepEqual([await stored(), await contribution()], before);
    assert.deepEqual((await runtime.query({ text: "SELECT state, failure_code FROM bpmn_platform.recovery_leases" })).rows, [{ state: "failed", failure_code: "changedOverlap" }]);
    assert.equal(failures.length, 1);
    assert.equal((await loop.runOnce()).claimed, 0);
  });

  test("a step of recovery finds the open steps by their own index, beside many that ended", async () => {
    const started = await start();
    await observeExecution(runtime, started, firstPage());
    await observeOccurrence(runtime, started, occurrenceFirstPage());
    await seedInPortions({ first: 10, last: 5_000 }, async (first, last) => await runtime.query({
      text: `
        INSERT INTO bpmn_platform.operate_flow_node_occurrences (hosting_process_instance_id, start_revision, start_index, occurrence_json)
        SELECT step.hosting_process_instance_id, number, 0, replace(step.occurrence_json, '"activation":1,', '"activation":' || number || ',')
        FROM bpmn_platform.operate_flow_node_occurrences AS step CROSS JOIN generate_series($1::bigint, $2::bigint) AS number
        WHERE step.start_revision = 1
      `,
      values: [first, last],
    }));
    await runtime.query({ text: "VACUUM (ANALYZE) bpmn_platform.operate_flow_node_occurrences" });
    const asked: PostgresqlQuery[] = [];
    const recorded = { query: async (query: PostgresqlQuery) => { asked.push(query); return await runtime.query(query); } } as unknown as PostgresqlRuntime;
    await new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime: recorded, gateway: { observe: async () => ({ kind: "unavailable" }) } }).prepare(candidateKey(started));
    assert.equal(asked.length, 1, "one statement reads the ends of both histories");
    const { rows: [plan] } = await runtime.query({ ...asked[0]!, text: `EXPLAIN (FORMAT JSON) ${asked[0]!.text}` });
    assert.match(JSON.stringify(plan), /operate_flow_node_occurrences_open_idx/u);
  });

  test("migration 0046 changes nothing where a step is stored twice, and names it", async () => {
    const earlier = migratedDatabase(baseUrl, "step-keys-upgrade");
    try {
      await earlier.create();
      await earlier.migrate(45);
      const row = (startRevision: number) => JSON.stringify({ occurrence: startEventOccurrence, startRevision, startIndex: 0, sourceType: "startEvent", terminal: "completed" });
      await earlier.runtime.transaction(async (session) => {
        await session.query({ text: "SET LOCAL session_replication_role = replica" });
        for (const [instance, revision] of [["one", 1], ["one", 7], ["two", 1]] as const) {
          await session.query({
            text: "INSERT INTO bpmn_platform.operate_flow_node_occurrences VALUES (convert_to($1, 'UTF8'), $2, 0, $3)", values: [instance, revision, row(revision)],
          });
        }
      });
      const state = async () => (await earlier.runtime.query({ text: `
        SELECT epoch::int AS epoch, to_regclass('bpmn_platform.operate_flow_node_occurrences_open_idx') IS NOT NULL AS open,
          to_regclass('bpmn_platform.operate_flow_node_occurrences_key_idx') IS NOT NULL AS key
        FROM bpmn_platform_meta.schema_epoch` })).rows[0];
      await assert.rejects(earlier.migrate(46), /a step is stored twice.*: instance one, revisions 1 and 7$/u);
      assert.deepEqual(await state(), { epoch: 45, open: false, key: false });
      await earlier.runtime.query({ text: "DELETE FROM bpmn_platform.operate_flow_node_occurrences WHERE start_revision = 7" });
      await earlier.migrate(46);
      assert.deepEqual(await state(), { epoch: 46, open: true, key: true });
    } finally {
      await earlier.drop();
    }
  });
}
