/** The stored totals of the step statistics over PostgreSQL: many instances that finish at once, the ones stored before, and how long the first takes. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, afterEach, before, beforeEach, test } from "node:test";

import {
  countStoredSteps,
  OperatePostgresqlRecoveryFamily,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlOperateRecoveryFenceError,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlRecoveryLeaseStore, RecoveryCandidatePager, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { completedPage, firstPage, pageOf, registration } from "../../../../modules/operate/test/execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../../../../modules/operate/test/flow-node-occurrence-fixture.ts";
import {
  assertListsAreWhole,
  noteReading,
  prepareExecution,
  prepareOccurrence,
} from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import type { PreparedApply } from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import { untilOneWaits } from "../../../../foundation/postgresql-runtime/test/support/lock-waits.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";

const { handleStepStatistics } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as
  typeof import("../../src/family-loops.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const { definition } = registration.instance;

if (baseUrl === undefined) {
  test("the stored step statistics require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, createMigrated, drop } = migratedDatabase(baseUrl, "step-statistics");
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 600_000 });
  const candidates = async () => await new PostgresqlOperateRecoveryCandidateSource(runtime)
    .listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 1_000);

  before(async () => {
    await createMigrated();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_incident_snapshot_control,
          bpmn_platform.operate_step_population_totals, bpmn_platform.operate_step_totals, bpmn_platform.recovery_leases CASCADE;
        INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head) VALUES (true, 0)
      `,
    });
  });

  afterEach(async () => {
    await assertListsAreWhole(runtime);
    const { rows } = await runtime.query({ text: `
      SELECT count(*)::int AS wrong FROM bpmn_platform.operate_process_instances
      WHERE counted <> (ended_at_epoch_ms IS NOT NULL) OR ended_at_epoch_ms NOT BETWEEN (extract(epoch FROM clock_timestamp()) - 600) * 1000 AND extract(epoch FROM clock_timestamp()) * 1000
    ` });
    assert.equal(rows[0]?.wrong, 0, "an instance has the time of its end exactly while the totals hold it");
  });

  const start = async (processInstanceId: string, processId: string = definition.processId): Promise<OperateProcessRegistration> => {
    const instance = { processInstanceId, definition: { ...definition, processId } };
    const locator = `locator:${processInstanceId}`;
    return { ordinal: await instances.recordConfirmed({ instance, locator }), instance, locator, observation: "active" };
  };
  /** Brings an instance to where only the last page of its steps is missing, and gives what recovery then writes. */
  const almostFinished = async (processInstanceId: string, processId?: string): Promise<PreparedApply> => {
    const started = await start(processInstanceId, processId);
    const ofProcess = <Page extends object>(page: Page): Page => JSON.parse(JSON.stringify(page)
      .replaceAll('"definitionKey":"Process_1"', `"definitionKey":${JSON.stringify(processId ?? definition.processId)}`)) as Page;
    await runtime.transaction(await prepareExecution(runtime, started, ofProcess(pageOf(firstPage(), processInstanceId))));
    await runtime.transaction(await prepareOccurrence(runtime, started, ofProcess(pageOf(occurrenceFirstPage(), processInstanceId))));
    // The history is whole here, and an instance whose last page does not come counts as it was read now.
    await noteReading(runtime, processInstanceId);
    await runtime.transaction(await prepareExecution(runtime, started, ofProcess(pageOf(completedPage(), processInstanceId))));
    return await prepareOccurrence(runtime, started, ofProcess(pageOf(occurrenceSecondPage(), processInstanceId)));
  };
  /** Does `work` for each number below `count`, eight at a time. */
  const inLanes = async (count: number, work: (index: number) => Promise<void>) => {
    let next = 0;
    await Promise.all(Array.from({ length: 8 }, async () => { for (let index = next++; index < count; index = next++) await work(index); }));
  };
  const finish = async (processInstanceId: string) => { await runtime.transaction(await almostFinished(processInstanceId)); };
  /** The population and the completions of each step, or why there is no answer. */
  const read = async () => {
    const answer = await reader.read(definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population, flowNodes } = answer.read.value.snapshot;
    return [population.processInstances, Object.fromEntries(flowNodes.map(({ elementId, completed }) => [elementId, completed]))];
  };
  /** What the migration leaves of the statistics of instances that were stored before it. */
  const forget = async () => {
    await runtime.query({
      text: `
        TRUNCATE bpmn_platform.operate_step_contributions, bpmn_platform.operate_step_population_totals, bpmn_platform.operate_step_totals;
        UPDATE bpmn_platform.operate_process_instances SET counted = false, ended_at_epoch_ms = NULL
      `,
    });
  };
  /** How many instances the totals of all versions hold. */
  const held = async () => (await runtime.query({
    text: "SELECT sum(instances)::int AS held FROM bpmn_platform.operate_step_population_totals" })).rows[0]?.held;
  const failures: unknown[] = [];
  /** The Worker's own loop over the family. */
  const counter = () => new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
    family: OperatePostgresqlRecoveryFamily.StepStatistics, workerId: Uint8Array.of(1), batchSize: 100, leaseDurationMs: 30_000, itemDeadlineMs: 29_999,
    retryDelayMs: 0, concurrency: 4, pollingDelayMs: 1, createLeaseToken: randomUUID, listCandidateKeys: candidates,
    handle: async (lease, context) => await handleStepStatistics(lease.itemKey, context),
    reportFailure: (error) => { failures.push(error); },
  });

  test("of two instances that finish at once the second waits for the first and both are counted, also where the first is rolled back", async () => {
    for (const [round, outcome] of (["committed", "rolled back"] as const).entries()) {
      const [first, second] = [await almostFinished(`first-${String(round)}`), await almostFinished(`second-${String(round)}`)];
      let secondDone = false;
      let running: Promise<void> | undefined;
      const holding = runtime.transaction(async (session) => {
        await first(session);
        running = runtime.transaction(second).then(() => { secondDone = true; });
        await untilOneWaits(runtime);
        assert.equal(secondDone, false, "the totals of the version are held");
        if (outcome === "rolled back") throw new Error(outcome);
      });
      if (outcome === "committed") await holding;
      else await assert.rejects(holding, /rolled back/u);
      await running;
    }
    assert.equal(await held(), 3);
    assert.deepEqual(await read(), [4, { StartEvent_1: 4, Task_1: 3 }], "the one that was rolled back counts as it was before its last step");
  });

  test("a write that waits too long for the totals is rolled back whole and tried again, and nothing is counted twice", async () => {
    const [first, second] = [await almostFinished("first"), await almostFinished("second")];
    const loop = new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family: "test.finishing", workerId: Uint8Array.of(1), batchSize: 1, leaseDurationMs: 30_000, itemDeadlineMs: 29_999,
      retryDelayMs: 0, concurrency: 1, pollingDelayMs: 1, createLeaseToken: randomUUID, listCandidateKeys: async () => await new RecoveryCandidatePager().singleton(runtime, Uint8Array.of(1), "SELECT 1"),
      handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Complete, apply: async (session) => {
        // What happens at the end of the wait is of interest here and not how long it takes.
        await session.query({ text: "SET LOCAL lock_timeout = '200ms'" });
        await second(session);
      }, cause: null }),
      reportFailure: (error) => { failures.push(error); },
    });
    const none = { claimed: 1, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 };
    await runtime.transaction(async (session) => {
      await first(session);
      const waiting = loop.runOnce();
      let over = false;
      const settled = waiting.then(() => { over = true; }, () => { over = true; });
      // The session that holds the totals stays in use, since the database ends one that idles in a transaction.
      for (let turn = 0; !over && turn < 40; turn += 1) await session.query({ text: "SELECT pg_sleep(0.1)" });
      await settled;
      assert.deepEqual(await waiting, { ...none, retried: 1 });
    });
    assert.deepEqual(failures.splice(0).map((error) => (error as { code?: unknown }).code), ["55P03"]);
    assert.equal(await held(), 1);
    assert.deepEqual(await loop.runOnce(), { ...none, completed: 1 });
    assert.deepEqual([await held(), await read()], [2, [2, { StartEvent_1: 2, Task_1: 2 }]]);
  });

  test("the family and the writer of the last page meet at one instance, which is counted once, and no page is written after a count it did not see", async () => {
    for (const order of ["the page first", "the family first"] as const) {
      await almostFinished(order);
      await runtime.query({ text: "DELETE FROM bpmn_platform.operate_step_contributions WHERE process_instance_id = convert_to($1, 'UTF8')", values: [order] });
      const lastPage = async () => await prepareOccurrence(
        runtime, { ...registration, instance: { ...registration.instance, processInstanceId: order } }, pageOf(occurrenceSecondPage(), order));
      const page = await lastPage();
      const count: PreparedApply = async (session) => { await countStoredSteps(session, order); };
      const [first, second] = order === "the page first" ? [page, count] : [count, page];
      let secondDone = false;
      let running: Promise<void> | undefined;
      await runtime.transaction(async (session) => {
        await first(session);
        running = runtime.transaction(second).finally(() => { secondDone = true; });
        running.catch(() => undefined);
        await untilOneWaits(runtime);
        assert.equal(secondDone, false, order);
      });
      if (order === "the page first") await running;
      else {
        await assert.rejects(running!, PostgresqlOperateRecoveryFenceError);
        await runtime.transaction(await lastPage());
      }
    }
    assert.deepEqual([await held(), await read()], [2, [2, { StartEvent_1: 2, Task_1: 2 }]]);
  });

  test("migration 0032 keeps what is stored, and the family counts it afterwards", async () => {
    await finish("finished\u0000");
    const earlier = migratedDatabase(baseUrl, "step-statistics-upgrade");
    try {
      await earlier.create();
      await earlier.migrate(31);
      await earlier.runtime.query({ text: "UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = 1" });
      for (const table of ["process_instances", "execution_publications", "execution_publication_batches", "execution_publication_records",
        "flow_node_occurrence_publications", "flow_node_occurrence_batches", "flow_node_occurrences"]) {
        const rows = (await runtime.query({ text: `SELECT to_jsonb(stored)::text AS row FROM bpmn_platform.operate_${table} AS stored` })).rows;
        assert.ok(rows.length > 0, table);
        for (const { row } of rows) {
          await earlier.runtime.query({
            text: `INSERT INTO bpmn_platform.operate_${table} OVERRIDING SYSTEM VALUE SELECT * FROM jsonb_populate_record(NULL::bpmn_platform.operate_${table}, $1::jsonb)`,
            values: [row],
          });
        }
      }
      await earlier.migrate();
      assert.deepEqual((await earlier.runtime.query({ text: "SELECT registered_at_epoch_ms FROM bpmn_platform.operate_process_instances" })).rows,
        [{ registered_at_epoch_ms: null }], "nobody knows when it was started");
      const answer = async (over: PostgresqlFlowNodeMetricsReader) => {
        const read = await over.read(definition);
        return read.kind === "available" && read.read.value.kind === "available" ? read.read.value.snapshot : read.kind;
      };
      const upgraded = new PostgresqlFlowNodeMetricsReader({ runtime: earlier.runtime, maxAgeMs: 600_000 });
      assert.equal(await answer(upgraded), "unavailable");
      const stored = async () => (await earlier.runtime.query({ text: `
        SELECT counted, (SELECT count(*)::int FROM bpmn_platform.operate_step_population_totals) AS versions FROM bpmn_platform.operate_process_instances
      ` })).rows;
      assert.deepEqual(await stored(), [{ counted: false, versions: 0 }]);
      const [key, ...others] = await new PostgresqlOperateRecoveryCandidateSource(earlier.runtime)
        .listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 10);
      assert.ok(key !== undefined && others.length === 0);
      await earlier.runtime.transaction(async (session) => { await countStoredSteps(session, new TextDecoder().decode(key)); });
      assert.deepEqual(await stored(), [{ counted: true, versions: 1 }]);
      const counted = await answer(upgraded);
      assert.ok(typeof counted !== "string" && counted.population.processInstances === 1);
      assert.deepEqual(counted, await answer(reader));
    } finally {
      await earlier.drop();
    }
  });

  test("instances stored before the statistics are counted one by one, whatever their ids, and a damaged one fails alone", async () => {
    const ids = ["plain", "\u0000", "\"terminal\":null\u0000", "\u{1F600}"];
    for (const id of ids) await finish(id);
    const expected = [4, { StartEvent_1: 4, Task_1: 4 }];
    assert.deepEqual(await read(), expected);
    await forget();
    assert.equal(await read(), "unavailable", "no reader counts them itself");
    assert.equal((await candidates()).length, 4);
    assert.deepEqual(await counter().runOnce(), { claimed: 4, completed: 4, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
    assert.deepEqual([await candidates(), await read()], [[], expected]);

    await forget();
    await runtime.query({
      text: "UPDATE bpmn_platform.operate_flow_node_occurrences SET occurrence_json = left(occurrence_json, -1) WHERE hosting_process_instance_id = $1",
      values: [Buffer.from("plain")],
    });
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    assert.deepEqual(await counter().runOnce(), { claimed: 4, completed: 3, retried: 0, permanentlyFailed: 1, leaseLost: 0, errors: 0 });
    assert.equal((await counter().runOnce()).claimed, 0);
    assert.equal(failures.splice(0).length, 1);
    assert.equal(await held(), 3);
    assert.deepEqual(await read(), [4, { StartEvent_1: 3, Task_1: 3 }], "the damaged one is left out, and the log names it");
  });

  test("an instance that nobody counted is found in turn among the running ones, also where one look does not see them all", async () => {
    const ids = ["a", "b", "c", "d", "e"];
    for (const id of ids) await almostFinished(id, id < "c" ? "Process_0" : undefined);
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const turn = async () => {
      const looks: string[][] = [];
      for (let look = 0; look < 3; look += 1) looks.push((await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 2)).map((key) => new TextDecoder().decode(key)));
      return looks;
    };
    assert.deepEqual(await turn(), [[], [], []], "a page of an instance brings its count along");
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_step_contributions WHERE process_instance_id IN ('b', 'e')" });
    for (let round = 0; round < 2; round += 1) assert.deepEqual(await turn(), [["b"], [], ["e"]]);
  });

  test("many short instances finish at once, and what they wait for each other stays far below the time a lock may take", async (context) => {
    const counts = { "one version": 120, "a version each": 60 } as const;
    for (const versions of ["one version", "a version each"] as const) {
      const count = counts[versions];
      const applies: PreparedApply[] = [];
      await inLanes(count, async (index) => {
        applies.push(await almostFinished(`${versions}-${String(index)}`, versions === "one version" ? undefined : `Process_of_${String(index)}`));
      });
      const times: number[] = [];
      const startedAt = performance.now();
      await Promise.all(Array.from({ length: 12 }, async () => {
        for (let apply = applies.pop(); apply !== undefined; apply = applies.pop()) {
          const from = performance.now();
          await runtime.transaction(apply);
          times.push(performance.now() - from);
        }
      }));
      const wallTimeMs = performance.now() - startedAt;
      times.sort((left, right) => left - right);
      const at = (share: number) => Math.round(times[Math.ceil(share * times.length) - 1]! * 10) / 10;
      context.diagnostic(JSON.stringify({
        evidence: "step-statistics-writers", versions, instances: count, writers: 12, medianMs: at(0.5), p99Ms: at(0.99), longestMs: at(1),
        instancesPerSecond: Math.round(count / wallTimeMs * 1_000),
      }));
      // About a tenth of a second on GitHub (2026-12-28), and a lock may take two seconds.
      assert.ok(at(1) < 1_000, `the longest write took ${String(at(1))} ms`);
    }
    const count = counts["one version"];
    const all = count + counts["a version each"];
    assert.deepEqual(await read(), [count, { StartEvent_1: count, Task_1: count }]);
    assert.equal(await held(), all);

    // Instances from before the statistics are counted by the family, a hundred with each poll.
    await forget();
    assert.equal(await read(), "unavailable");
    for (let round = 0; round < 2; round += 1) await counter().runOnce();
    assert.deepEqual([await held(), await read()], [all, [count, { StartEvent_1: count, Task_1: count }]]);
  });
}
