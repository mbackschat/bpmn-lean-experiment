/** The stored totals of the step statistics over PostgreSQL: many instances that finish at once, the ones stored before, and how long both take. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import {
  countStoredInstance,
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlRecoveryLeaseStore, RecoveryCandidatePager, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { completedPage, firstPage, pageOf, registration } from "../../../../modules/operate/test/execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../../../../modules/operate/test/flow-node-occurrence-fixture.ts";
import {
  observeExecution,
  observeOccurrence,
  prepareOccurrence,
} from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import type { PreparedApply } from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import { snapshotDatabase } from "./support/snapshot-lists.ts";

const { handleStepStatistics, mapOperateRecoveryStep } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as
  typeof import("../../src/family-loops.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const { definition } = registration.instance;

if (baseUrl === undefined) {
  test("the stored step statistics require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = snapshotDatabase(baseUrl, "step-statistics");
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 600_000 });
  const candidates = async () => await new PostgresqlOperateRecoveryCandidateSource(runtime)
    .listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 1_000);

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
    await observeExecution(runtime, started, ofProcess(pageOf(firstPage(), processInstanceId)));
    await observeOccurrence(runtime, started, ofProcess(pageOf(occurrenceFirstPage(), processInstanceId)));
    await observeExecution(runtime, started, ofProcess(pageOf(completedPage(), processInstanceId)));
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
        UPDATE bpmn_platform.operate_process_instances SET counted = false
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
        await session.query({ text: "SELECT pg_sleep(0.3)" });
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
      handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Complete, apply: second, cause: null }),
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

  test("the family and the writer of the last page meet at one instance, and whichever comes second finds it counted", async () => {
    for (const order of ["the page first", "the family first"] as const) {
      const page = await almostFinished(order);
      const count = async (session: PostgresqlSession) => { await countStoredInstance(session, order); };
      await runtime.query({ text: "DELETE FROM bpmn_platform.operate_step_contributions WHERE process_instance_id = convert_to($1, 'UTF8')", values: [order] });
      const [first, second] = order === "the page first" ? [page, count] : [count, page];
      let secondDone = false;
      let running: Promise<void> | undefined;
      await runtime.transaction(async (session) => {
        await first(session);
        running = runtime.transaction(second).then(() => { secondDone = true; });
        await session.query({ text: "SELECT pg_sleep(0.3)" });
        assert.equal(secondDone, false, order);
      });
      await running;
    }
    assert.deepEqual([await held(), await read()], [2, [2, { StartEvent_1: 2, Task_1: 2 }]]);
  });

  test("migration 0032 keeps what is stored, and the family counts it afterwards", async () => {
    await finish("finished\u0000");
    const earlier = snapshotDatabase(baseUrl, "step-statistics-upgrade");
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
      const answer = async () => {
        const read = await new PostgresqlFlowNodeMetricsReader({ runtime: earlier.runtime, maxAgeMs: 600_000 }).read(definition);
        return read.kind === "available" && read.read.value.kind === "available" ? read.read.value.snapshot : read.kind;
      };
      const before = await answer();
      assert.ok(typeof before !== "string" && before.population.processInstances === 1);
      const stored = async () => (await earlier.runtime.query({ text: `
        SELECT counted, (SELECT count(*)::int FROM bpmn_platform.operate_step_population_totals) AS versions FROM bpmn_platform.operate_process_instances
      ` })).rows;
      assert.deepEqual(await stored(), [{ counted: false, versions: 0 }]);
      const [key, ...others] = await new PostgresqlOperateRecoveryCandidateSource(earlier.runtime)
        .listCandidateKeys(OperatePostgresqlRecoveryFamily.StepStatistics, 10);
      assert.ok(key !== undefined && others.length === 0);
      await earlier.runtime.transaction(async (session) => { await countStoredInstance(session, new TextDecoder().decode(key)); });
      assert.deepEqual(await stored(), [{ counted: true, versions: 1 }]);
      assert.deepEqual(await answer(), before);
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
    assert.deepEqual(await read(), expected, "a reader counts them from their histories meanwhile");
    assert.equal((await candidates()).length, 4);
    assert.deepEqual(await counter().runOnce(), { claimed: 4, completed: 4, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 });
    assert.deepEqual([await candidates(), await read()], [[], expected]);

    await forget();
    await runtime.query({
      text: "UPDATE bpmn_platform.operate_flow_node_occurrences SET occurrence_json = '{}' WHERE hosting_process_instance_id = $1",
      values: [Buffer.from("plain")],
    });
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    assert.deepEqual(await counter().runOnce(), { claimed: 4, completed: 3, retried: 0, permanentlyFailed: 1, leaseLost: 0, errors: 0 });
    assert.equal((await counter().runOnce()).claimed, 0);
    assert.equal(failures.splice(0).length, 1);
    assert.equal(await held(), 3);
    assert.equal(await read(), "unavailable");
  });

  test("many short instances finish at once, and what they wait for each other stays far below the time a lock may take", async (context) => {
    // More than the 100 uncounted ones that an answer reads.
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

    // Of instances from before the statistics an answer reads the histories of 100, and the family counts the rest.
    await forget();
    assert.equal(await read(), "unavailable");
    for (let round = 0; round < 2; round += 1) await counter().runOnce();
    assert.deepEqual([await held(), await read()], [all, [count, { StartEvent_1: count, Task_1: count }]]);
  });

  test("a version stays available while new instances start beside the running ones, and each is counted after a while", async (context) => {
    const running = 40;
    await inLanes(running, async (index) => {
      const id = `running-${String(index)}`;
      const started = await start(id);
      await observeExecution(runtime, started, pageOf(firstPage(), id));
      await observeOccurrence(runtime, started, pageOf(occurrenceFirstPage(), id));
    });
    const answerMs = 10;
    let answers = 0;
    /** An engine that takes its time and has the fixture's first page of every instance and nothing after it. */
    const engine = <Page extends ReturnType<typeof firstPage> | ReturnType<typeof occurrenceFirstPage>>(first: Page) => ({
      observe: async ({ processInstanceId, afterRevision }: Readonly<{ processInstanceId: string; afterRevision: number }>) => {
        await wait(answerMs);
        answers += 1;
        const page = pageOf(first, processInstanceId);
        return { kind: "available" as const, page: afterRevision === 0 ? page : { ...page, requestedAfterRevision: afterRevision, pageThroughRevision: afterRevision, batches: [] } };
      },
    });
    const execution = new PostgresqlExecutionRecoveryStep({ runtime, gateway: engine(firstPage()) });
    const occurrences = new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime, gateway: engine(occurrenceFirstPage()) });
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const stopping = new AbortController();
    // The two families that read an instance, as one Worker runs them without any setting of its own.
    const loops = ([[OperatePostgresqlRecoveryFamily.CommittedExecution, execution], [OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, occurrences]] as const)
      .map(async ([family, step]) => {
        await new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
          family, workerId: Uint8Array.of(1), batchSize: 100, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, concurrency: 1,
          pollingDelayMs: 250, createLeaseToken: randomUUID, listCandidateKeys: async () => await source.listCandidateKeys(family, 1_000),
          handle: async (lease) => mapOperateRecoveryStep(await step.prepare(lease.itemKey)),
          reportFailure: (error) => { failures.push(error); },
        }).runUntilAborted(stopping.signal, () => undefined);
      });
    const startedAt = new Map<string, number>();
    const countedAfterMs: number[] = [];
    let mostNotYetCounted = 0;
    let readsPerSecond = 0;
    try {
      const count = 3;
      const from = performance.now();
      while (countedAfterMs.length < count && performance.now() - from < 20_000) {
        if (startedAt.size + countedAfterMs.length < count && performance.now() - from >= (startedAt.size + countedAfterMs.length) * 500) {
          const id = `started-${String(startedAt.size + countedAfterMs.length)}`;
          await start(id);
          startedAt.set(id, performance.now());
        }
        const answer = await reader.read(definition);
        if (answer.kind !== "available" || answer.read.value.kind !== "available") return assert.fail(JSON.stringify(answer));
        mostNotYetCounted = Math.max(mostNotYetCounted, answer.read.value.snapshot.population.notYetCounted);
        const { rows } = await runtime.query({
          text: "SELECT convert_from(process_instance_id, 'UTF8') AS id FROM bpmn_platform.operate_step_contributions WHERE process_instance_id = ANY ($1::bytea[])",
          values: [[...startedAt.keys()].map((id) => Buffer.from(id))],
        });
        for (const { id } of rows) {
          countedAfterMs.push(Math.round(performance.now() - startedAt.get(String(id))!));
          startedAt.delete(String(id));
        }
        await wait(50);
      }
      readsPerSecond = Math.round(answers / loops.length / (performance.now() - from) * 1_000);
      assert.equal(countedAfterMs.length, count, "every started instance is counted in the end");
    } finally {
      stopping.abort();
      await Promise.all(loops);
    }
    assert.ok(mostNotYetCounted > 0);
    assert.deepEqual(failures.splice(0), []);
    countedAfterMs.sort((left, right) => left - right);
    // A new instance waits for the round that each family is in, so its time grows with the running ones; the reads tell by how much.
    context.diagnostic(JSON.stringify({
      evidence: "step-statistics-first-count", running, engineAnswerMs: answerMs, readsPerSecondOfAFamily: readsPerSecond, starts: countedAfterMs.length, mostNotYetCounted,
      medianMs: countedAfterMs[Math.ceil(countedAfterMs.length / 2) - 1], longestMs: countedAfterMs.at(-1),
    }));
  });

  test("30,000 finished and 1,000 running instances of one version are read and searched within the time of a statement", async (context) => {
    await finish("finished");
    const running = await start("running-1");
    await observeExecution(runtime, running, pageOf(firstPage(), "running-1"));
    await observeOccurrence(runtime, running, pageOf(occurrenceFirstPage(), "running-1"));
    const tables = ["process_instances", "execution_publications", "flow_node_occurrence_publications", "step_contributions"] as const;
    /** Copies the rows of one instance to `first` … `last`, but not its history, which no counted instance is read by. */
    const copy = async (source: string, prefix: string, first: number, last: number) => {
      for (const table of tables) {
        const names = String((await runtime.query({
          text: `
            SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns
            WHERE table_schema = 'bpmn_platform' AND table_name = $1 AND column_name <> ALL (ARRAY['ordinal', 'population_ordinal', 'process_instance_id', 'public_identity_json'])
          `,
          values: [`operate_${table}`],
        })).rows[0]?.names);
        const [own, values] = table === "process_instances"
          ? ["population_ordinal, public_identity_json,", "number, replace(public_identity_json, $1, $2 || number),"] : ["", ""];
        await runtime.query({
          text: `
            INSERT INTO bpmn_platform.operate_${table} (process_instance_id, ${own} ${names})
            SELECT convert_to($2 || number, 'UTF8'), ${values} ${names}
            FROM bpmn_platform.operate_${table} CROSS JOIN generate_series($3::bigint, $4::bigint) AS number
            WHERE process_instance_id = convert_to($1, 'UTF8')
          `,
          values: [source, prefix, first, last],
        });
      }
    };
    for (let first = 3; first <= 30_001; first += 10_000) await copy("finished", "finished-", first, Math.min(first + 9_999, 30_001));
    await copy("running-1", "running-", 30_002, 31_000);
    await runtime.query({
      text: `
        UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = 31000;
        UPDATE bpmn_platform.operate_step_population_totals SET instances = 30000;
        UPDATE bpmn_platform.operate_step_totals SET completed_count = 30000 WHERE completed_count = 1
      `,
    });
    for (const table of tables) await runtime.query({ text: `ANALYZE bpmn_platform.operate_${table}` });
    const longest = async (run: () => Promise<unknown>) => {
      let slowest = 0;
      for (let turn = 0; turn < 5; turn += 1) {
        const from = performance.now();
        await run();
        slowest = Math.max(slowest, performance.now() - from);
      }
      return Math.ceil(slowest);
    };
    assert.deepEqual(await read(), [31_000, { StartEvent_1: 31_000, Task_1: 30_000 }]);
    assert.deepEqual(await candidates(), []);
    context.diagnostic(JSON.stringify({
      evidence: "step-statistics-reader", finished: 30_000, running: 1_000, slowestReadMs: await longest(read), slowestCandidatesMs: await longest(candidates),
    }));
  });
}
