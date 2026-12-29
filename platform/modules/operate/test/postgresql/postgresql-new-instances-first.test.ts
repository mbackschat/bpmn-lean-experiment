/** How soon recovery reads an instance for the first time beside the running ones, and what finding it and reading the metrics cost in a large installation. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlOperateRecoveryStepKind,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completedPage, firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const { CommittedExecution, FlowNodeOccurrence, StepStatistics } = OperatePostgresqlRecoveryFamily;

if (baseUrl === undefined) {
  test("the first reading of an instance requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-new-instances-first");
  const { definition } = registration.instance;
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 600_000 });

  before(async () => { await migrateOperateDatabase(baseUrl); });
  beforeEach(async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
  });
  after(async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
    await runtime.close();
  });

  const start = async (processInstanceId: string): Promise<OperateProcessRegistration> => {
    const instance = { processInstanceId, definition };
    const locator = `locator:${processInstanceId}`;
    return { ordinal: await instances.recordConfirmed({ instance, locator }), instance, locator, observation: "active" };
  };
  const startAndRead = async (processInstanceId: string): Promise<OperateProcessRegistration> => {
    const started = await start(processInstanceId);
    await observeExecution(runtime, started, pageOf(firstPage(), processInstanceId));
    await observeOccurrence(runtime, started, pageOf(occurrenceFirstPage(), processInstanceId));
    return started;
  };
  const population = async () => {
    const answer = await reader.read(definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return assert.fail(JSON.stringify(answer));
    return answer.read.value.snapshot;
  };

  test("a new instance is read in the next batch of each family however many run, and without its turn after all of them", async (context) => {
    // A tenth of the default batch and pause beside 100 instances stands for the defaults beside 1,000.
    const [running, batchSize, pollingDelayMs, answerMs] = [100, 10, 25, 5];
    let next = 0;
    await Promise.all(Array.from({ length: 8 }, async () => { for (let index = next++; index < running; index = next++) await startAndRead(`running-${String(index)}`); }));

    /** The most other instances that a family read before each new one, from when it could, and the time until the metrics counted it. */
    const measure = async (name: string, starts: number, withTurn: boolean) => {
      const reads = { [CommittedExecution]: [] as string[], [FlowNodeOccurrence]: [] as string[] };
      /** How many readings the steps' family had made when the execution of an instance was read first. */
      const stepsBefore = new Map<string, number>();
      /** An engine that takes its time and has the fixture's first page of every instance and nothing after it. */
      const engine = <Page extends ReturnType<typeof firstPage> | ReturnType<typeof occurrenceFirstPage>>(read: string[], first: Page) => ({
        observe: async ({ processInstanceId, afterRevision }: Readonly<{ processInstanceId: string; afterRevision: number }>) => {
          await wait(answerMs);
          read.push(processInstanceId);
          if (read === reads[CommittedExecution] && !stepsBefore.has(processInstanceId)) stepsBefore.set(processInstanceId, reads[FlowNodeOccurrence].length);
          const page = pageOf(first, processInstanceId);
          return { kind: "available" as const, page: afterRevision === 0 ? page : { ...page, requestedAfterRevision: afterRevision, pageThroughRevision: afterRevision, batches: [] } };
        },
      });
      const execution = new PostgresqlExecutionRecoveryStep({ runtime, gateway: engine(reads[CommittedExecution], firstPage()) });
      const occurrences = new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime, gateway: engine(reads[FlowNodeOccurrence], occurrenceFirstPage()) });
      const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
      const failures: unknown[] = [];
      let readsPerSecondOfAFamily = 0;
      const stopping = new AbortController();
      const begun = performance.now();
      const loops = ([[CommittedExecution, execution], [FlowNodeOccurrence, occurrences]] as const).map(async ([family, step]) => {
        await new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
          family, workerId: Uint8Array.of(1), batchSize, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, concurrency: 1,
          pollingDelayMs, createLeaseToken: randomUUID, listCandidateKeys: async () => await source.listCandidateKeys(family, 1_000),
          ...(withTurn ? { listNeverRead: async () => await source.listNeverRead(family) } : {}),
          handle: async (lease) => {
            const result = await step.prepare(lease.itemKey);
            if (result.kind !== PostgresqlOperateRecoveryStepKind.Complete) return assert.fail(`recovery ended with ${result.kind}`);
            return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
          },
          reportFailure: (error) => { failures.push(error); },
        }).runUntilAborted(stopping.signal, () => undefined);
      });
      const countedAfterMs: number[] = [];
      const others: number[] = [];
      try {
        // Every running instance has its place in the queue before the first one starts.
        for (const from = performance.now(); reads[CommittedExecution].length < batchSize || reads[FlowNodeOccurrence].length < batchSize;) {
          assert.ok(performance.now() - from < 5_000, "both families read");
          await wait(10);
        }
        for (let index = 0; index < starts; index += 1) {
          const id = `${name}-${String(index)}`;
          const before = reads[CommittedExecution].length;
          const from = performance.now();
          await start(id);
          for (;;) {
            // The metrics are available all the time.
            if ((await population()).population.notYetCounted === 0) break;
            assert.ok(performance.now() - from < 15_000, `${id} is counted`);
            await wait(20);
          }
          countedAfterMs.push(Math.round(performance.now() - from));
          others.push(reads[CommittedExecution].indexOf(id) - before, reads[FlowNodeOccurrence].indexOf(id) - stepsBefore.get(id)!);
        }
        readsPerSecondOfAFamily = Math.round((reads[CommittedExecution].length + reads[FlowNodeOccurrence].length) / 2 / (performance.now() - begun) * 1_000);
      } finally {
        stopping.abort();
        await Promise.all(loops);
      }
      assert.deepEqual(failures, []);
      const most = Math.max(...others);
      context.diagnostic(JSON.stringify({
        evidence: "new-instances-first", withTurn, running, batchSize, pollingDelayMs, engineAnswerMs: answerMs, countedAfterMs, mostReadBefore: most, readsPerSecondOfAFamily,
      }));
      return most;
    };
    // The rest of the batch under way and up to three claims until the next turn, and what is read while the start or the first reading is stored.
    const most = await measure("with", 3, true);
    assert.ok(most <= 2 * batchSize, `${String(most)} others were read before it`);
    const without = await measure("without", 1, false);
    assert.ok(without > running / 2, `${String(without)} others were read before it`);
  });

  test("among 100,000 finished and 1,000 running instances the metrics and the instances never read are found within the time of a statement", async (context) => {
    const finished = await startAndRead("finished");
    await observeExecution(runtime, finished, pageOf(completedPage(), "finished"));
    await observeOccurrence(runtime, finished, pageOf(occurrenceSecondPage(), "finished"));
    await startAndRead("running-1");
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
    await seedInPortions({ first: 3, last: 100_001 }, async (first, last) => await copy("finished", "finished-", first, last));
    await copy("running-1", "running-", 100_002, 101_000);
    await runtime.query({
      text: `
        UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = 101000;
        UPDATE bpmn_platform.operate_step_population_totals SET instances = 100000;
        UPDATE bpmn_platform.operate_step_totals SET completed_count = 100000 WHERE completed_count = 1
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
    const { population: { processInstances }, flowNodes } = await population();
    assert.deepEqual([processInstances, Object.fromEntries(flowNodes.map(({ elementId, completed }) => [elementId, completed]))],
      [101_000, { StartEvent_1: 101_000, Task_1: 100_000 }]);

    let asked: PostgresqlQuery | undefined;
    const source = new PostgresqlOperateRecoveryCandidateSource({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { asked = query; return await runtime.query<Row>(query); },
    } as PostgresqlRuntime);
    const neverRead = async (family: Parameters<typeof source.listNeverRead>[0]) => (await source.listNeverRead(family)).map((key) => new TextDecoder().decode(key));
    assert.deepEqual(await source.listCandidateKeys(StepStatistics, 1_000), []);
    const slowestReadMs = await longest(population);
    const unread = await start("new");
    assert.equal((await reader.read(definition)).kind, "unavailable", "an answer reads 1,000 open instances at most, and this is one more");
    assert.deepEqual([await neverRead(CommittedExecution), await neverRead(FlowNodeOccurrence)], [["new"], []]);
    const times: Record<string, number> = {};
    for (const family of [CommittedExecution, FlowNodeOccurrence] as const) {
      if (family === FlowNodeOccurrence) await observeExecution(runtime, unread, pageOf(firstPage(), "new"));
      assert.deepEqual(await neverRead(family), ["new"]);
      const scans = scansOf((await runtime.query({ text: `EXPLAIN (ANALYZE, FORMAT JSON) ${asked!.text}`, values: asked!.values ?? [] })).rows[0]?.["QUERY PLAN"]);
      context.diagnostic(JSON.stringify({ evidence: "never-read-plan", family, scans }));
      assert.ok(scans.length > 0 && scans.every(({ read }) => read <= 1_001), "no scan grows with the installation");
      times[family] = await longest(async () => await neverRead(family));
    }
    context.diagnostic(JSON.stringify({
      evidence: "step-statistics-reader", finished: 100_000, running: 1_000, slowestReadMs,
      slowestStatisticsCandidatesMs: await longest(async () => await source.listCandidateKeys(StepStatistics, 1_000)), slowestNeverReadMs: times,
    }));
  });
}

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Index Name"?: string; "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number;
  Plans?: readonly PlanNode[];
}>;

/** Each scan of a plan with the rows it read in all its loops. */
function scansOf(explained: unknown): readonly Readonly<{ kind: string; of: string; read: number }>[] {
  const [{ Plan: plan }] = (typeof explained === "string" ? JSON.parse(explained) : explained) as [{ Plan: PlanNode }];
  const walk = (node: PlanNode): ReturnType<typeof scansOf> => [
    ...(node["Relation Name"] === undefined ? [] : [{
      kind: node["Node Type"], of: node["Index Name"] ?? node["Relation Name"],
      read: Math.round((node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0)) * node["Actual Loops"]),
    }]),
    ...(node.Plans ?? []).flatMap(walk),
  ];
  return walk(plan);
}
