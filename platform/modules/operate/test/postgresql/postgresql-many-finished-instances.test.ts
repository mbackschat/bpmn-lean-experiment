/** What reading the metrics and finding a history that is not read to its end cost in a large installation. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completedPage, firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const { StepStatistics } = OperatePostgresqlRecoveryFamily;

if (baseUrl === undefined) {
  test("what many finished instances cost requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-many-finished-instances");
  const { definition } = registration.instance;
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 600_000 });

  before(async () => { await migrateOperateDatabase(baseUrl); });
  beforeEach(async () => { await resetOperateDatabase(runtime); });
  after(async () => {
    await resetOperateDatabase(runtime);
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

  test("among 100,000 finished and 1,000 running instances the metrics and a history that is not read to its end are found within the time of a statement", async (context) => {
    const finished = await startAndRead("finished");
    await observeExecution(runtime, finished, pageOf(completedPage(), "finished"));
    await observeOccurrence(runtime, finished, pageOf(occurrenceSecondPage(), "finished"));
    await startAndRead("running-1");
    const tables = ["operate_process_instances", "operate_execution_publications", "operate_flow_node_occurrence_publications", "operate_step_contributions"] as const;
    /** Copies the rows of one instance to `first` … `last`, but not its history, which no counted instance is read by. */
    const copy = async (source: string, prefix: string, first: number, last: number, copied: readonly string[] = tables) => {
      for (const table of copied) {
        const names = String((await runtime.query({
          text: `
            SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns
            WHERE table_schema = 'bpmn_platform' AND table_name = $1 AND is_generated = 'NEVER' AND column_name <> ALL (ARRAY['ordinal', 'population_ordinal', 'process_instance_id', 'public_identity_json'])
          `,
          values: [table],
        })).rows[0]?.names);
        const [own, values] = table === "operate_process_instances"
          ? ["population_ordinal, public_identity_json,", "number, replace(public_identity_json, $1, $2 || number),"] : ["", ""];
        await runtime.query({
          text: `
            INSERT INTO bpmn_platform.${table} (process_instance_id, ${own} ${names})
            SELECT convert_to($2 || number, 'UTF8'), ${values} ${names}
            FROM bpmn_platform.${table} CROSS JOIN generate_series($3::bigint, $4::bigint) AS number
            WHERE process_instance_id = convert_to($1, 'UTF8')
          `,
          values: [source, prefix, first, last],
        });
      }
    };
    await seedInPortions({ first: 3, last: 100_001 }, async (first, last) => await copy("finished", "finished-", first, last));
    // The looks deleted the readings of the finished ones.
    await runtime.query({ text: "DELETE FROM bpmn_platform.instance_readings WHERE process_instance_id = 'finished'" });
    await copy("running-1", "running-", 100_002, 101_000, [...tables, "instance_readings"]);
    await runtime.query({
      text: `
        UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = 101000;
        UPDATE bpmn_platform.operate_step_population_totals SET instances = 100000;
        UPDATE bpmn_platform.operate_step_totals SET completed_count = 100000 WHERE completed_count = 1
      `,
    });
    for (const table of [...tables, "instance_readings"]) await runtime.query({ text: `ANALYZE bpmn_platform.${table}` });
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
    const histories = async () => (await source.listHistories(1_000)).map((key) => new TextDecoder().decode(key));
    assert.deepEqual(await source.listCandidateKeys(StepStatistics, 1_000), []);
    const slowestReadMs = await longest(population);
    await start("new");
    assert.equal((await reader.read(definition)).kind, "unavailable", "an answer reads 1,000 open instances at most, and this is one more");
    assert.deepEqual(await histories(), []);
    await instances.recordObservation("new", "closed");
    assert.deepEqual(await histories(), ["new"]);
    const scans = scansOf((await runtime.query({ text: `EXPLAIN (ANALYZE, FORMAT JSON) ${asked!.text}`, values: asked!.values ?? [] })).rows[0]?.["QUERY PLAN"]);
    context.diagnostic(JSON.stringify({ evidence: "unfinished-histories-plan", scans }));
    assert.ok(scans.length > 0 && scans.every(({ read }) => read <= 1_001), "no scan grows with the installation");
    context.diagnostic(JSON.stringify({
      evidence: "step-statistics-reader", finished: 100_000, running: 1_000, slowestReadMs,
      slowestStatisticsCandidatesMs: await longest(async () => await source.listCandidateKeys(StepStatistics, 1_000)), slowestHistoriesMs: await longest(histories),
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
