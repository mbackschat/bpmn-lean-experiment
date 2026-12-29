import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlProcessInstanceRepository, readPostgresqlStoppedInstances } from "@bpmn-lean/platform-operate";
import type { CurrentCommittedExecution } from "@bpmn-lean/platform-contracts";

import { completedPage, current, firstPage, headOnlyPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL stopped instances require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-stopped-instances", 4);
  before(async () => { await migrateOperateDatabase(baseUrl); });
  after(async () => { await runtime.close(); });

  const start = async (id: string) => {
    const instance = { ...registration.instance, processInstanceId: id };
    const ordinal = await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance, locator: registration.locator });
    const exact = { ...registration, instance, ordinal };
    await observeExecution(runtime, exact, pageOf(firstPage(), id));
    await observeOccurrence(runtime, exact, pageOf(occurrenceFirstPage(), id));
    return exact;
  };
  const stop = async (id: string, over: Partial<CurrentCommittedExecution>) => {
    await observeExecution(runtime, await start(id), pageOf({ ...headOnlyPage(2, false), current: { ...current(2), ...over } }, id));
  };

  test("every stopped instance is counted and named with its reason, the one that began last first", async () => {
    await resetOperateDatabase(runtime);
    assert.deepEqual(await readPostgresqlStoppedInstances(runtime), { count: 0, named: [] });
    await stop("full", { stopped: "stoppedByEngine", stopReason: "waitingInstancesFull" });
    await stop("without", { stopped: "stoppedByEngine" });
    const done = await start("done");
    await observeExecution(runtime, done, pageOf(completedPage(), "done"));
    await observeOccurrence(runtime, done, pageOf(occurrenceSecondPage(), "done"));
    await start("running");
    await stop("ended\u0000", { stopped: "endedOutsideEngine" });
    const { count, named } = await readPostgresqlStoppedInstances(runtime);
    assert.deepEqual([count, named.map(({ instance, stopped, stopReason }) => [instance.processInstanceId, stopped, stopReason])],
      [3, [["ended\u0000", "endedOutsideEngine", null], ["without", "stoppedByEngine", null], ["full", "stoppedByEngine", "waitingInstancesFull"]]]);

    await runtime.query({ text: "UPDATE bpmn_platform.operate_step_population_totals SET stopped_by_engine = 70" });
    const more = await readPostgresqlStoppedInstances(runtime);
    assert.deepEqual([more.count, more.named.length], [71, 3], "one that is not found is counted all the same");
  });
}
