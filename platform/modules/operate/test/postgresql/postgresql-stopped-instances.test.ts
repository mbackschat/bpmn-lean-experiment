import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { maximumNamedStoppedInstances } from "@bpmn-lean/platform-contracts";
import type { CurrentCommittedExecution } from "@bpmn-lean/platform-contracts";
import {
  createEmptyExecutionPublicationProjection, ExecutionPublicationProjectionStatus, PostgresqlProcessInstanceRepository, projectionIdentityFromRegistration, readPostgresqlStoppedInstances,
  stoppedInstancesPosition,
} from "@bpmn-lean/platform-operate";
import type { StoppedInstancesPosition, StoppedInstancesReading } from "@bpmn-lean/platform-operate";

import { completedPage, current, firstPage, headOnlyPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const { writeExecutionPublicationHeader } = await import(new URL("../../dist/execution-publication-storage.js", import.meta.url).href) as
  typeof import("../../src/execution-publication-storage.ts");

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

  const noticed = async (id: string, at: number) => {
    await runtime.query({ text: "UPDATE bpmn_platform.operate_execution_publications SET stop_noticed_at_epoch_ms = $2 WHERE process_instance_id = $1", values: [Buffer.from(id), at] });
  };

  test("every stopped instance is counted and named with its reason and the time it was noticed, the last one first", async () => {
    await resetOperateDatabase(runtime);
    assert.deepEqual(await readPostgresqlStoppedInstances(runtime), { count: 0, named: [], nextCursor: null });
    const from = Number(await runtime.databaseClockEpochMs());
    const oldest = await start("began first, stopped last");
    await stop("full", { stopped: "stoppedByEngine", stopReason: "waitingInstancesFull" });
    await stop("without", { stopped: "stoppedByEngine" });
    const done = await start("done");
    await observeExecution(runtime, done, pageOf(completedPage(), "done"));
    await observeOccurrence(runtime, done, pageOf(occurrenceSecondPage(), "done"));
    await start("running");
    await stop("ended\u0000", { stopped: "endedOutsideEngine" });
    await observeExecution(runtime, oldest, pageOf({ ...headOnlyPage(2, false), current: { ...current(2), stopped: "stoppedUnknown" } }, "began first, stopped last"));
    const { named } = await readPostgresqlStoppedInstances(runtime);
    for (const { noticedAt } of named) assert.ok(Date.parse(noticedAt) >= from && Date.parse(noticedAt) <= Number(await runtime.databaseClockEpochMs()), noticedAt);
    for (const [index, id] of ["full", "without", "ended\u0000", "began first, stopped last"].entries()) await noticed(id, 1_000 * (index + 1));
    const later = await readPostgresqlStoppedInstances(runtime);
    assert.deepEqual([later.count, later.nextCursor, later.named.map(({ instance, stopped, stopReason, noticedAt }) => [instance.processInstanceId, stopped, stopReason, Date.parse(noticedAt)])], [4, null, [
      ["began first, stopped last", "stoppedUnknown", null, 4_000], ["ended\u0000", "endedOutsideEngine", null, 3_000],
      ["without", "stoppedByEngine", null, 2_000], ["full", "stoppedByEngine", "waitingInstancesFull", 1_000]]]);
  });

  test("a stopped instance whose record is damaged is told of by itself and hides none of the others", async () => {
    await resetOperateDatabase(runtime);
    for (const id of ["whole", "damaged"]) await stop(id, { stopped: "stoppedByEngine" });
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET public_identity_json = '{}' WHERE process_instance_id = $1", values: [Buffer.from("damaged")] });
    const { count, named, damaged } = await readPostgresqlStoppedInstances(runtime);
    assert.deepEqual([count, named.map(({ instance }) => instance.processInstanceId), damaged?.map(({ processInstanceId }) => processInstanceId)], [2, ["whole"], ["damaged"]]);
  });

  test("each of many stopped instances is named, page by page, and one that is written again keeps its time", async () => {
    await resetOperateDatabase(runtime);
    const ids = Array.from({ length: 2 * maximumNamedStoppedInstances + 1 }, (_, index) => `stopped-${String(index).padStart(3, "0")}`);
    for (const [index, id] of ids.entries()) {
      const instance = { ...registration.instance, processInstanceId: id };
      const ordinal = await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance, locator: registration.locator });
      const image = { ...createEmptyExecutionPublicationProjection(projectionIdentityFromRegistration({ instance })), status: ExecutionPublicationProjectionStatus.EndedOutside };
      await writeExecutionPublicationHeader(runtime, image);
      await noticed(id, Math.floor(index / 3));
      if (index === 0) await writeExecutionPublicationHeader(runtime, image);
      assert.ok(ordinal > 0);
    }
    const named: string[] = [];
    let last = "";
    let after: StoppedInstancesPosition | null = null;
    for (;;) {
      const page: StoppedInstancesReading = await readPostgresqlStoppedInstances(runtime, after);
      assert.equal(page.count, ids.length);
      named.push(...page.named.map(({ instance }) => instance.processInstanceId));
      last = page.named.at(-1)!.noticedAt;
      if (page.nextCursor === null) break;
      after = stoppedInstancesPosition(page.nextCursor);
    }
    assert.deepEqual([named, Date.parse(last)], [[...ids].reverse(), 0]);
    // The mark of an instance ended outside goes with a later reading, and the time with it.
    const instance = { ...registration.instance, processInstanceId: ids[0]! };
    await writeExecutionPublicationHeader(runtime, createEmptyExecutionPublicationProjection(projectionIdentityFromRegistration({ instance })));
    assert.equal((await readPostgresqlStoppedInstances(runtime)).count, ids.length - 1);
  });

  test("a stopped instance whose history was not whole can still be released, and is a stopped one no more", async () => {
    await resetOperateDatabase(runtime);
    await stop("gapped", { stopped: "stoppedByEngine" });
    await runtime.query({ text: "UPDATE bpmn_platform.operate_execution_publications SET status = 'gap'" });
    assert.equal((await readPostgresqlStoppedInstances(runtime)).count, 1);
    await runtime.query({ text: "UPDATE bpmn_platform.operate_execution_publications SET status = 'released', stop_noticed_at_epoch_ms = NULL" });
    assert.deepEqual(await readPostgresqlStoppedInstances(runtime), { count: 0, named: [], nextCursor: null });
  });

  test("the names and the count of the stopped ones come from their own index, whatever the number of the others", async () => {
    const [text, values] = await new Promise<readonly [string, readonly unknown[]]>((resolve, reject) => {
      const session = { query: async (asked: { text: string; values?: readonly unknown[] }) => { resolve([asked.text, asked.values ?? []]); return { rows: [], rowCount: 0 }; } };
      readPostgresqlStoppedInstances(session as never, { noticedAtEpochMs: 9, processInstanceId: "z" }).catch(() => undefined).finally(() => { reject(new Error("nothing was asked")); });
    });
    // Empty tables would be read whole, however large they grow later.
    const plan = await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL enable_seqscan = off" });
      return (await session.query({ text: `EXPLAIN (COSTS OFF) ${text}`, values })).rows.map((row) => String(row["QUERY PLAN"])).join("\n");
    });
    assert.equal(plan.match(/operate_execution_publications_stop_noticed_at_idx/gu)?.length, 2, plan);
    assert.match(plan, /Index Cond: \(ROW\(/u, plan);
    assert.doesNotMatch(plan, /Seq Scan/u, plan);
  });
}
