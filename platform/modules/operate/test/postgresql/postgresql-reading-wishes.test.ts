/** The way of a wish from the page of an instance to the recovery Workers, over PostgreSQL. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import {
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
  PostgresqlReadingWishes,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";

import { completedPage, firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the wishes for a reading require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-reading-wishes");
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  const failures: unknown[] = [];
  const reportFailure = (error: unknown) => { failures.push(error); };
  before(async () => { await migrateOperateDatabase(baseUrl); });
  beforeEach(async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
    failures.length = 0;
  });
  after(async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "TRUNCATE bpmn_platform.recovery_leases" });
    await runtime.close();
  });

  const start = async (processInstanceId: string): Promise<OperateProcessRegistration> => {
    const instance = { processInstanceId, definition: registration.instance.definition };
    const locator = `locator:${processInstanceId}`;
    return { ordinal: await instances.recordConfirmed({ instance, locator }), instance, locator, observation: "active" };
  };
  const readExecution = async (started: OperateProcessRegistration) => { await observeExecution(runtime, started, pageOf(firstPage(), started.instance.processInstanceId)); };
  const readSteps = async (started: OperateProcessRegistration) => { await observeOccurrence(runtime, started, pageOf(occurrenceFirstPage(), started.instance.processInstanceId)); };
  /** What the engine answers when it is asked again and nothing has happened. */
  const again = <Page extends ReturnType<typeof firstPage> | ReturnType<typeof occurrenceFirstPage>>(page: Page): Page =>
    ({ ...page, requestedAfterRevision: page.headRevision, pageThroughRevision: page.headRevision, batches: [] });
  /** Writes the wishes and waits for it. */
  const wish = async (...asked: readonly (readonly [id: string, atEpochMs: number])[]) => {
    const wishes = new PostgresqlReadingWishes({ runtime, reportFailure });
    // The first keeps the others waiting, which are then written together.
    for (const [id, at] of asked) wishes.ask(id, at);
    for (let turn = 0; turn < 200 && !(await stored(asked.at(-1)![0])); turn += 1) await wait(10);
    await wishes.close();
  };
  // Decoded here, since PostgreSQL's text holds no NUL and an identity may.
  const table = async () => (await runtime.query({
    text: "SELECT process_instance_id AS id, asked_at_epoch_ms::float8 AS at FROM bpmn_platform.operate_reading_wishes ORDER BY id",
  })).rows.map(({ id, at }) => [Buffer.from(id as Uint8Array).toString("utf8"), at] as const);
  const stored = async (id: string) => (await table()).some(([one]) => one === id);

  test("a wish keeps its latest time, and the next write deletes the ones that count no more, also while no Worker runs", async () => {
    const now = await runtime.databaseClockEpochMs();
    await runtime.query({
      text: `INSERT INTO bpmn_platform.operate_reading_wishes SELECT convert_to('passed-' || number, 'UTF8'), $1::bigint - 60000 - number FROM generate_series(1, 900) AS number`,
      values: [now],
    });
    await wish(["é\u0000", now], ["b", now]);
    for (let turn = 0; turn < 200 && (await table()).length > 2; turn += 1) await wait(10);
    await wish(["é\u0000", now - 5], ["b", now + 5], ["c", now]);
    assert.deepEqual([new Map(await table()), failures], [new Map([["b", now + 5], ["c", now], ["é\u0000", now]]), []]);
  });

  test("the Workers find what is wished for and not read since, or whose history was not read to its end, the first wish at the front", async () => {
    const listed = async () => (await new PostgresqlOperateRecoveryCandidateSource(runtime).listWished()).map((key) => Buffer.from(key).toString("utf8"));
    const [early, late, unread, over] = [await start("z-early"), await start("late"), await start("unread"), await start("over")];
    for (const one of [early, late, over]) {
      await readExecution(one);
      await readSteps(one);
    }
    await observeExecution(runtime, over, pageOf(completedPage(), "over"));
    await observeOccurrence(runtime, over, pageOf(occurrenceSecondPage(), "over"));
    assert.deepEqual(await listed(), []);
    await wait(2);
    const now = await runtime.databaseClockEpochMs();
    await wish(["late", now], ["z-early", now - 1], ["unread", now], ["over", now], ["passed", now - 60_001], ["nobody", now]);
    assert.deepEqual(await listed(), ["z-early", "late", "unread"]);
    await observeExecution(runtime, early, again(pageOf(firstPage(), "z-early")));
    await readExecution(unread);
    assert.deepEqual(await listed(), ["late", "unread"], "the steps of the last one are still missing");
    await readSteps(unread);
    assert.deepEqual([await listed(), failures], [["late"], []]);
  });
}
