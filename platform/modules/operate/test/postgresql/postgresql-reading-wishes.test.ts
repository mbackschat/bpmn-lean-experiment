/** The way of a wish from the page of an instance to the recovery Workers, over PostgreSQL. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout as wait } from "node:timers/promises";

import {
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionProjectionReader,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlOperateRecoveryStepKind,
  PostgresqlProcessInstanceRepository,
  PostgresqlReadingWishes,
} from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";
import { PostgresqlRecoveryLeaseStore, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

import { completedPage, firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const { CommittedExecution, FlowNodeOccurrence } = OperatePostgresqlRecoveryFamily;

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
  const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
  const listed = async () => [await source.listWished(CommittedExecution), await source.listWished(FlowNodeOccurrence)]
    .map((keys) => keys.map((key) => Buffer.from(key).toString("utf8")));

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

  test("the Workers find what is wished for and not read since, first the execution and then the steps, the first wish at the front", async () => {
    const [early, late, unread, over] = [await start("z-early"), await start("late"), await start("unread"), await start("over")];
    for (const one of [early, late, over]) {
      await readExecution(one);
      await readSteps(one);
    }
    await observeExecution(runtime, over, pageOf(completedPage(), "over"));
    await observeOccurrence(runtime, over, pageOf(occurrenceSecondPage(), "over"));
    assert.deepEqual(await listed(), [[], []]);
    await wait(2);
    const now = await runtime.databaseClockEpochMs();
    await wish(["late", now], ["z-early", now - 1], ["unread", now], ["over", now], ["passed", now - 60_001], ["nobody", now]);
    assert.deepEqual(await listed(), [["z-early", "late", "unread"], []]);
    await observeExecution(runtime, early, again(pageOf(firstPage(), "z-early")));
    await readExecution(unread);
    assert.deepEqual(await listed(), [["late"], ["z-early", "unread"]]);
    await observeOccurrence(runtime, early, again(pageOf(occurrenceFirstPage(), "z-early")));
    await readSteps(unread);
    assert.deepEqual([await listed(), failures], [[["late"], []], []]);
  });

  test("an open page asks for its instance and gets it after a few others, however many run, and without the asking after the round", async (context) => {
    // A tenth of the default batch beside 100 instances stands for the default beside 1,000, and the age is far below a round.
    const [running, batchSize, answerMs, maxAgeMs] = [100, 10, 5, 300];
    let next = 0;
    await Promise.all(Array.from({ length: 8 }, async () => {
      for (let index = next++; index < running; index = next++) {
        const started = await start(`running-${String(index)}`);
        await readExecution(started);
        await readSteps(started);
      }
    }));
    /** The most other readings of a family between the first page that is not available and the next one that is. */
    const measure = async (withWishes: boolean) => {
      const reads = { [CommittedExecution]: [] as string[], [FlowNodeOccurrence]: [] as string[] };
      const engine = <Page extends ReturnType<typeof firstPage> | ReturnType<typeof occurrenceFirstPage>>(read: string[], first: Page) => ({
        observe: async ({ processInstanceId }: Readonly<{ processInstanceId: string }>) => {
          await wait(answerMs);
          read.push(processInstanceId);
          return { kind: "available" as const, page: again(pageOf(first, processInstanceId)) };
        },
      });
      const steps = [
        [CommittedExecution, new PostgresqlExecutionRecoveryStep({ runtime, gateway: engine(reads[CommittedExecution], firstPage()) })],
        [FlowNodeOccurrence, new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime, gateway: engine(reads[FlowNodeOccurrence], occurrenceFirstPage()) })],
      ] as const;
      const stopping = new AbortController();
      const lookedMs: number[] = [];
      const loops = steps.map(async ([family, step]) => {
        const own = new PostgresqlOperateRecoveryCandidateSource(runtime);
        await new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
          family, workerId: Uint8Array.of(1), batchSize, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, concurrency: 1,
          pollingDelayMs: 25, createLeaseToken: randomUUID, listCandidateKeys: async () => await own.listCandidateKeys(family, 1_000),
          listWished: async () => {
            const from = performance.now();
            try { return await own.listWished(family); } finally { lookedMs.push(performance.now() - from); }
          },
          handle: async (lease) => {
            const result = await step.prepare(lease.itemKey);
            if (result.kind !== PostgresqlOperateRecoveryStepKind.Complete) return assert.fail(`recovery ended with ${result.kind}`);
            return { kind: RecoveryHandlerOutcomeKind.Complete, apply: result.apply, cause: result.cause };
          },
          reportFailure,
        }).runUntilAborted(stopping.signal, () => undefined);
      });
      const wishes = new PostgresqlReadingWishes({ runtime, reportFailure });
      const page = async (reader: PostgresqlExecutionProjectionReader) => (await reader.page("running-50", { afterRevision: 0 })).kind;
      const until = async (kind: string, reader: PostgresqlExecutionProjectionReader) => {
        for (const from = performance.now(); await page(reader) !== kind;) {
          assert.ok(performance.now() - from < 20_000, `the page becomes ${kind}`);
          await wait(10);
        }
      };
      try {
        const looking = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs });
        await until("available", looking);
        await until("unavailable", looking);
        const before = [reads[CommittedExecution].length, reads[FlowNodeOccurrence].length] as const;
        const from = performance.now();
        await until("available", withWishes ? new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs, wishes }) : looking);
        const waitedMs = Math.round(performance.now() - from);
        const others = Math.max(reads[CommittedExecution].length - before[0], reads[FlowNodeOccurrence].length - before[1]);
        context.diagnostic(JSON.stringify({
          evidence: "reading-wishes", withWishes, running, batchSize, engineAnswerMs: answerMs, waitedMs, readBefore: others,
          medianLookMs: Math.round(lookedMs.sort((left, right) => left - right)[Math.floor(lookedMs.length / 2)]! * 100) / 100, looks: lookedMs.length,
        }));
        return others;
      } finally {
        await wishes.close();
        stopping.abort();
        await Promise.all(loops);
      }
    };
    const [withWishes, without] = [await measure(true), await measure(false)];
    assert.deepEqual(failures, []);
    // Up to four claims of each of the two families, one after the other, and what is read while the results are stored.
    assert.ok(withWishes <= 2 * batchSize, `${String(withWishes)} others were read before it`);
    assert.ok(without > running / 3, `${String(without)} others were read before it`);
  });
}
