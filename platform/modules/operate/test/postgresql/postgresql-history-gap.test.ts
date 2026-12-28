import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import {
  ExecutionPublicationCursorError,
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionProjectionReader,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlOperateRecoveryFenceError,
  PostgresqlProcessInstanceRepository,
  readPostgresqlHistoryLosses,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";

import { completedPage, current, firstPage, headOnlyPage, identity, registration, secondPage } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { candidateKey, observeExecution, observeOccurrence, prepareExecution, readExecution, readOccurrences } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const id = registration.instance.processInstanceId;

/** The step from revision 6 to 7, after the Runs that held 2 to 6 were removed. */
const afterGap: ExecutionPublicationPage = {
  ...identity, requestedAfterRevision: 6, pageThroughRevision: 7, headRevision: 7, current: current(7),
  batches: [{ commandId: "command-timer", fromRevision: 6, throughRevision: 7,
    transitions: [{ revision: 7, role: { kind: "input", input: "timerFire" }, element: "Timer_1", sourceType: "boundaryEvent" }] }],
};
const gap = (retainedAfterRevision: number, early = false) => ({ kind: "gap", retainedAfterRevision, early });
const available = (page: ExecutionPublicationPage) => ({ kind: "available", page });

if (baseUrl === undefined) {
  test("PostgreSQL history gaps require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-history-gap", 6);
  before(async () => { await migrateOperateDatabase(baseUrl); });
  after(async () => { await runtime.close(); });

  const start = async () => {
    await resetOperateDatabase(runtime);
    const ordinal = await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed({ instance: registration.instance, locator: registration.locator });
    return { ...registration, ordinal };
  };
  /** What an execution step prepares from the engine's answers in turn. */
  const prepare = async (...answers: readonly unknown[]) => {
    let asked = 0;
    return await new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async () => answers[asked++] } }).prepare(candidateKey(registration));
  };
  const complete = async (...answers: readonly unknown[]) => {
    const step = await prepare(...answers);
    return step.kind === "complete" ? step.apply : assert.fail(step.kind);
  };
  const metrics = async () => {
    const answer = await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 }).read(registration.instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population: { processInstances, withoutSteps, withGap, notYetCounted }, flowNodes } = answer.read.value.snapshot;
    return [processInstances, withoutSteps, withGap, notYetCounted, flowNodes.length];
  };
  const occurrenceCandidates = async () =>
    await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10);
  const databaseNow = async () => Number((await runtime.query({ text: "SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::text AS now" })).rows[0]!.now);

  test("a gap is stored with the page after it, shown in its place, and leaves the instance out of the statistics to its end", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    await observeOccurrence(runtime, exact, occurrenceFirstPage());
    assert.deepEqual(await metrics(), [1, 0, 0, 0, 2]);
    const began = await databaseNow();
    await runtime.transaction(await complete(gap(6, true), available(afterGap)));
    const stored = await readExecution(runtime, id);
    const [entered] = stored!.gaps;
    assert.deepEqual([stored!.headRevision, stored!.gaps.length, entered?.afterRevision, entered?.throughRevision, entered?.early], [7, 1, 2, 6, true]);
    assert.ok(entered!.noticedAtEpochMs >= began && entered!.noticedAtEpochMs <= await databaseNow());
    const lost = await readOccurrences(runtime, id);
    assert.deepEqual([lost?.status, lost?.headRevision, lost?.occurrences.length], ["lost", 2, 2], "what was read before stays");
    assert.deepEqual(await occurrenceCandidates(), []);
    assert.deepEqual(await metrics(), [1, 0, 1, 0, 0]);

    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 });
    const page = async (afterRevision: number, limit: number) => {
      const answer = await reader.page(id, { afterRevision, limit });
      return answer.kind === "available" ? [answer.read.value.batches.length, answer.read.value.gaps?.length ?? 0, answer.read.value.pageThroughRevision] : answer.kind;
    };
    assert.deepEqual(await page(0, 1), [1, 1, 6]);
    assert.deepEqual(await page(2, 1), [1, 1, 7]);
    assert.deepEqual(await page(6, 1), [1, 0, 7]);
    await assert.rejects(page(4, 1), ExecutionPublicationCursorError);
    const exported = await reader.export(id);
    assert.deepEqual(exported.kind === "available" ? [exported.read.value.gaps, exported.read.value.batches.length] : exported.kind, [[entered], 2]);

    await observeExecution(runtime, exact, { ...afterGap, requestedAfterRevision: 7, pageThroughRevision: 8, headRevision: 8,
      batches: [{ ...afterGap.batches[0]!, commandId: "command-end", fromRevision: 7, throughRevision: 8, transitions: [{ ...afterGap.batches[0]!.transitions[0], revision: 8 }] }],
      current: { ...completedPage().current!, revision: 8 } });
    assert.deepEqual(await metrics(), [1, 0, 1, 0, 0]);
    assert.deepEqual((await runtime.query({ text: "SELECT instances::int, with_gap::int, without_steps::int FROM bpmn_platform.operate_step_population_totals" })).rows,
      [{ instances: 1, with_gap: 1, without_steps: 0 }]);
    assert.deepEqual(await occurrenceCandidates(), []);
  });

  test("of two workers at one gap one enters it, and a page prepared before it is refused and read again", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    const late = await prepareExecution(runtime, exact, { ...afterGap, requestedAfterRevision: 2, pageThroughRevision: 3, headRevision: 3, current: current(3),
      batches: [{ ...afterGap.batches[0]!, fromRevision: 2, throughRevision: 3, transitions: [{ ...afterGap.batches[0]!.transitions[0], revision: 3 }] }] });
    const workers = [await complete(gap(6), available(afterGap)), await complete(gap(6), available(afterGap))];
    const outcomes = await Promise.allSettled(workers.map(async (apply) => { await runtime.transaction(apply); }));
    assert.deepEqual(outcomes.map(({ status }) => status).toSorted(), ["fulfilled", "rejected"]);
    for (const outcome of outcomes) if (outcome.status === "rejected") assert.ok(outcome.reason instanceof PostgresqlOperateRecoveryFenceError);
    await assert.rejects(runtime.transaction(late), PostgresqlOperateRecoveryFenceError);
    const stored = await readExecution(runtime, id);
    assert.deepEqual([stored!.headRevision, stored!.gaps.map(({ afterRevision, throughRevision }) => [afterRevision, throughRevision])], [7, [[2, 6]]]);
  });

  test("a gap before the first page of an instance ends steps that were never read, and one without a page leaves nothing", async () => {
    await start();
    for (const second of [{ kind: "unavailable" }, gap(7), available({ ...headOnlyPage(6, false) })]) {
      const step = await prepare(gap(6), second);
      assert.equal("apply" in step && step.apply !== undefined, false);
    }
    assert.equal(await readExecution(runtime, id), null);
    await runtime.transaction(await complete(gap(6), available(afterGap)));
    assert.equal((await readOccurrences(runtime, id))?.status, "lost");
    assert.equal((await readPostgresqlHistoryLosses(runtime, 3_600_000)).withGap, 1);
    assert.deepEqual(await metrics(), [1, 0, 1, 0, 0]);
  });

  test("the time until which a history is read follows each whole reading, stays while steps are missing, and ends with the instance", async () => {
    const exact = await start();
    const readAt = async () => {
      const { rows: [row] } = await runtime.query({ text: "SELECT history_read_at_epoch_ms::text AS at FROM bpmn_platform.operate_process_instances" });
      return row!.at === null ? null : Number(row!.at);
    };
    const setBack = async () => { await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET history_read_at_epoch_ms = 1" }); };
    assert.ok(await databaseNow() - (await readAt())! < 60_000, "a new instance has nothing to read before its start");
    await setBack();
    await observeExecution(runtime, exact, firstPage(3));
    assert.equal(await readAt(), 1);
    assert.deepEqual(await readPostgresqlHistoryLosses(runtime, 3_600_000), { withGap: 0, atRisk: { instances: 1, oldestReadAtEpochMs: 1 } });
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET history_read_at_epoch_ms = 0" });
    assert.deepEqual(await readPostgresqlHistoryLosses(runtime, 3_600_000), { withGap: 0, atRisk: { instances: 1, oldestReadAtEpochMs: null } }, "a time nobody knows");
    await observeExecution(runtime, exact, secondPage());
    const read = await readAt();
    assert.ok(await databaseNow() - read! < 60_000);
    assert.deepEqual(await readPostgresqlHistoryLosses(runtime, 3_600_000), { withGap: 0, atRisk: { instances: 0, oldestReadAtEpochMs: null } });
    await observeExecution(runtime, exact, headOnlyPage(3, false));
    assert.equal(await readAt(), read, "a time of the last minutes is not written again");
    await observeExecution(runtime, await start(), firstPage());
    await observeExecution(runtime, exact, completedPage());
    assert.equal(await readAt(), null);

    await start();
    const step = await prepare({ kind: "unavailable", stopped: "endedOutsideEngine" });
    if (!("apply" in step) || step.apply === undefined) return assert.fail(step.kind);
    await runtime.transaction(step.apply);
    assert.equal(await readAt(), null, "nobody can read more of it");
  });

  test("steps that lie behind an execution the engine no longer reaches stop there without a gap in it", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    let asked = 0;
    const step = new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime, gateway: { observe: async () => { asked += 1; return gap(2); } } });
    const prepared = await step.prepare(candidateKey(exact));
    if (prepared.kind !== "complete") return assert.fail(prepared.kind);
    assert.deepEqual((await occurrenceCandidates()).length, 1);
    await runtime.transaction(prepared.apply);
    assert.deepEqual([(await readExecution(runtime, id))?.gaps, (await readOccurrences(runtime, id))?.status, await occurrenceCandidates(), await metrics()],
      [[], "lost", [], [1, 0, 1, 0, 0]]);
    assert.equal((await step.prepare(candidateKey(exact))).kind, "complete");
    assert.equal(asked, 1, "nobody asks for them again");
  });
}
