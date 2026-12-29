import assert from "node:assert/strict";
import { after, afterEach, before, test } from "node:test";

import {
  ExecutionPublicationCursorError,
  OperatePostgresqlRecoveryFamily,
  PostgresqlExecutionProjectionReader,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeMetricsReader,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  PostgresqlInstanceReleaseRepository,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlOperateRecoveryFenceError,
  PostgresqlProcessInstanceRepository,
  readPostgresqlHistoryLosses,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completedPage, current, firstPage, headOnlyPage, identity, registration, secondPage } from "../execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { assertListsAreWhole, candidateKey, observeExecution, observeOccurrence, prepareExecution, readExecution, readOccurrences } from "./postgresql-projection-fixture.ts";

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
  afterEach(async () => { await assertListsAreWhole(runtime); });
  after(async () => { await runtime.close(); });

  const start = async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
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
  const nobody = { count: 0, first: [] };
  const listed = { count: 1, first: [registration.instance] };
  /** The losses, with every history at risk that was last read whole more than an hour ago. */
  const losses = async () => await readPostgresqlHistoryLosses(runtime, 3_600_000);
  const lossesWith = (over: object, withGap: object = nobody) =>
    ({ withGap, recovery: { atRisk: { instances: 0, oldestReadAtEpochMs: null }, givenUp: nobody, ...over } });
  const giveUp = async (family = OperatePostgresqlRecoveryFamily.CommittedExecution) => {
    await runtime.query({
      text: "INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, failure_code, failure_evidence) VALUES ($1, $2, 'failed', 'changedOverlap', '{}'::bytea)",
      values: [family, Buffer.from(id)],
    });
  };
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
      return answer.kind === "available" ? [answer.read.value.batches.length, answer.read.value.gaps.length, answer.read.value.pageThroughRevision] : answer.kind;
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
    assert.deepEqual(await losses(), lossesWith({}, listed));
    await runtime.query({ text: "INSERT INTO bpmn_platform.operate_execution_history_gaps VALUES ($1, 8, 9, 1, false)", values: [Buffer.from(id)] });
    assert.deepEqual(await losses(), lossesWith({}, listed), "an instance with two gaps counts once");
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
    assert.deepEqual(await losses(), lossesWith({ atRisk: { instances: 1, oldestReadAtEpochMs: 1 } }));
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET history_read_at_epoch_ms = 0" });
    assert.deepEqual(await losses(), lossesWith({ atRisk: { instances: 1, oldestReadAtEpochMs: null } }), "a time nobody knows");
    await observeExecution(runtime, exact, secondPage());
    const read = await readAt();
    assert.ok(await databaseNow() - read! < 60_000);
    assert.deepEqual(await losses(), lossesWith({}));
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

  test("an instance the engine does not know is noted, asked for by one family alone, and read on once the engine knows it again", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    const candidates = async () => (await new PostgresqlOperateRecoveryCandidateSource(runtime)
      .listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 10)).length;
    const unknownSince = async () => {
      const { rows: [row] } = await runtime.query({ text: "SELECT unknown_to_engine_since_epoch_ms::text AS at FROM bpmn_platform.operate_process_instances" });
      return row!.at === null ? null : Number(row!.at);
    };
    assert.deepEqual([await candidates(), (await occurrenceCandidates()).length, await unknownSince()], [1, 1, null]);
    const step = await prepare({ kind: "notFound" });
    if (step.kind !== "undecided" || step.apply === undefined) return assert.fail(step.kind);
    await runtime.transaction(step.apply);
    const since = await unknownSince();
    assert.ok(since !== null && await databaseNow() - since < 60_000);
    assert.deepEqual([await candidates(), (await occurrenceCandidates()).length], [1, 0]);
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET history_read_at_epoch_ms = 1" });
    assert.deepEqual(await losses(), lossesWith({}), "a warning about lost steps that nobody can read any more would never go out");
    const again = await prepare({ kind: "notFound" });
    assert.deepEqual([again.kind, "apply" in again, "cause" in again ? again.cause : undefined], ["undecided", false, null]);
    await runtime.transaction(await complete(available({ ...headOnlyPage(2, true) })));
    assert.deepEqual([await unknownSince(), await candidates(), (await occurrenceCandidates()).length], [null, 1, 1]);
  });

  test("a history given up is no longer at risk but told by itself, also where the engine did not know its instance before", async () => {
    await start();
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET history_read_at_epoch_ms = 1" });
    assert.deepEqual(await losses(), lossesWith({ atRisk: { instances: 1, oldestReadAtEpochMs: 1 } }));
    await giveUp();
    assert.deepEqual(await losses(), lossesWith({ givenUp: listed }));
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET unknown_to_engine_since_epoch_ms = 1" });
    assert.deepEqual(await losses(), lossesWith({ givenUp: listed }));
  });

  test("damage in an old part leaves both histories to go on and is told by whoever reads that part", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    await observeOccurrence(runtime, exact, occurrenceFirstPage());
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_execution_publication_records WHERE revision = 1" });
    await observeExecution(runtime, exact, secondPage());
    await observeOccurrence(runtime, exact, occurrenceSecondPage());
    await assert.rejects(readOccurrences(runtime, id), { name: "FlowNodeOccurrenceStoredValueError" });
    const { rows } = await runtime.query({ text: "SELECT head_revision::int AS head, status FROM bpmn_platform.operate_flow_node_occurrence_publications" });
    assert.deepEqual([rows, await metrics(), await losses()], [[{ head: 3, status: "healthy" }], [1, 0, 0, 0, 2], lossesWith({})]);
  });

  test("damage where the steps go on leaves the execution to go on and gives the steps up, and the instance is told as given up, once, also after a gap", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    await observeOccurrence(runtime, exact, occurrenceFirstPage());
    await observeExecution(runtime, exact, secondPage());
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_flow_node_occurrence_batches" });
    await runtime.transaction(await complete(available(headOnlyPage(3, true))));
    const steps = await new PostgresqlFlowNodeOccurrenceRecoveryStep({ runtime, gateway: { observe: async () => assert.fail("the engine was asked") } }).prepare(candidateKey(exact));
    assert.deepEqual([steps.kind, "code" in steps && steps.code], ["fail", "storedCorruption"]);
    assert.deepEqual(await losses(), lossesWith({}));
    await giveUp(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence);
    assert.deepEqual(await losses(), lossesWith({ givenUp: listed }));
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET history_read_at_epoch_ms = 1" });
    assert.deepEqual(await losses(), lossesWith({ givenUp: listed, atRisk: { instances: 1, oldestReadAtEpochMs: 1 } }), "its execution is still read, and can still lose steps");
    await giveUp();
    assert.deepEqual(await losses(), lossesWith({ givenUp: listed }), "both families gave it up");
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE family = $1", values: [OperatePostgresqlRecoveryFamily.CommittedExecution] });
    await runtime.transaction(await complete(gap(6), available(afterGap)));
    assert.equal((await runtime.query({ text: "SELECT status FROM bpmn_platform.operate_flow_node_occurrence_publications" })).rows[0]?.status, "lost");
    assert.deepEqual(await losses(), lossesWith({ givenUp: listed }, listed), "the gap leaves the damage where it is");
  });

  test("the losses count no further than ten thousand and name the fifty latest", async () => {
    const exact = await start();
    await observeExecution(runtime, exact, firstPage());
    // Copies of one row under other names, since only the counting is asked here.
    const columnsOf = async (table: string) => (await runtime.query({
      text: "SELECT column_name FROM information_schema.columns WHERE table_schema = 'bpmn_platform' AND table_name = $1 ORDER BY ordinal_position", values: [table],
    })).rows.map((row) => String(row.column_name));
    const copy = async (table: string, over: Readonly<Record<string, string>>) => {
      const columns = await columnsOf(table);
      await seedInPortions({ first: 1, last: 10_001 }, async (first, last) => await runtime.query({
        text: `INSERT INTO bpmn_platform.${table} (${columns.join(", ")}) OVERRIDING SYSTEM VALUE
          SELECT ${columns.map((column) => over[column] ?? `one.${column}`).join(", ")}
          FROM bpmn_platform.${table} AS one, generate_series($1::bigint, $2::bigint) AS copy WHERE one.process_instance_id = convert_to($3, 'UTF8')`,
        values: [first, last, exact.instance.processInstanceId],
      }));
    };
    const name = "convert_to('copy-' || copy, 'UTF8')";
    await copy("operate_process_instances", {
      process_instance_id: name, ordinal: "one.ordinal + copy", population_ordinal: "one.population_ordinal + copy", unknown_to_engine_since_epoch_ms: "copy",
      // In its text, since PostgreSQL's own JSON text is not the canonical one.
      public_identity_json: `replace(one.public_identity_json, '"${exact.instance.processInstanceId}"', '"copy-' || copy || '"')`,
    });
    await copy("operate_execution_publications", { process_instance_id: name });
    await seedInPortions({ first: 1, last: 10_001 }, async (first, last) => await runtime.query({
      text: `INSERT INTO bpmn_platform.operate_execution_history_gaps
        SELECT convert_to('copy-' || copy, 'UTF8'), 0, 1, copy, false FROM generate_series($1::bigint, $2::bigint) AS copy`,
      values: [first, last],
    }));
    const { withGap: { count, first } } = await losses();
    assert.deepEqual([count, first.length, first[0]!.processInstanceId, first[49]!.processInstanceId], [10_000, 50, "copy-10001", "copy-9952"]);
    const { withoutEnd, unknown, instances } = await new PostgresqlInstanceReleaseRepository(runtime).read(86_400_000);
    assert.deepEqual([withoutEnd, unknown, instances.length, instances[0]!.instance.processInstanceId, instances[199]!.instance.processInstanceId], [10_000, 10_000, 200, "copy-1", "copy-200"]);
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
