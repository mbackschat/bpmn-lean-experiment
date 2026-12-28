import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import {
  FlowNodeMetricsResultKind,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  ExecutionPublicationPage,
  FlowNodeOccurrencePage,
} from "@bpmn-lean/platform-contracts";
import {
  ExecutionPublicationCursorError,
  PostgresqlExecutionRecoveryStep,
  PostgresqlOperateRecoveryFailureCode,
  PostgresqlProcessInstanceRepository,
  PostgresqlOperateRecoveryCandidateSource,
  OperatePostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-operate";
import type {
  OperateProcessRegistration,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import {
  PostgresqlExecutionProjectionReader,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlFlowNodeMetricsReader,
} from "@bpmn-lean/platform-operate";
import {
  PostgresqlProjectionReadKind,
} from "@bpmn-lean/platform-operate";
import {
  completedPage,
  firstPage,
  failedPage,
  pageOf,
  registration,
  secondPage,
} from "../execution-publication-fixture.ts";
import {
  occurrenceFirstPage,
  occurrenceSecondPage,
  taskOccurrence,
} from "../flow-node-occurrence-fixture.ts";
import {
  createOperateTestRuntime,
  migrateOperateDatabase,
  resetOperateDatabase,
} from "./postgresql-operate-test-support.ts";
import { candidateKey, observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL projection freshness requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-projection-freshness", 12);

  before(async () => await migrateOperateDatabase(baseUrl));
  after(async () => await runtime.close());

  test("metrics accepts equivalent top-level definition key ordering", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    const original = registration.instance.definition;
    // decodeDefinitionMetadata in postgresql-definition-values.ts returns overlay before capabilities.
    const definition = {
      processId: original.processId,
      version: original.version,
      source: original.source,
      semanticProfile: original.semanticProfile,
      sourceOverlay: original.sourceOverlay,
      startCapabilities: original.startCapabilities,
    } as const satisfies DeployedDefinitionVersion;
    assert.deepEqual(definition, original);
    assert.notEqual(JSON.stringify(definition), JSON.stringify(original));

    const metrics = await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 })
      .read(definition);
    assert.equal(metrics.kind, PostgresqlProjectionReadKind.Available);
    if (metrics.kind === PostgresqlProjectionReadKind.Available) {
      assert.equal(metrics.read.value.kind, FlowNodeMetricsResultKind.Available);
    }
    if (metrics.kind === PostgresqlProjectionReadKind.Available &&
      metrics.read.value.kind === FlowNodeMetricsResultKind.Available) {
      assert.deepEqual(metrics.read.value.snapshot.definition, definition);
      assert.equal(metrics.read.value.snapshot.population.processInstances, 1);
      assert.deepEqual(metrics.read.value.snapshot.flowNodes, [{
        elementId: "StartEvent_1", frequency: 1, running: 0, completed: 1,
        cancelled: 0, stopped: 0, completedDuration: null,
      }, {
        elementId: "Task_1", frequency: 1, running: 1, completed: 0,
        cancelled: 0, stopped: 0, completedDuration: null,
      }]);
    }
  });

  test("metrics accepts reordered source identity and start capability keys", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    const definition = registration.instance.definition;
    const reordered = {
      ...definition,
      source: {
        decodedAs: definition.source.decodedAs,
        declaredEncoding: definition.source.declaredEncoding,
        byteLength: definition.source.byteLength,
        sha256: definition.source.sha256,
        id: definition.source.id,
        kind: definition.source.kind,
      },
      startCapabilities: { timerStarts: [], messageStarts: [] },
    } as const satisfies DeployedDefinitionVersion;
    assert.deepEqual(reordered, definition);
    assert.notEqual(JSON.stringify(reordered), JSON.stringify(definition));
    const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 });
    const baseline = await reader.read(definition);
    assert.equal(baseline.kind, PostgresqlProjectionReadKind.Available);
    assert.deepEqual(await reader.read(reordered), baseline);
  });

  test("metrics refuses full definition metadata drift despite matching indexed identity", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    const definition = registration.instance.definition;
    const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 });
    for (const drifted of [
      { ...definition, semanticProfile: "other-profile" },
      { ...definition, source: { ...definition.source, id: "other-source" } },
      { ...definition, source: { ...definition.source, byteLength: definition.source.byteLength + 1 } },
      { ...definition, source: { ...definition.source, declaredEncoding: null } },
      { ...definition, source: { ...definition.source, decodedAs: null } },
      { ...definition, sourceOverlay: { id: "other-overlay", sha256: "b".repeat(64) } },
      { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "Other_Start", durationMs: 1 }] } },
    ] as const satisfies readonly DeployedDefinitionVersion[]) {
      assert.equal((await reader.read(drifted)).kind, PostgresqlProjectionReadKind.Unavailable);
    }
  });

  test("one metrics statement includes a registration committed after cut H and says that its steps are not counted yet", async () => {
    await resetOperateDatabase(runtime);
    const first = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, first);
    const reader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 });
    const atH = await reader.read(registration.instance.definition);
    assert.equal(atH.kind, PostgresqlProjectionReadKind.Available);
    if (atH.kind !== PostgresqlProjectionReadKind.Available) return;
    assert.equal(atH.read.value.kind, FlowNodeMetricsResultKind.Available);
    if (atH.read.value.kind === FlowNodeMetricsResultKind.Available) {
      assert.equal(atH.read.value.snapshot.population.processInstances, 1);
    }

    await register(runtime, "Instance_H_plus_1");
    const afterRegistration = await reader.read(registration.instance.definition);
    assert.deepEqual(notYetCounted(afterRegistration), [2, 1, 2], "the steps of the first one stay");

    for (const [registeredAt, why] of [["0", "it is not new any more"], ["NULL", "it is from before the time was stored"]] as const) {
      await runtime.query({
        text: `UPDATE bpmn_platform.operate_process_instances SET registered_at_epoch_ms = ${registeredAt} WHERE process_instance_id = $1`,
        values: [new TextEncoder().encode("Instance_H_plus_1")],
      });
      assert.equal((await reader.read(registration.instance.definition)).kind, PostgresqlProjectionReadKind.Unavailable, why);
    }
  });

  test("metrics uses one query, leaves out a closed instance that nobody read, and refuses expired active evidence", async () => {
    await resetOperateDatabase(runtime);
    const definition = {
      ...structuredClone(registration.instance.definition),
      processId: "Process_\u0000terminal",
    };
    const terminal = await registerDefinition(runtime, "terminal\u0000instance", definition);
    await new PostgresqlProcessInstanceRepository(runtime).recordObservation(
      terminal.instance.processInstanceId,
      "closed",
    );
    let queryCount = 0;
    const counted = countQueries(runtime, () => queryCount += 1);
    const reader = new PostgresqlFlowNodeMetricsReader({
      runtime: counted,
      maxAgeMs: 60_000,
    });
    const allTerminal = await reader.read(definition);
    assert.deepEqual(notYetCounted(allTerminal), [1, 1, 0]);
    assert.equal(queryCount, 1);
    assert.equal((await runtime.query({ text: "SELECT 1 AS value" })).rows[0]?.value, 1);

    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await runtime.query({
      text: `
        WITH execution AS (
          UPDATE bpmn_platform.operate_execution_publications
          SET last_complete_observed_at_epoch_ms = 0
          WHERE process_instance_id = $1
          RETURNING process_instance_id
        )
        UPDATE bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
        SET last_complete_observed_at_epoch_ms = 0
        FROM execution
        WHERE occurrence.process_instance_id = execution.process_instance_id
      `,
      values: [candidateKey(exact)],
    });
    assert.equal(
      (await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 1 }).read(
        registration.instance.definition,
      )).kind,
      PostgresqlProjectionReadKind.Unavailable,
    );
  });

  test("execution reads require aligned fresh E1 and occurrence facts and reject status drift", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeExecution(runtime, exact, firstPage());
    let queryCount = 0;
    const reader = new PostgresqlExecutionProjectionReader({
      runtime: countQueries(runtime, () => queryCount += 1),
      maxAgeMs: 60_000,
    });
    assert.equal(
      (await reader.page(exact.instance.processInstanceId, {
        afterRevision: 0,
        limit: 1,
      })).kind,
      PostgresqlProjectionReadKind.Unavailable,
      "a complete E1 head without aligned occurrence freshness must not succeed",
    );

    await observeOccurrence(runtime, exact, occurrenceFirstPage());
    const available = await reader.page(exact.instance.processInstanceId, {
      afterRevision: 0,
      limit: 1,
    });
    assert.equal(available.kind, PostgresqlProjectionReadKind.Available);
    assert.equal(available.kind === PostgresqlProjectionReadKind.Available
      ? available.read.value.headRevision
      : null, 2);
    assert.equal(queryCount, 2);
    const exported = await reader.export(exact.instance.processInstanceId);
    assert.equal(exported.kind, PostgresqlProjectionReadKind.Available);
    assert.equal(queryCount, 3);
    await assert.rejects(
      reader.page(exact.instance.processInstanceId, { afterRevision: 1 }),
      ExecutionPublicationCursorError,
      "the statement finds the retained batch around the cursor",
    );

    await runtime.query({
      text: `
        UPDATE bpmn_platform.operate_execution_publications
        SET current_process_status = 'completed'
        WHERE process_instance_id = $1
      `,
      values: [candidateKey(exact)],
    });
    const drifted = await reader.export(exact.instance.processInstanceId);
    assert.equal(drifted.kind, PostgresqlProjectionReadKind.Unavailable);
    assert.ok(drifted.kind === PostgresqlProjectionReadKind.Unavailable && drifted.cause instanceof TypeError);
  });

  test("execution reads tell a projection under way from a gap, a lost batch and a drifted one", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 });
    const { processInstanceId } = exact.instance;
    const change = async (sql: string): Promise<void> => {
      await runtime.query({ text: `${sql} WHERE process_instance_id = $1`, values: [candidateKey(exact)] });
    };
    const isQuiet = async (label: string): Promise<void> => {
      assert.deepEqual(await reader.export(processInstanceId), { kind: PostgresqlProjectionReadKind.Unavailable }, label);
    };
    const isLoud = async (read: Promise<Readonly<{ kind: unknown; cause?: unknown }>>, label: string): Promise<void> => {
      const { kind, cause } = await read;
      assert.equal(kind, PostgresqlProjectionReadKind.Unavailable, label);
      assert.ok(cause instanceof Error, label);
    };
    const publications = "UPDATE bpmn_platform.operate_execution_publications SET";
    const batches = "UPDATE bpmn_platform.operate_execution_publication_batches SET";

    await isQuiet("no projection yet");
    await observeExecution(runtime, exact, firstPage(3));
    await isQuiet("the first page of two");
    await change(`${publications} status = 'gap'`);
    await isLoud(reader.export(processInstanceId), "a gap over an incomplete projection");
    await change(`${publications} status = 'healthy'`);
    await observeExecution(runtime, exact, secondPage());
    await isQuiet("no occurrence projection yet");
    await observeOccurrence(runtime, exact, occurrenceFirstPage(3));
    await isQuiet("the occurrences lag");
    await observeOccurrence(runtime, exact, occurrenceSecondPage());

    const page = async (afterRevision: number, limit?: number) =>
      await reader.page(processInstanceId, { afterRevision, ...limit === undefined ? {} : { limit } });
    assert.equal((await reader.export(processInstanceId)).kind, PostgresqlProjectionReadKind.Available);
    assert.equal((await page(0, 1)).kind, PostgresqlProjectionReadKind.Available, "a page its limit ends before the head");
    assert.equal((await page(3)).kind, PostgresqlProjectionReadKind.Available);
    await assert.rejects(page(1), ExecutionPublicationCursorError);
    await assert.rejects(page(4), ExecutionPublicationCursorError);

    // The columns say that the first batch holds revision 3 as well; its payload does not.
    await change(`${batches} through_revision = CASE from_revision WHEN 0 THEN 4 ELSE through_revision END`);
    await isLoud(page(1), "a drifted batch around the cursor");
    assert.equal((await page(3)).kind, PostgresqlProjectionReadKind.Available, "the head is a valid cursor");
    await change(`${batches} through_revision = CASE from_revision WHEN 0 THEN 2 ELSE through_revision END`);

    const longer = longerPages(51);
    await observeExecution(runtime, exact, longer.execution);
    await observeOccurrence(runtime, exact, longer.occurrence);
    const exported = await reader.export(processInstanceId);
    assert.equal(exported.kind === PostgresqlProjectionReadKind.Available ? exported.read.value.batches.length : exported.kind, 51);

    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_execution_publication_records WHERE revision = 52" });
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_execution_publication_batches WHERE through_revision = 52" });
    await isLoud(reader.export(processInstanceId), "the last batch is lost, for the export");
    await isLoud(page(3), "the last batch is lost, for a page with room for it");
    await isLoud(page(51), "the last batch is lost, for a cursor that starts it");
    assert.equal((await page(0, 1)).kind, PostgresqlProjectionReadKind.Available, "a page that does not reach it");
  });

  test("a cursor inside a batch blames the caller only while the batch and its records are whole", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    const page = async () => await new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 })
      .page(exact.instance.processInstanceId, { afterRevision: 1 });
    await assert.rejects(page(), ExecutionPublicationCursorError);
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_execution_publication_records WHERE revision = 1" });
    const lost = await page();
    assert.ok(lost.kind === PostgresqlProjectionReadKind.Unavailable && lost.cause instanceof TypeError);
    await clearStamps(runtime);
    const unstamped = await new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 }).export(exact.instance.processInstanceId);
    assert.ok(unstamped.kind === PostgresqlProjectionReadKind.Unavailable && unstamped.cause instanceof TypeError, "reported without the stamps too");
  });

  test("a retained state below the producer's head is corruption for the reader as for recovery", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await runtime.query({ text: `
      UPDATE bpmn_platform.operate_execution_publications
      SET producer_head_revision = 3, last_complete_observed_at_epoch_ms = NULL
    ` });
    const read = await new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 }).export(exact.instance.processInstanceId);
    assert.ok(read.kind === PostgresqlProjectionReadKind.Unavailable && read.cause instanceof TypeError);
    const step = await new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async () => assert.fail("recovery asked the engine") } })
      .prepare(candidateKey(exact));
    assert.deepEqual([step.kind, "code" in step && step.code], ["fail", PostgresqlOperateRecoveryFailureCode.StoredCorruption]);
  });

  // Migration 0009 added the stamps as nullable columns, so an instance recorded before it has none.
  test("a running instance older than the stamps is quiet, and recovery reaches and stamps it", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await clearStamps(runtime);
    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 });
    const metrics = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 });
    assert.deepEqual(await reader.export(exact.instance.processInstanceId), { kind: PostgresqlProjectionReadKind.Unavailable });
    assert.equal((await metrics.read(exact.instance.definition)).kind, PostgresqlProjectionReadKind.Unavailable);
    assert.deepEqual(await candidates(runtime), [[candidateKey(exact)], [candidateKey(exact)]]);

    await observeExecution(runtime, exact, noSuffixExecutionPage());
    await observeOccurrence(runtime, exact, noSuffixOccurrencePage());
    assert.equal((await reader.export(exact.instance.processInstanceId)).kind, PostgresqlProjectionReadKind.Available);
    assert.equal((await metrics.read(exact.instance.definition)).kind, PostgresqlProjectionReadKind.Available);
  });

  test("a finished instance older than the stamps is served, since recovery never lists it", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await new PostgresqlProcessInstanceRepository(runtime).recordObservation(exact.instance.processInstanceId, "closed");
    await observeExecution(runtime, exact, completedPage());
    await clearStamps(runtime);
    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 1 });
    assert.deepEqual(await reader.export(exact.instance.processInstanceId), { kind: PostgresqlProjectionReadKind.Unavailable }, "its occurrences lag");
    assert.deepEqual(await candidates(runtime), [[], [candidateKey(exact)]]);

    await observeOccurrence(runtime, exact, occurrenceSecondPage());
    await clearStamps(runtime);
    assert.deepEqual(await candidates(runtime), [[], []]);
    assert.equal((await reader.export(exact.instance.processInstanceId)).kind, PostgresqlProjectionReadKind.Available);
    assert.equal((await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 1 }).read(exact.instance.definition)).kind,
      PostgresqlProjectionReadKind.Available);
  });

  test("while an instance goes on, the metrics count it as its steps were last seen, until they follow", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    const metrics = async () => {
      const read = await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 }).read(exact.instance.definition);
      if (read.kind !== PostgresqlProjectionReadKind.Available || read.read.value.kind !== FlowNodeMetricsResultKind.Available) return read.kind;
      const { population: { notYetCounted: unread }, flowNodes } = read.read.value.snapshot;
      return [...(unread === 0 ? [] : [unread]), ...flowNodes.map(({ elementId, running, completed }) => [elementId, running, completed])];
    };
    await observeExecution(runtime, exact, firstPage());
    assert.deepEqual(await metrics(), [1], "nothing is known of its steps");
    await observeOccurrence(runtime, exact, occurrenceFirstPage());
    const before = [["StartEvent_1", 0, 1], ["Task_1", 1, 0]];
    assert.deepEqual(await metrics(), before);
    await observeExecution(runtime, exact, completedPage());
    assert.deepEqual(await metrics(), before, "it is over, and its last step is not stored");
    await runtime.query({ text: "UPDATE bpmn_platform.operate_flow_node_occurrence_publications SET last_complete_observed_at_epoch_ms = 0" });
    assert.equal(await metrics(), PostgresqlProjectionReadKind.Unavailable, "seen too long ago");
    await observeOccurrence(runtime, exact, occurrenceSecondPage());
    assert.deepEqual(await metrics(), [["StartEvent_1", 0, 1], ["Task_1", 0, 1]]);
  });

  test("an instance whose id has characters that jsonb refuses or that look like an open step is read and searched like any other", async () => {
    await resetOperateDatabase(runtime);
    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 });
    for (const id of ["\u0000", '"terminal":null', "\\u0000"]) {
      const exact = await register(runtime, id);
      await observeExecution(runtime, exact, pageOf(firstPage(), id));
      await observeOccurrence(runtime, exact, pageOf(occurrenceFirstPage(), id));
      await observeExecution(runtime, exact, pageOf(completedPage(), id));
      assert.deepEqual(await candidates(runtime), [[], [candidateKey(exact)]], "its last step is missing");
      await observeOccurrence(runtime, exact, pageOf(occurrenceSecondPage(), id));
      assert.deepEqual(await candidates(runtime), [[], []]);
      assert.equal((await reader.export(id)).kind, PostgresqlProjectionReadKind.Available);
    }
  });

  test("exact no-suffix observations advance both database-clock completion watermarks", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await runtime.query({
      text: `
        WITH execution AS (
          UPDATE bpmn_platform.operate_execution_publications
          SET last_complete_observed_at_epoch_ms = 0
          WHERE process_instance_id = $1
          RETURNING process_instance_id
        )
        UPDATE bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
        SET last_complete_observed_at_epoch_ms = 0
        FROM execution
        WHERE occurrence.process_instance_id = execution.process_instance_id
      `,
      values: [candidateKey(exact)],
    });

    await observeExecution(runtime, exact, noSuffixExecutionPage());
    await observeOccurrence(runtime, exact, noSuffixOccurrencePage());
    const watermarks = await runtime.query({
      text: `
        SELECT
          e.last_complete_observed_at_epoch_ms::text AS execution_watermark,
          e.current_process_status,
          o.last_complete_observed_at_epoch_ms::text AS occurrence_watermark
        FROM bpmn_platform.operate_execution_publications AS e
        JOIN bpmn_platform.operate_flow_node_occurrence_publications AS o
          USING (process_instance_id)
        WHERE e.process_instance_id = $1
      `,
      values: [candidateKey(exact)],
    });
    assert.ok(Number(watermarks.rows[0]?.execution_watermark) > 0);
    assert.ok(Number(watermarks.rows[0]?.occurrence_watermark) > 0);
    assert.equal(watermarks.rows[0]?.current_process_status, "running");
  });

  test("an instance that stopped without an end is read until the reason is stored, and served from then on", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await new PostgresqlProcessInstanceRepository(runtime).recordObservation(exact.instance.processInstanceId, "closed");
    const reader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 1 });
    const metrics = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 1 });
    assert.equal((await metrics.read(exact.instance.definition)).kind, PostgresqlProjectionReadKind.Unavailable);
    assert.deepEqual(await candidates(runtime), [[candidateKey(exact)], []]);

    const page = noSuffixExecutionPage();
    await observeExecution(runtime, exact, { ...page, current: { ...page.current!, stopped: "endedOutsideEngine" } });
    await clearStamps(runtime);
    assert.deepEqual(await candidates(runtime), [[], []]);
    const execution = await reader.export(exact.instance.processInstanceId);
    assert.equal(execution.kind === PostgresqlProjectionReadKind.Available && execution.read.value.current.stopped, "endedOutsideEngine");
    const read = await metrics.read(exact.instance.definition);
    if (read.kind !== PostgresqlProjectionReadKind.Available || read.read.value.kind !== FlowNodeMetricsResultKind.Available) {
      return assert.fail(JSON.stringify(read));
    }
    const { population, flowNodes } = read.read.value.snapshot;
    assert.deepEqual(population.stopped, { stoppedByEngine: 0, endedOutsideEngine: 1, stoppedUnknown: 0 });
    assert.deepEqual(flowNodes.map(({ elementId, running, stopped }) => [elementId, running, stopped]), [["StartEvent_1", 0, 0], ["Task_1", 0, 1]]);
    await assert.rejects(runtime.query({ text: "UPDATE bpmn_platform.operate_execution_publications SET current_process_status = 'completed'" }), { code: "23514" });
  });

  test("failed E1 with aligned but still open occurrences stays unavailable and retains E2 recovery", async () => {
    await resetOperateDatabase(runtime);
    const exact = await register(runtime, registration.instance.processInstanceId);
    await observeComplete(runtime, exact);
    await new PostgresqlProcessInstanceRepository(runtime).recordObservation(exact.instance.processInstanceId, "closed");
    await observeExecution(runtime, exact, failedPage());
    const suffix = occurrenceSecondPage();
    await observeOccurrence(runtime, exact, {
      ...suffix,
      batches: [{ ...suffix.batches[0]!, commandId: "command-failure", transitions: [] }],
    });
    assert.equal((await new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 60_000 })
      .export(exact.instance.processInstanceId)).kind, PostgresqlProjectionReadKind.Unavailable);
    assert.equal((await new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 60_000 })
      .read(exact.instance.definition)).kind, PostgresqlProjectionReadKind.Unavailable);
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    assert.deepEqual(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 10), []);
    assert.deepEqual(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10), [candidateKey(exact)]);
  });

  for (const terminal of ["completed", "failed"] as const) {
    test(`a closed aligned ${terminal} projection remains readable after its observation age`, async () => {
      await resetOperateDatabase(runtime);
      const exact = await register(runtime, registration.instance.processInstanceId);
      await observeComplete(runtime, exact);
      await new PostgresqlProcessInstanceRepository(runtime).recordObservation(
        exact.instance.processInstanceId,
        "closed",
      );
      await observeExecution(runtime, exact, terminal === "failed" ? failedPage() : completedPage());
      const occurrence = occurrenceSecondPage();
      const batch = occurrence.batches[0]!;
      await observeOccurrence(runtime, exact, terminal === "failed" ? {
        ...occurrence,
        batches: [{
          ...batch,
          commandId: "command-failure",
          transitions: [{
            revision: 3,
            started: [],
            ended: [{ occurrence: taskOccurrence, terminal: "cancelled" }],
          }],
        }],
      } : occurrence);
      await runtime.query({
        text: `
          WITH execution AS (
            UPDATE bpmn_platform.operate_execution_publications AS publication
            SET last_complete_observed_at_epoch_ms = 0
            WHERE publication.process_instance_id = $1
            RETURNING publication.process_instance_id
          )
          UPDATE bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
          SET last_complete_observed_at_epoch_ms = 0
          FROM execution
          WHERE occurrence.process_instance_id = execution.process_instance_id
        `,
        values: [candidateKey(exact)],
      });

      const read = await new PostgresqlExecutionProjectionReader({
        runtime,
        maxAgeMs: 1,
      }).page(exact.instance.processInstanceId, { afterRevision: 0, limit: 1 });
      assert.equal(read.kind, PostgresqlProjectionReadKind.Available);
      if (read.kind === PostgresqlProjectionReadKind.Available) {
        const freshness = read.read.freshness;
        assert.ok(freshness !== null);
        assert.ok(freshness.observedAfterEpochMs > 0);
      }
      const metrics = await new PostgresqlFlowNodeMetricsReader({
        runtime,
        maxAgeMs: 1,
      }).read(exact.instance.definition);
      assert.equal(metrics.kind, PostgresqlProjectionReadKind.Available);
      if (metrics.kind === PostgresqlProjectionReadKind.Available) {
        const freshness = metrics.read.freshness;
        assert.ok(freshness !== null);
        assert.ok(freshness.observedAfterEpochMs > 0);
        if (terminal === "failed" && metrics.read.value.kind === FlowNodeMetricsResultKind.Available) {
          assert.deepEqual(metrics.read.value.snapshot.flowNodes, [{
            elementId: "StartEvent_1", frequency: 1, running: 0, completed: 1,
            cancelled: 0, stopped: 0, completedDuration: null,
          }, {
            elementId: "Task_1", frequency: 1, running: 0, completed: 0,
            cancelled: 1, stopped: 0, completedDuration: null,
          }]);
        }
      }
      const executionReader = new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs: 1 });
      const metricsReader = new PostgresqlFlowNodeMetricsReader({ runtime, maxAgeMs: 1 });
      for (const [table, damage, repair] of [
        ["operate_execution_publications", "status = 'gap'", "status = 'healthy'"],
        ["operate_execution_publications", "status = 'unavailable'", "status = 'healthy'"],
        ["operate_execution_publications", "producer_head_revision = 4", "producer_head_revision = 3"],
        ["operate_flow_node_occurrence_publications", "status = 'gap'", "status = 'healthy'"],
        ["operate_flow_node_occurrence_publications", "status = 'unavailable'", "status = 'healthy'"],
        ["operate_flow_node_occurrence_publications", "head_revision = 2", "head_revision = 3"],
        ["operate_flow_node_occurrence_publications", "producer_head_revision = 4", "producer_head_revision = 3"],
      ]) {
        await runtime.query({ text: `UPDATE bpmn_platform.${table} SET ${damage} WHERE process_instance_id = $1`, values: [candidateKey(exact)] });
        assert.equal((await executionReader.export(exact.instance.processInstanceId)).kind, PostgresqlProjectionReadKind.Unavailable, damage);
        assert.deepEqual(countedOf(await metricsReader.read(exact.instance.definition)), countedOf(metrics), "the instance is counted already");
        await runtime.query({ text: `UPDATE bpmn_platform.${table} SET ${repair} WHERE process_instance_id = $1`, values: [candidateKey(exact)] });
      }
    });
  }
}

async function register(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
): Promise<OperateProcessRegistration> {
  return await registerDefinition(runtime, processInstanceId, registration.instance.definition);
}

async function registerDefinition(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
  definition: typeof registration.instance.definition,
): Promise<OperateProcessRegistration> {
  const instance = { processInstanceId, definition: structuredClone(definition) };
  const locator = `locator:${processInstanceId}`;
  const ordinal = await new PostgresqlProcessInstanceRepository(runtime)
    .recordConfirmed({ instance, locator });
  return { ordinal, instance, locator, observation: "active" };
}

/** The population, how many of it are not counted yet, and the number of steps, or why there is no answer. */
function notYetCounted(read: Awaited<ReturnType<PostgresqlFlowNodeMetricsReader["read"]>>) {
  if (read.kind !== PostgresqlProjectionReadKind.Available || read.read.value.kind !== FlowNodeMetricsResultKind.Available) return read.kind;
  const { population, flowNodes } = read.read.value.snapshot;
  return [population.processInstances, population.notYetCounted, flowNodes.length];
}

/** The statistics without the time they were read at. */
function countedOf(read: Awaited<ReturnType<PostgresqlFlowNodeMetricsReader["read"]>>) {
  return read.kind === PostgresqlProjectionReadKind.Available ? read.read.value : read.kind;
}

/** Leaves every projection as migration 0009 found it. */
async function clearStamps(runtime: PostgresqlRuntime): Promise<void> {
  for (const table of ["operate_execution_publications", "operate_flow_node_occurrence_publications"]) {
    await runtime.query({ text: `UPDATE bpmn_platform.${table} SET last_complete_observed_at_epoch_ms = NULL` });
  }
}

/** What recovery lists, for the committed executions and for the occurrences. */
async function candidates(runtime: PostgresqlRuntime): Promise<readonly (readonly Uint8Array[])[]> {
  const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
  return [
    await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 10),
    await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10),
  ];
}

async function observeComplete(
  runtime: PostgresqlRuntime,
  exact: OperateProcessRegistration,
): Promise<void> {
  await observeExecution(runtime, exact, firstPage());
  await observeOccurrence(runtime, exact, occurrenceFirstPage());
}

function noSuffixExecutionPage(): ExecutionPublicationPage {
  const initial = firstPage();
  return {
    ...initial,
    requestedAfterRevision: initial.headRevision,
    pageThroughRevision: initial.headRevision,
    batches: [],
  };
}

function noSuffixOccurrencePage(): FlowNodeOccurrencePage {
  const initial = occurrenceFirstPage();
  return {
    ...initial,
    requestedAfterRevision: initial.headRevision,
    pageThroughRevision: initial.headRevision,
    batches: [],
  };
}

/** What follows the fixtures' two batches until the instance holds `count`, each later one of a single revision. */
function longerPages(count: number): Readonly<{ execution: ExecutionPublicationPage; occurrence: FlowNodeOccurrencePage }> {
  const last = secondPage();
  const head = count + 1;
  const range = { requestedAfterRevision: 3, pageThroughRevision: head, headRevision: head };
  const suffix = Array.from({ length: count - 2 }, (_, index) => (
    { commandId: `command-${String(index)}`, fromRevision: 3 + index, throughRevision: 4 + index }));
  return {
    execution: { ...last, ...range, current: { ...last.current!, revision: head },
      batches: suffix.map((batch) => ({ ...batch, transitions: [{ ...last.batches[0]!.transitions[0]!, revision: batch.throughRevision }] })) },
    occurrence: { ...occurrenceSecondPage(), ...range, batches: suffix.map((batch) => ({ ...batch, transitions: [] })) },
  };
}

function countQueries(
  runtime: PostgresqlRuntime,
  increment: () => void,
): PostgresqlRuntime {
  return {
    query: async (query) => {
      increment();
      return await runtime.query(query);
    },
    transaction: async (run) => await runtime.transaction(run),
    withDedicatedSession: async (run) => await runtime.withDedicatedSession(run),
    databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(),
    close: async () => await runtime.close(),
  };
}
