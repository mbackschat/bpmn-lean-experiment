import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  ExecutionPublicationReconciliationKind,
  FlowNodeMetricsAggregationService,
  FlowNodeOccurrenceReconciliationKind,
  FlowNodeOccurrenceReconciliationService,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type {
  FlowNodeOccurrenceReconciliationResult,
  OperateProcessRegistration,
} from "@bpmn-lean/platform-operate";

import { firstPage, headOnlyPage, headPageWithoutCurrent, secondPage } from "./execution-publication-fixture.ts";
import {
  occurrenceFirstPage,
  occurrenceRegistration,
  occurrenceSecondPage,
  occurrenceSecondPageWithoutLifecycle,
} from "./flow-node-occurrence-fixture.ts";

test("revision-zero rebuild retains prior semantic bytes after a late public failure", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-reconcile-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    await instances.recordConfirmed({
      instance: occurrenceRegistration.instance,
      locator: occurrenceRegistration.locator,
    });
    const registration = await instances.getRegistration("Instance_1");
    assert.ok(registration);
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());

    const gateway = new QueueGateway([
      { kind: "available", page: occurrenceFirstPage(3) },
      { kind: "available", page: occurrenceSecondPage() },
    ]);
    const service = new FlowNodeOccurrenceReconciliationService({
      publications: occurrences,
      gateway,
    });
    assert.equal((await service.reconcile(registration)).kind,
      FlowNodeOccurrenceReconciliationKind.Available);
    assert.deepEqual(gateway.cursors, [0, 2]);
    const before = semanticRows(databaseFile);

    const drift = occurrenceSecondPage();
    const driftBatch = drift.batches[0];
    assert.ok(driftBatch);
    Reflect.set(driftBatch, "commandId", "command-drift");
    gateway.reset([
      { kind: "available", page: occurrenceFirstPage(3) },
      { kind: "available", page: drift },
    ]);
    assert.equal((await service.rebuild(registration)).kind,
      FlowNodeOccurrenceReconciliationKind.Gap);
    assert.deepEqual(gateway.cursors, [0, 2]);
    assert.deepEqual(semanticRows(databaseFile), before);

    gateway.reset([
      { kind: "available", page: occurrenceFirstPage(3) },
      { kind: "available", page: occurrenceSecondPage() },
    ]);
    assert.equal((await service.reconcile(registration)).kind,
      FlowNodeOccurrenceReconciliationKind.Gap);
    assert.deepEqual(gateway.cursors, []);
    assert.equal((await service.rebuild(registration)).kind,
      FlowNodeOccurrenceReconciliationKind.Available);
    assert.deepEqual(semanticRows(databaseFile), before);
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("classifies an engine integrity failure as a gap without repairing", async () => {
  const publications = {
    get: async () => ({ headRevision: 2 }),
    applyPage: async () => { throw new Error("must not apply"); },
    replaceFromPages: async () => { throw new Error("must not replace"); },
    markCalls: [] as string[],
    async mark(_registration: unknown, status: string) { this.markCalls.push(status); },
  };
  const gateway = new QueueGateway([{ kind: "integrityFailure" }]);
  const service = new FlowNodeOccurrenceReconciliationService({
    publications: publications as never,
    gateway,
  });
  assert.equal((await service.reconcile(occurrenceRegistration)).kind,
    FlowNodeOccurrenceReconciliationKind.Gap);
  assert.deepEqual(gateway.cursors, [2]);
  assert.deepEqual(publications.markCalls, ["gap"]);
});

test("completes paging when a page reaches the producer head, empty batches included", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-paging-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    await instances.recordConfirmed({
      instance: occurrenceRegistration.instance,
      locator: occurrenceRegistration.locator,
    });
    const registration = await instances.getRegistration("Instance_1");
    assert.ok(registration);
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());
    for (const method of ["reconcile", "rebuild"] as const) {
      const gateway = new QueueGateway([
        { kind: "available", page: occurrenceFirstPage(3) },
        { kind: "available", page: occurrenceSecondPageWithoutLifecycle() },
      ]);
      const service = new FlowNodeOccurrenceReconciliationService({
        publications: occurrences,
        gateway,
      });
      const result: FlowNodeOccurrenceReconciliationResult = await service[method](registration);
      assert.equal(result.kind, FlowNodeOccurrenceReconciliationKind.Available, method);
      if (result.kind !== FlowNodeOccurrenceReconciliationKind.Available) return;
      assert.deepEqual(gateway.cursors, [0, 2], method);
      assert.equal(result.projection.headRevision, 3, method);
      assert.deepEqual(
        result.projection.batches.map(({ transitions }) => transitions.length),
        [2, 0],
        method,
      );
      assert.deepEqual(
        result.projection.occurrences.map(({ occurrence, terminal }) => [occurrence.elementId, terminal]),
        [["StartEvent_1", "completed"], ["Task_1", null]],
        method,
      );
    }
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("reads its retained occurrence cursor after E1 has advanced and applies the suffix", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-e1-ahead-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    await instances.recordConfirmed({
      instance: occurrenceRegistration.instance,
      locator: occurrenceRegistration.locator,
    });
    const registration = await instances.getRegistration("Instance_1");
    assert.ok(registration);
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    await executions.applyPage(registration, secondPage());
    const gateway = new QueueGateway([
      { kind: "available", page: occurrenceSecondPage() },
    ]);
    const service = new FlowNodeOccurrenceReconciliationService({
      publications: occurrences,
      gateway,
    });
    assert.equal((await service.reconcile(registration)).kind,
      FlowNodeOccurrenceReconciliationKind.Available);
    assert.deepEqual(gateway.cursors, [2]);
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("waits, without marking anything, for an execution that is not whole or not as far as the occurrences", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-not-ready-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    await instances.recordConfirmed({
      instance: occurrenceRegistration.instance,
      locator: occurrenceRegistration.locator,
    });
    const registration = await instances.getRegistration("Instance_1");
    assert.ok(registration);
    const reconcile = async (method: "reconcile" | "rebuild", ...pages: readonly unknown[]) =>
      (await new FlowNodeOccurrenceReconciliationService({
        publications: occurrences,
        gateway: new QueueGateway(pages.map((page) => ({ kind: "available", page }))),
      })[method](registration)).kind;
    const { Available, Unavailable } = FlowNodeOccurrenceReconciliationKind;

    assert.equal(await reconcile("reconcile", occurrenceFirstPage()), Unavailable, "no execution yet");
    await executions.applyPage(registration, firstPage());
    assert.equal(await reconcile("reconcile", occurrenceFirstPage()), Available);
    assert.equal(await reconcile("reconcile", occurrenceSecondPage()), Unavailable, "the instance moved after its execution was read");
    await executions.applyPage(registration, headPageWithoutCurrent(secondPage()));
    assert.equal(await reconcile("reconcile", occurrenceSecondPage()), Unavailable, "its state is not read yet");
    assert.equal(await reconcile("rebuild", occurrenceFirstPage(3), occurrenceSecondPage()), Unavailable, "nor for a rebuild");
    await executions.applyPage(registration, headOnlyPage(3, true));
    assert.equal(await reconcile("reconcile", occurrenceSecondPage()), Available);
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("asks the engine again after it was away, from the head it had stored, and the metrics recover with it", async () => {
  await withProjections(async ({ databaseFile, executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    await executions.applyPage(registration, secondPage());
    const gateway = new QueueGateway([{ kind: "unavailable" }]);
    const definition = occurrenceRegistration.instance.definition;
    const metrics = new FlowNodeMetricsAggregationService({
      definitions: { get: async () => definition },
      population: { listExactDefinitionVersion: async () => [registration] },
      executions: {
        reconcile: async () => ({ kind: ExecutionPublicationReconciliationKind.Available, projection: {} as never }),
      },
      occurrences: new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway }),
    });
    const version = { processId: definition.processId, version: definition.version };
    const before = semanticRows(databaseFile);

    assert.equal((await metrics.get(version))?.kind, "unavailable");
    const stored = await occurrences.get("Instance_1");
    assert.deepEqual([stored?.status, stored?.headRevision, stored?.producerHeadRevision], ["unavailable", 2, 2]);
    assert.deepEqual(semanticRows(databaseFile), before);

    gateway.reset([{ kind: "available", page: occurrenceSecondPage() }]);
    assert.equal((await metrics.get(version))?.kind, "available");
    assert.deepEqual(gateway.cursors, [2]);
    assert.equal((await occurrences.get("Instance_1"))?.status, "healthy");
  });
});

test("asks again after an engine that was away brings nothing new", async () => {
  await withProjections(async ({ executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    const gateway = new QueueGateway([
      { kind: "unavailable" },
      { kind: "available", page: { ...occurrenceFirstPage(), requestedAfterRevision: 2, batches: [] } },
    ]);
    const service = new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway });
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Unavailable);
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Available);
    assert.equal((await occurrences.get("Instance_1"))?.status, "healthy");
  });
});

test("reads a history longer than one reconciliation takes over several of them", async () => {
  await withProjections(async ({ executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());
    const gateway = new QueueGateway([
      { kind: "available", page: occurrenceFirstPage(3) },
      { kind: "available", page: occurrenceSecondPage() },
    ]);
    const service = new FlowNodeOccurrenceReconciliationService({
      publications: occurrences,
      gateway,
      maxPagesPerReconciliation: 1,
    });
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Unavailable);
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Available);
    assert.deepEqual(gateway.cursors, [0, 2]);
  });
});

/** Runs `body` over one registered instance and its two empty SQLite projections. */
async function withProjections(body: (context: Readonly<{
  databaseFile: string;
  executions: SqliteExecutionPublicationRepository;
  occurrences: SqliteFlowNodeOccurrenceRepository;
  registration: OperateProcessRegistration;
}>) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-retry-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    await instances.recordConfirmed({
      instance: occurrenceRegistration.instance,
      locator: occurrenceRegistration.locator,
    });
    const registration = await instances.getRegistration("Instance_1");
    assert.ok(registration);
    await body({ databaseFile, executions, occurrences, registration });
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
}

class QueueGateway {
  readonly cursors: number[] = [];
  #results: unknown[];

  constructor(results: readonly unknown[]) {
    this.#results = [...structuredClone(results)];
  }

  reset(results: readonly unknown[]): void {
    this.#results = [...structuredClone(results)];
    this.cursors.length = 0;
  }

  async observe(request: Readonly<{ afterRevision: number; limit?: number }>) {
    this.cursors.push(request.afterRevision);
    assert.equal(request.limit, 100);
    const result = this.#results.shift();
    if (result === undefined) throw new Error("unexpected gateway call");
    return result;
  }
}

function semanticRows(databaseFile: string): readonly unknown[] {
  const database = new DatabaseSync(databaseFile, { readOnly: true });
  try {
    return [
      database.prepare(`
        SELECT * FROM flow_node_occurrence_batches
        ORDER BY process_instance_id, from_revision
      `).all(),
      database.prepare(`
        SELECT * FROM flow_node_occurrences
        ORDER BY hosting_process_instance_id, start_revision, start_index
      `).all(),
    ];
  } finally {
    database.close();
  }
}
