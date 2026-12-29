import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  ExecutionPublicationReconciliationKind,
  FlowNodeMetricsAggregationService,
  FlowNodeOccurrenceAuthorityNotReadyError,
  FlowNodeOccurrenceIntegrityError,
  FlowNodeOccurrenceProjectionStatus,
  FlowNodeOccurrenceReconciliationKind,
  FlowNodeOccurrenceReconciliationService,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { DiagnosedFailure, FailureDiagnosis, ProcessStop } from "@bpmn-lean/platform-contracts";
import type { FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import type {
  FlowNodeOccurrenceReconciliationResult,
  OperateProcessRegistration,
} from "@bpmn-lean/platform-operate";

import { current, firstPage, headOnlyPage, headPageWithoutCurrent, secondPage } from "./execution-publication-fixture.ts";
import {
  occurrenceFirstPage,
  occurrenceRegistration,
  occurrenceSecondPage,
  occurrenceSecondPageWithoutLifecycle,
  taskOccurrence,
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
    async mark(_registration: unknown, status: string) {
      this.markCalls.push(status);
      return true;
    },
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

test("keeps why nobody expected a result, and no cause for an engine that has no answer yet", async () => {
  const lost = new Error("engine connection lost");
  const contradiction = new FlowNodeOccurrenceIntegrityError("contradiction");
  const refused = (cause: unknown) => cause instanceof DiagnosedFailure &&
    cause.diagnosis === FailureDiagnosis.StepHistoryRefused && cause.processInstanceId === "Instance_1";
  const none = (cause: unknown) => cause === undefined;
  const page = { kind: "available", page: occurrenceFirstPage() };
  const nothingStored = async (): Promise<never> => { throw new Error("nothing may be stored"); };
  const cases: ReadonlyArray<readonly [what: string, answer: unknown, store: () => Promise<never>, kind: FlowNodeOccurrenceReconciliationKind, expected: (cause: unknown) => boolean]> = [
    ["a lost connection", lost, nothingStored, Unavailable, (cause) => cause === lost],
    ["a malformed page", { kind: "available", page: { ...occurrenceFirstPage(), requestedAfterRevision: 1 } }, nothingStored, Gap, (cause) => cause instanceof TypeError],
    ["the engine's integrity failure", { kind: "integrityFailure" }, nothingStored, Gap, refused],
    ["a page that contradicts the store", page, async () => { throw contradiction; }, Gap, (cause) => cause === contradiction],
    ["an execution that is not that far", page, async () => { throw new FlowNodeOccurrenceAuthorityNotReadyError(); }, Unavailable, none],
    ["an unknown instance", { kind: "notFound" }, nothingStored, Unavailable, none],
    ["a silent engine", { kind: "unavailable" }, nothingStored, Unavailable, none],
  ];
  for (const method of ["reconcile", "rebuild"] as const) {
    for (const [what, answer, store, kind, expected] of cases) {
      const service = new FlowNodeOccurrenceReconciliationService({
        publications: { get: async () => null, applyPage: store, replaceFromPages: store, mark: async () => true } as never,
        gateway: { observe: async () => { if (answer instanceof Error) throw answer; return answer; } } as never,
      });
      const result = await service[method](occurrenceRegistration);
      assert.equal(result.kind, kind, `${method}, ${what}`);
      assert.ok(expected("cause" in result ? result.cause : undefined), `${method}, ${what}`);
    }
  }
  const retained = new FlowNodeOccurrenceReconciliationService({
    publications: { get: async () => ({ status: FlowNodeOccurrenceProjectionStatus.Gap, headRevision: 2 }) } as never,
    gateway: { observe: nothingStored } as never,
  });
  const result = await retained.reconcile(occurrenceRegistration);
  assert.ok(result.kind === Gap && refused(result.cause), "a retained gap");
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

const noTotals = { instances: 0, stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, withGap: 0, released: 0, steps: [] } as const;

test("asks the engine again after it was away, from the head it had stored, and the metrics recover with it", async () => {
  await withProjections(async ({ databaseFile, executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    await executions.applyPage(registration, secondPage());
    const gateway = new QueueGateway([{ kind: "unavailable" }]);
    const definition = occurrenceRegistration.instance.definition;
    const metrics = new FlowNodeMetricsAggregationService({
      definitions: { get: async () => definition },
      statistics: { cut: async () => ({ totals: noTotals, open: [registration] }) },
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

/** The task of `occurrenceSecondPage` ended otherwise: aligned with the execution, and not what another page said of it. */
function contradictingSecondPage(): FlowNodeOccurrencePage {
  const page = occurrenceSecondPage();
  const [batch] = page.batches;
  const [transition] = batch!.transitions;
  return { ...page, batches: [{ ...batch!, transitions: [{ ...transition!, ended: [{ occurrence: taskOccurrence, terminal: "cancelled" }] }] }] };
}

/** The start event of `occurrenceFirstPage` ended otherwise. */
function contradictingFirstPage(): FlowNodeOccurrencePage {
  const page = occurrenceFirstPage(3);
  return { ...page, batches: page.batches.map((batch) => ({
    ...batch,
    transitions: batch.transitions.map((transition) => ({
      ...transition,
      ended: transition.ended.map((ended) => ({ ...ended, terminal: "cancelled" as const })),
    })),
  })) };
}

const { Available, Gap, Lost, Unavailable } = FlowNodeOccurrenceReconciliationKind;
const available = (page: FlowNodeOccurrencePage) => ({ kind: "available", page });
const atHead = available({ ...occurrenceSecondPage(), requestedAfterRevision: 3, batches: [] });

/** The answers of two calls at once; the slow one's first answer arrives only when the quick one is through. */
const overtakings: readonly Readonly<{
  what: string;
  /** Whether the first two revisions are stored before either call begins. */
  begun: boolean;
  slow: readonly unknown[];
  quick: readonly unknown[];
  come: Readonly<{ slow: FlowNodeOccurrenceReconciliationKind; quick: FlowNodeOccurrenceReconciliationKind }>;
  cursors: readonly number[];
  stored: string;
}>[] = [
  { what: "a page the other call has passed is only late", begun: false,
    slow: [available(occurrenceFirstPage(3))], quick: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())],
    come: { slow: Available, quick: Available }, cursors: [0], stored: "healthy" },
  { what: "a page the other call has passed in part goes on from the stored head", begun: false,
    slow: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())], quick: [available(occurrenceFirstPage(3)), { kind: "unavailable" }],
    come: { slow: Available, quick: Unavailable }, cursors: [0, 2], stored: "healthy" },
  { what: "the engine's own gap is asked again from the stored head", begun: false,
    slow: [{ kind: "gap", retainedAfterRevision: 2, early: false }, atHead], quick: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())],
    come: { slow: Available, quick: Available }, cursors: [0, 3], stored: "healthy" },
  { what: "an integrity failure is asked again and stands when the engine repeats it", begun: false,
    slow: [{ kind: "integrityFailure" }, { kind: "integrityFailure" }], quick: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())],
    come: { slow: Gap, quick: Available }, cursors: [0, 3], stored: "gap" },
  { what: "an answer that does not decode is asked again from the stored head", begun: false,
    slow: [{ kind: "nonsense" }, atHead], quick: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())],
    come: { slow: Available, quick: Available }, cursors: [0, 3], stored: "healthy" },
  { what: "a passing failure does not mark what the other call completed", begun: false,
    slow: [{ kind: "unavailable" }], quick: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())],
    come: { slow: Unavailable, quick: Available }, cursors: [0], stored: "healthy" },
  { what: "a late page that ends before the stored head and contradicts it is a gap", begun: false,
    slow: [available(contradictingFirstPage())], quick: [available(occurrenceFirstPage(3)), available(occurrenceSecondPage())],
    come: { slow: Gap, quick: Available }, cursors: [0], stored: "gap" },
  { what: "a late page that contradicts the stored one is a gap", begun: true,
    slow: [available(contradictingSecondPage())], quick: [available(occurrenceSecondPage())],
    come: { slow: Gap, quick: Available }, cursors: [2], stored: "gap" },
  { what: "a gap the other call found is not covered by a page that fits", begun: true,
    slow: [available(occurrenceSecondPage())], quick: [{ kind: "gap", retainedAfterRevision: 3, early: false }],
    come: { slow: Lost, quick: Lost }, cursors: [2], stored: "lost" },
  { what: "a gap the other call found is not covered by a passing failure", begun: true,
    slow: [{ kind: "unavailable" }], quick: [{ kind: "gap", retainedAfterRevision: 3, early: false }],
    come: { slow: Lost, quick: Lost }, cursors: [2], stored: "lost" },
];
for (const { what, begun, slow, quick, come, cursors, stored } of overtakings) {
  for (const slowBegins of [true, false]) {
    test(`two calls at once, the slow one begun ${slowBegins ? "first" : "second"}: ${what}`, async () => {
      await withProjections(async ({ executions, occurrences, registration }) => {
        if (begun) {
          await executions.applyPage(registration, firstPage());
          await occurrences.applyPage(registration, occurrenceFirstPage());
          await executions.applyPage(registration, secondPage());
        } else {
          await executions.applyPage(registration, firstPage(3));
          await executions.applyPage(registration, secondPage());
        }
        const { promise: quickThrough, resolve: release } = Promise.withResolvers<void>();
        const { promise: slowAsked, resolve: asked } = Promise.withResolvers<void>();
        const slowAnswers = new QueueGateway(slow);
        const slowGateway = { observe: async (request: Parameters<QueueGateway["observe"]>[0]) => {
          const answer = await slowAnswers.observe(request);
          asked();
          await quickThrough;
          return answer;
        } };
        const quickAnswers = new QueueGateway(quick);
        const quickGateway = { observe: async (request: Parameters<QueueGateway["observe"]>[0]) => {
          const answer = await quickAnswers.observe(request);
          await slowAsked;
          return answer;
        } };
        const calls = {
          slow: () => new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway: slowGateway }).reconcile(registration),
          quick: () => new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway: quickGateway }).reconcile(registration).finally(release),
        };
        const [first, second] = slowBegins ? [calls.slow(), calls.quick()] : [calls.quick(), calls.slow()];
        const [slowCame, quickCame] = slowBegins ? [await first, await second] : [await second, await first];
        assert.deepEqual({ slow: slowCame.kind, quick: quickCame.kind }, come);
        assert.deepEqual(slowAnswers.cursors, cursors);
        assert.equal((await occurrences.get("Instance_1"))?.status, stored);
      });
    });
  }
}

test("a late answer takes nothing from the whole occurrences of an instance that stopped at the revision it was asked from", async () => {
  const lateAnswers: ReadonlyArray<readonly [name: string, answer: unknown]> = [
    ["a lost connection", new Error("engine connection lost")],
    ["no instance", { kind: "notFound" }],
    ["no answer", { kind: "unavailable" }],
    ["ended outside", { kind: "unavailable", stopped: "endedOutsideEngine" }],
    ["a gap", { kind: "gap", retainedAfterRevision: 3, early: false }],
    ["another instance", { kind: "integrityFailure" }],
    ["nonsense", { kind: "nonsense" }],
  ];
  for (const [name, late] of lateAnswers) {
    await withProjections(async ({ executions, occurrences, registration }) => {
      await executions.applyPage(registration, firstPage());
      const whole = await occurrences.applyPage(registration, occurrenceFirstPage());
      let asked = 0;
      const service = new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway: { observe: async () => {
        asked += 1;
        await executions.applyPage(registration, { ...headOnlyPage(2, true), current: { ...current(2), stopped: ProcessStop.StoppedByEngine } });
        if (late instanceof Error) throw late;
        return late;
      } } });
      assert.deepEqual(await service.reconcile(registration), { kind: Available, projection: whole }, name);
      assert.deepEqual(await occurrences.get("Instance_1"), whole, name);
      assert.deepEqual(await service.reconcile(registration, 2), { kind: Available, projection: whole }, name);
      assert.equal(asked, 1, `${name}: an engine that has deleted the instance is not needed`);
    });
  }
});

test("a late page that contradicts the whole occurrences of an instance that is over is refused and marks nothing", async () => {
  await withProjections(async ({ executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, { ...secondPage(), current: { ...current(3), stopped: ProcessStop.StoppedByEngine } });
    const service = new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway: { observe: async () => {
      await occurrences.applyPage(registration, occurrenceFirstPage(3));
      await occurrences.applyPage(registration, occurrenceSecondPage());
      return available(contradictingFirstPage());
    } } });
    const result = await service.reconcile(registration);
    if (result.kind !== Gap) return assert.fail(result.kind);
    assert.ok(result.cause instanceof FlowNodeOccurrenceIntegrityError);
    assert.equal((await occurrences.get("Instance_1"))?.status, "healthy");
  });
});

test("whole occurrences marked unavailable before the instance was known to be over are answered without asking, and a gap is not", async () => {
  await withProjections(async ({ databaseFile, executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    const gateway = new QueueGateway([{ kind: "unavailable" }, { kind: "gap", retainedAfterRevision: 3, early: false }]);
    const service = new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway });
    assert.equal((await service.reconcile(registration)).kind, Unavailable);
    await executions.applyPage(registration, { ...headOnlyPage(2, true), current: { ...current(2), stopped: ProcessStop.StoppedByEngine } });
    const known = await service.reconcile(registration, 2);
    if (known.kind !== Available) return assert.fail(known.kind);
    assert.equal(known.projection.occurrences.length, 2);
    assert.deepEqual(gateway.cursors, [2]);

    assert.equal((await service.reconcile(registration)).kind, Available, "a gap told now says nothing against them");
    assert.deepEqual(gateway.cursors, [2, 2]);
    assert.equal((await occurrences.get("Instance_1"))?.status, "unavailable");
    const database = new DatabaseSync(databaseFile);
    database.exec("UPDATE flow_node_occurrence_publications SET status = 'gap'");
    database.close();
    assert.equal((await service.reconcile(registration, 2)).kind, Gap);
    assert.deepEqual(gateway.cursors, [2, 2]);
  });
});

test("after a late page that adds nothing to the steps of an instance that was ended outside it is asked for again", async () => {
  await withProjections(async ({ executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());
    const cursors: number[] = [];
    const service = new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway: { observe: async ({ afterRevision }) => {
      cursors.push(afterRevision);
      if (cursors.length > 1) return { kind: "notFound" };
      await occurrences.applyPage(registration, occurrenceFirstPage(3));
      await occurrences.applyPage(registration, occurrenceSecondPage());
      await occurrences.mark(registration, FlowNodeOccurrenceProjectionStatus.EndedOutside);
      return available(occurrenceFirstPage(3));
    } } });
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.EndedOutside);
    assert.equal((await occurrences.get("Instance_1"))?.status, "endedOutside");
    assert.deepEqual(cursors, [0, 3]);
  });
});

test("a rebuild that finds the engine away leaves a gap a gap", async () => {
  await withProjections(async ({ executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    await occurrences.mark(registration, FlowNodeOccurrenceProjectionStatus.Gap);
    const service = new FlowNodeOccurrenceReconciliationService({
      publications: occurrences,
      gateway: new QueueGateway([{ kind: "unavailable" }]),
    });
    assert.equal((await service.rebuild(registration)).kind, Unavailable);
    assert.equal((await occurrences.get("Instance_1"))?.status, "gap");
  });
});

test("ends though another call moves the stored head before each of its answers", async () => {
  let headRevision = 0;
  const publications = {
    get: async () => ({ headRevision, status: "healthy" }),
    applyPage: async () => { throw new Error("must not apply"); },
    replaceFromPages: async () => { throw new Error("must not replace"); },
    mark: async (_registration: unknown, _status: string, askedFrom: number) => askedFrom === headRevision,
  };
  const cursors: number[] = [];
  const gateway = { observe: async ({ afterRevision }: Readonly<{ afterRevision: number }>) => {
    cursors.push(afterRevision);
    headRevision += 1;
    return { kind: "gap", retainedAfterRevision: headRevision, early: false };
  } };
  const service = new FlowNodeOccurrenceReconciliationService({
    publications: publications as never,
    gateway,
    maxPagesPerReconciliation: 3,
  });
  assert.equal((await service.reconcile(occurrenceRegistration)).kind, Unavailable);
  assert.deepEqual(cursors, [0, 1, 2]);
});

test("keeps the steps of an instance that was ended outside and can be read no more, until a page is answered", async () => {
  await withProjections(async ({ executions, occurrences, registration }) => {
    await executions.applyPage(registration, firstPage());
    const ended = { kind: "unavailable", stopped: "endedOutsideEngine" };
    const gateway = new QueueGateway([{ kind: "available", page: occurrenceFirstPage() }, ended, { kind: "unavailable" }, { kind: "notFound" }]);
    const service = new FlowNodeOccurrenceReconciliationService({ publications: occurrences, gateway });
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Available);
    for (const answer of ["it was ended", "no answer", "deleted by Temporal"]) {
      const result = await service.reconcile(registration);
      if (result.kind !== FlowNodeOccurrenceReconciliationKind.EndedOutside) return assert.fail(`${answer}: ${result.kind}`);
      assert.equal(result.projection.occurrences.length, 2, answer);
      assert.deepEqual(await service.retained("Instance_1"), result.projection, answer);
    }
    await executions.applyPage(registration, secondPage());
    gateway.reset([{ kind: "available", page: occurrenceSecondPage() }]);
    assert.equal((await service.reconcile(registration)).kind, FlowNodeOccurrenceReconciliationKind.Available);
    await occurrences.mark(registration, FlowNodeOccurrenceProjectionStatus.Gap);
    assert.equal(await occurrences.mark(registration, FlowNodeOccurrenceProjectionStatus.EndedOutside), false, "it settles no contradiction");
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
