import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import {
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
  ExecutionPublicationProjectionStatus,
  ExecutionPublicationReconciliationKind,
  ExecutionPublicationReconciliationService,
  SqliteExecutionPublicationRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationReconciliationServiceOptions } from "@bpmn-lean/platform-operate";
import type {
  ExecutionPublicationPage,
} from "@bpmn-lean/platform-contracts";
import {
  DiagnosedFailure,
  FailureDiagnosis,
  serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";

import {
  current,
  firstPage,
  headOnlyPage,
  headPageWithoutCurrent,
  identity,
  registration,
  secondPage,
} from "./execution-publication-fixture.ts";

test("a request reads no further page once its time is over, and the next one goes on from the retained head", async () => {
  let now = 0;
  await withService([{ kind: "available", page: firstPage(3) }, { kind: "available", page: secondPage() }], async ({ service, publications, calls, setBeforeObserve }) => {
    setBeforeObserve(async () => { now += 20_000; });
    assert.deepEqual(await service.reconcile("Instance_1"), { kind: ExecutionPublicationReconciliationKind.Unavailable });
    assert.equal(calls.length, 1);
    assert.equal((await publications.get("Instance_1"))?.headRevision, 2);
    // A reconciliation that begins late in its request reads one page all the same.
    const next = await service.reconcile("Instance_1", now - 60_000);
    assert.equal(next.kind, ExecutionPublicationReconciliationKind.Available);
    assert.deepEqual(calls.map((call) => (call as { afterRevision: number }).afterRevision), [0, 2]);
  }, { reconciliationMs: 20_000, now: () => now });
});

test("re-reads a head without committed state to its bound, then classifies unavailable", async () => {
  await withService(
    [
      { kind: "available", page: headPageWithoutCurrent(firstPage()) },
      { kind: "available", page: headOnlyPage(2, false) },
      { kind: "available", page: headOnlyPage(2, false) },
    ],
    async ({ service, publications, calls, retryAttempts }) => {
      assert.deepEqual(
        await service.reconcile("Instance_1"),
        { kind: ExecutionPublicationReconciliationKind.Unavailable },
      );
      assert.deepEqual(calls.map((call) => (call as { afterRevision: number }).afterRevision), [0, 2, 2]);
      assert.deepEqual(retryAttempts, [1, 2]);
      const retained = await publications.get("Instance_1");
      assert.equal(retained?.status, ExecutionPublicationProjectionStatus.Unavailable);
      assert.equal(retained?.headRevision, 2);
      assert.deepEqual(retained?.batches, firstPage().batches);
      assert.equal(await publications.page("Instance_1", { afterRevision: 0 }), null);
    },
  );
});

test("re-reads a moving head until its committed state arrives", async () => {
  await withService(
    [
      { kind: "available", page: headPageWithoutCurrent(firstPage()) },
      { kind: "available", page: headOnlyPage(2, true) },
    ],
    async ({ service, retryAttempts }) => {
      const result = await service.reconcile("Instance_1");
      assert.equal(result.kind, ExecutionPublicationReconciliationKind.Available);
      if (result.kind !== ExecutionPublicationReconciliationKind.Available) return;
      assert.deepEqual(result.projection.current, current(2));
      assert.deepEqual(retryAttempts, [1]);
    },
  );
});

test("classifies an engine integrity failure as a gap", async () => {
  for (const method of ["reconcile", "rebuild"] as const) {
    await withService(
      [{ kind: "integrityFailure" }],
      async ({ service, publications }) => {
        assert.equal((await service[method]("Instance_1")).kind, ExecutionPublicationReconciliationKind.Gap, method);
        assert.equal(
          (await publications.get("Instance_1"))?.status,
          ExecutionPublicationProjectionStatus.Gap,
          method,
        );
      },
    );
  }
});

test("keeps why nobody expected a result, and no cause for an engine that has no answer yet", async () => {
  const lost = new Error("engine connection lost");
  const refused = ExecutionPublicationReconciliationKind.Gap;
  const unavailable = ExecutionPublicationReconciliationKind.Unavailable;
  const cases: ReadonlyArray<readonly [result: unknown, kind: ExecutionPublicationReconciliationKind, expected: (cause: unknown) => boolean]> = [
    [lost, unavailable, (cause) => cause === lost],
    [{ kind: "available", page: { ...firstPage(), requestedAfterRevision: 1 } }, refused, (cause) => cause instanceof TypeError],
    [{ kind: "integrityFailure" }, refused, (cause) =>
      cause instanceof DiagnosedFailure && cause.diagnosis === FailureDiagnosis.ExecutionHistoryRefused &&
      cause.processInstanceId === "Instance_1"],
    [{ kind: "notFound" }, unavailable, (cause) => cause === undefined],
    [{ kind: "unavailable" }, unavailable, (cause) => cause === undefined],
  ];
  for (const method of ["reconcile", "rebuild"] as const) {
    for (const [answer, kind, expected] of cases) {
      await withService([answer], async ({ service }) => {
        const result = await service[method]("Instance_1");
        assert.equal(result.kind, kind);
        assert.ok(expected("cause" in result ? result.cause : undefined), `${method} ${JSON.stringify(answer)}`);
      });
    }
  }
});

test("continues from the committed boundary until a complete producer head is local", async () => {
  await withService(
    [
      { kind: "available", page: firstPage(3) },
      { kind: "available", page: secondPage() },
    ],
    async ({ service, calls }) => {
      const result = await service.reconcile("Instance_1");
      assert.equal(result.kind, ExecutionPublicationReconciliationKind.Available);
      assert.deepEqual(calls, [{
        locator: "opaque-private-locator",
        definition: firstPage().definition,
        processInstanceId: "Instance_1",
        afterRevision: 0,
        limit: 100,
      }, {
        locator: "opaque-private-locator",
        definition: firstPage().definition,
        processInstanceId: "Instance_1",
        afterRevision: 2,
        limit: 100,
      }]);
    },
  );
});

test("classifies a malformed suffix as gap and keeps its page atomic", async () => {
  const source = secondPage();
  const batch = source.batches[0]!;
  const forged = {
    ...source,
    batches: [{ ...batch, transitions: [{ ...batch.transitions[0]!, revision: 4 }] }],
  };
  await withService(
    [
      { kind: "available", page: firstPage(3) },
      { kind: "available", page: forged },
    ],
    async ({ service, publications, calls }) => {
      assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Gap);
      assert.equal(calls.length, 2);
      const retained = await publications.get("Instance_1");
      assert.equal(retained?.headRevision, 2);
      assert.equal(retained?.status, ExecutionPublicationProjectionStatus.Gap);
      assert.equal(await publications.page("Instance_1", { afterRevision: 0 }), null);
    },
  );
});

test("maps a missing confirmed producer to unavailable rather than public absence", async () => {
  await withService(
    [{ kind: "notFound" }],
    async ({ service, publications }) => {
      assert.deepEqual(
        await service.reconcile("Instance_1"),
        { kind: ExecutionPublicationReconciliationKind.Unavailable },
      );
      assert.equal(
        (await publications.get("Instance_1"))?.status,
        ExecutionPublicationProjectionStatus.Unavailable,
      );
      assert.deepEqual(
        await service.reconcile("unknown-instance"),
        { kind: ExecutionPublicationReconciliationKind.NotFound },
      );
    },
  );
});

test("rebuild ignores retained state and replaces it only after the authoritative head is complete", async () => {
  const stalePage = changedFirstPage("stale-command");
  await withService(
    [
      { kind: "available", page: firstPage(3) },
      { kind: "available", page: secondPage() },
    ],
    async ({
      service,
      publications,
      registered,
      calls,
      replaceCalls,
      setBeforeObserve,
    }) => {
      await publications.applyPage(registered, stalePage);
      const staleBytes = await retainedSemanticBytes(publications);
      setBeforeObserve(async () => {
        assert.equal(replaceCalls.length, 0);
        assert.deepEqual(await retainedSemanticBytes(publications), staleBytes);
      });

      const result = await service.rebuild("Instance_1");

      assert.equal(result.kind, ExecutionPublicationReconciliationKind.Available);
      assert.deepEqual(calls, [{
        locator: "opaque-private-locator",
        definition: firstPage().definition,
        processInstanceId: "Instance_1",
        afterRevision: 0,
        limit: 100,
      }, {
        locator: "opaque-private-locator",
        definition: firstPage().definition,
        processInstanceId: "Instance_1",
        afterRevision: 2,
        limit: 100,
      }]);
      assert.deepEqual(replaceCalls, [[firstPage(3), secondPage()]]);
      assert.notDeepEqual(await retainedSemanticBytes(publications), staleBytes);
      assert.deepEqual((await publications.get("Instance_1"))?.batches, [
        ...firstPage(3).batches,
        ...secondPage().batches,
      ]);
    },
  );
});

test("late rebuild failures classify the stale image without retaining partial pages", async () => {
  const malformed = {
    ...secondPage(),
    requestedAfterRevision: 1,
  } as unknown as ExecutionPublicationPage;
  const cases = [
    {
      name: "producer gap",
      result: { kind: "gap", retainedAfterRevision: 3, early: false },
      status: ExecutionPublicationProjectionStatus.Gap,
      reconciliation: ExecutionPublicationReconciliationKind.Gap,
    },
    {
      name: "malformed page",
      result: { kind: "available", page: malformed },
      status: ExecutionPublicationProjectionStatus.Gap,
      reconciliation: ExecutionPublicationReconciliationKind.Gap,
    },
    {
      name: "producer unavailable",
      result: { kind: "unavailable" },
      status: ExecutionPublicationProjectionStatus.Unavailable,
      reconciliation: ExecutionPublicationReconciliationKind.Unavailable,
    },
    {
      name: "engine integrity failure",
      result: { kind: "integrityFailure" },
      status: ExecutionPublicationProjectionStatus.Gap,
      reconciliation: ExecutionPublicationReconciliationKind.Gap,
    },
  ] as const;

  for (const scenario of cases) {
    await withService(
      [
        { kind: "available", page: firstPage(3) },
        scenario.result,
      ],
      async ({
        service,
        publications,
        registered,
        replaceCalls,
        retryAttempts,
        setBeforeObserve,
      }) => {
        await publications.applyPage(registered, changedFirstPage(scenario.name));
        const staleBytes = await retainedSemanticBytes(publications);
        setBeforeObserve(async () => {
          assert.equal(replaceCalls.length, 0, scenario.name);
          assert.deepEqual(await retainedSemanticBytes(publications), staleBytes, scenario.name);
        });

        assert.equal((await service.rebuild("Instance_1")).kind, scenario.reconciliation, scenario.name);
        assert.equal((await publications.get("Instance_1"))?.status, scenario.status);
        assert.deepEqual(await retainedSemanticBytes(publications), staleBytes, scenario.name);
        assert.deepEqual(replaceCalls, [], scenario.name);
        assert.deepEqual(retryAttempts, [], scenario.name);
      },
    );
  }
});

test("rebuild re-reads a head without committed state before replacing", async () => {
  await withService(
    [
      { kind: "available", page: headPageWithoutCurrent(firstPage()) },
      { kind: "available", page: headOnlyPage(2, true) },
    ],
    async ({ service, publications, replaceCalls, retryAttempts }) => {
      const result = await service.rebuild("Instance_1");
      assert.equal(result.kind, ExecutionPublicationReconciliationKind.Available);
      assert.deepEqual(replaceCalls, [[headPageWithoutCurrent(firstPage()), headOnlyPage(2, true)]]);
      assert.deepEqual(retryAttempts, [1]);
      assert.deepEqual((await publications.get("Instance_1"))?.current, current(2));
    },
  );
});

test("rebuild bounds a head without committed state and keeps retained state", async () => {
  await withService(
    [
      { kind: "available", page: headPageWithoutCurrent(firstPage()) },
      { kind: "available", page: headOnlyPage(2, false) },
      { kind: "available", page: headOnlyPage(2, false) },
    ],
    async ({
      service,
      publications,
      registered,
      calls,
      replaceCalls,
      retryAttempts,
    }) => {
      await publications.applyPage(registered, changedFirstPage("Flow_retained"));
      const staleBytes = await retainedSemanticBytes(publications);

      assert.deepEqual(
        await service.rebuild("Instance_1"),
        { kind: ExecutionPublicationReconciliationKind.Unavailable },
      );
      assert.deepEqual(calls.map((call) => (
        call as { afterRevision: number }
      ).afterRevision), [0, 2, 2]);
      assert.deepEqual(retryAttempts, [1, 2]);
      assert.deepEqual(replaceCalls, []);
      assert.equal(
        (await publications.get("Instance_1"))?.status,
        ExecutionPublicationProjectionStatus.Unavailable,
      );
      assert.deepEqual(await retainedSemanticBytes(publications), staleBytes);
    },
  );
});

const ended = { kind: "unavailable", stopped: "endedOutsideEngine" };

test("keeps the last state of an instance that was ended outside and can be read no more, until a page is answered", async () => {
  await withService(
    [
      { kind: "available", page: firstPage() },
      ended, { kind: "unavailable" }, { kind: "notFound" }, new Error("engine connection lost"),
      { kind: "available", page: headOnlyPage(2, true) },
    ],
    async ({ service, publications, calls }) => {
      assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Available);
      for (const answer of ["it was ended", "no answer", "deleted by Temporal", "a lost connection"]) {
        const result = await service.reconcile("Instance_1");
        if (result.kind !== ExecutionPublicationReconciliationKind.EndedOutside) return assert.fail(`${answer}: ${result.kind}`);
        assert.deepEqual([result.projection.headRevision, result.projection.current], [2, current(2)], answer);
        assert.equal((await publications.get("Instance_1"))?.status, ExecutionPublicationProjectionStatus.EndedOutside, answer);
        assert.equal(await publications.page("Instance_1", { afterRevision: 0 }), null, answer);
      }
      assert.equal(calls.length, 5, "it is asked for every time");
      assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Available);
      assert.equal((await publications.get("Instance_1"))?.status, ExecutionPublicationProjectionStatus.Healthy);
    },
  );
});

test("an instance that ended unread retains no state, and one that contradicted its history stays a gap", async () => {
  for (const method of ["reconcile", "rebuild"] as const) {
    await withService([ended, { kind: "integrityFailure" }, ended], async ({ service, publications }) => {
      const result = await service[method]("Instance_1");
      if (result.kind !== ExecutionPublicationReconciliationKind.EndedOutside) return assert.fail(result.kind);
      assert.deepEqual([result.projection.headRevision, result.projection.current], [0, null]);
      assert.equal((await service[method]("Instance_1")).kind, ExecutionPublicationReconciliationKind.Gap);
      assert.equal((await service[method]("Instance_1")).kind, ExecutionPublicationReconciliationKind.Unavailable);
      assert.equal((await publications.get("Instance_1"))?.status, ExecutionPublicationProjectionStatus.Gap);
    });
  }
});

test("an instance retained to its end stays so when it can be read no more", async () => {
  const stopped = { ...firstPage(), current: { ...current(2), stopped: "stoppedByEngine" as const } };
  await withService([{ kind: "available", page: stopped }, ended], async ({ service, publications }) => {
    await service.reconcile("Instance_1");
    await service.rebuild("Instance_1");
    const retained = await publications.get("Instance_1");
    assert.deepEqual([retained?.status, retained?.current?.stopped], [ExecutionPublicationProjectionStatus.Healthy, "stoppedByEngine"]);
  });
});

/** Runs one reading of the instance while the engine still works on the answer to an earlier one. */
function meanwhileOnce(
  { service, setBeforeObserve }: Readonly<{
    service: ExecutionPublicationReconciliationService;
    setBeforeObserve: (callback: () => Promise<void>) => void;
  }>,
): void {
  let first = true;
  setBeforeObserve(async () => {
    if (!first) return;
    first = false;
    assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Available);
  });
}

function askedFrom(calls: readonly unknown[]): readonly number[] {
  return calls.map((call) => (call as { afterRevision: number }).afterRevision);
}

const wholePage: ExecutionPublicationPage = {
  ...secondPage(), requestedAfterRevision: 0, batches: [...firstPage().batches, ...secondPage().batches],
};
const endedPage: ExecutionPublicationPage = {
  ...wholePage,
  current: { revision: 3, state: { ...current(3).state, status: "completed", openWaits: [] } } as ExecutionPublicationPage["current"],
};
const answersWithoutPage: ReadonlyArray<readonly [name: string, answer: unknown]> = [
  ["a lost connection", new Error("engine connection lost")],
  ["no instance", { kind: "notFound" }],
  ["no answer", { kind: "unavailable" }],
  ["ended outside", ended],
  ["a gap", { kind: "gap", retainedAfterRevision: 5, early: false }],
  ["another instance", { kind: "integrityFailure" }],
  ["a malformed page", { kind: "available", page: { ...firstPage(), requestedAfterRevision: 1 } }],
];

test("a late answer takes nothing from an instance that another reading has stored to its end", async () => {
  for (const [name, late] of [["an earlier page", { kind: "available", page: firstPage() }] as const, ...answersWithoutPage]) {
    await withService([{ kind: "available", page: endedPage }, late], async (context) => {
      const { service, publications, calls } = context;
      meanwhileOnce(context);
      const result = await service.reconcile("Instance_1");
      const retained = await publications.get("Instance_1");
      assert.deepEqual([result.kind, retained?.status, retained?.headRevision, retained?.current?.state.status],
        [ExecutionPublicationReconciliationKind.Available, ExecutionPublicationProjectionStatus.Healthy, 3, "completed"], name);
      assert.notEqual(await publications.export("Instance_1"), null, name);
      assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Available, name);
      assert.deepEqual(askedFrom(calls), [0, 0], `${name}: an engine that has deleted the instance is not needed`);
    });
  }
});

test("a late answer takes nothing from an instance that stopped at the revision it was asked from", async () => {
  const stopped = { ...headOnlyPage(2, true), current: { ...current(2), stopped: "stoppedByEngine" as const } };
  for (const [name, late] of answersWithoutPage) {
    await withService([{ kind: "available", page: stopped }, late], async (context) => {
      const { service, publications, registered, calls } = context;
      await publications.applyPage(registered, firstPage());
      meanwhileOnce(context);
      assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Available, name);
      const retained = await publications.get("Instance_1");
      assert.deepEqual([retained?.status, retained?.current?.stopped],
        [ExecutionPublicationProjectionStatus.Healthy, "stoppedByEngine"], name);
      assert.deepEqual(askedFrom(calls), [2, 2], name);
    });
  }
});

test("a late page of an instance that goes on is no contradiction", async () => {
  await withService([{ kind: "available", page: wholePage }, { kind: "available", page: firstPage() }], async (context) => {
    const { service, publications, calls } = context;
    meanwhileOnce(context);
    const result = await service.reconcile("Instance_1");
    if (result.kind !== ExecutionPublicationReconciliationKind.Available) return assert.fail(result.kind);
    assert.deepEqual([result.projection.headRevision, result.projection.current], [3, current(3)]);
    assert.deepEqual(await publications.get("Instance_1"), result.projection);
    assert.deepEqual(askedFrom(calls), [0, 0]);
  });
});

test("after a late answer without a page an instance that goes on is asked for again, from the head it has reached", async () => {
  for (const [name, late] of answersWithoutPage) {
    await withService(
      [{ kind: "available", page: wholePage }, late, { kind: "available", page: headOnlyPage(3, true) }],
      async (context) => {
        const { service, publications, calls } = context;
        meanwhileOnce(context);
        assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Available, name);
        assert.equal((await publications.get("Instance_1"))?.status, ExecutionPublicationProjectionStatus.Healthy, name);
        assert.deepEqual(askedFrom(calls), [0, 0, 3], name);
      },
    );
  }
});

test("after a late page that adds nothing to a marked history the engine is asked again from the retained head", async () => {
  const { Gap: gapMark, EndedOutside: endedMark, Healthy } = ExecutionPublicationProjectionStatus;
  const { Available, EndedOutside, Gap } = ExecutionPublicationReconciliationKind;
  for (const [mark, answer, kind, status] of [
    [gapMark, { kind: "integrityFailure" }, Gap, gapMark],
    [gapMark, { kind: "available", page: headOnlyPage(3, true) }, Available, Healthy],
    [endedMark, { kind: "notFound" }, EndedOutside, endedMark],
  ] as const) {
    await withService([{ kind: "available", page: firstPage() }, answer], async ({ service, publications, registered, calls, setBeforeObserve }) => {
      setBeforeObserve(async () => {
        if (calls.length > 1) return;
        await publications.applyPage(registered, wholePage);
        await publications.mark(registered, mark);
      });
      assert.equal((await service.reconcile("Instance_1")).kind, kind);
      assert.equal((await publications.get("Instance_1"))?.status, status);
      assert.deepEqual(askedFrom(calls), [0, 3]);
    });
  }
});

test("a late page that contradicts what is stored is refused, and marks a history that is not over", async () => {
  const { Gap, Healthy } = ExecutionPublicationProjectionStatus;
  for (const [stored, status] of [[wholePage, Gap], [endedPage, Healthy]] as const) {
    await withService(
      [{ kind: "available", page: stored }, { kind: "available", page: changedFirstPage("another-command") }],
      async (context) => {
        const { service, publications } = context;
        meanwhileOnce(context);
        const result = await service.reconcile("Instance_1");
        if (result.kind !== ExecutionPublicationReconciliationKind.Gap) return assert.fail(result.kind);
        assert.ok(result.cause instanceof Error);
        const retained = await publications.get("Instance_1");
        assert.deepEqual([retained?.status, retained?.batches], [status, wholePage.batches]);
      },
    );
  }
});

test("a finished history stored before its registration was closed closes it without asking", async () => {
  const { EndedOutside, Healthy } = ExecutionPublicationProjectionStatus;
  for (const [status, observations] of [[Healthy, ["closed"]], [EndedOutside, []]] as const) {
    const recorded: string[] = [];
    let asked = 0;
    const image = { ...[firstPage(3), endedPage].reduce(applyExecutionPublicationPage, createEmptyExecutionPublicationProjection(identity)), status };
    const service = new ExecutionPublicationReconciliationService({
      registrations: {
        getRegistration: async () => registration,
        recordObservation: async (_id: string, observation: string) => { recorded.push(observation); },
      } as never,
      publications: { get: async () => image, mark: async () => true, noteUnknown: async () => {} } as never,
      gateway: { observe: async () => { asked += 1; return { kind: "notFound" }; } },
    });
    await service.reconcile("Instance_1");
    assert.deepEqual([recorded, asked], [observations, observations.length === 0 ? 1 : 0], status);
  }
});

test("ends though another call moves the stored head before each of its answers", async () => {
  let headRevision = 0;
  const publications = {
    get: async () => ({ headRevision, producerHeadRevision: headRevision, status: "healthy", current: null }),
    mark: async (_registration: unknown, _status: string, from: number) => from === headRevision,
  };
  const cursors: number[] = [];
  const service = new ExecutionPublicationReconciliationService({
    registrations: { getRegistration: async () => registration } as never,
    publications: publications as never,
    gateway: { observe: async ({ afterRevision }) => {
      cursors.push(afterRevision);
      headRevision += 1;
      return [{ kind: "gap", retainedAfterRevision: 9, early: false }, { kind: "unavailable" }, { kind: "nonsense" }][afterRevision];
    } },
    maxPagesPerReconciliation: 3,
  });
  assert.equal((await service.reconcile("Instance_1")).kind, ExecutionPublicationReconciliationKind.Unavailable);
  assert.deepEqual(cursors, [0, 1, 2]);
});

async function withService(
  results: readonly unknown[],
  run: (context: Readonly<{
    service: ExecutionPublicationReconciliationService;
    publications: SqliteExecutionPublicationRepository;
    registered: NonNullable<Awaited<ReturnType<SqliteProcessInstanceRepository["getRegistration"]>>>;
    calls: unknown[];
    applyCalls: ExecutionPublicationPage[];
    replaceCalls: ExecutionPublicationPage[][];
    retryAttempts: number[];
    setBeforeObserve: (callback: () => Promise<void>) => void;
  }>) => Promise<void>,
  times: Pick<ExecutionPublicationReconciliationServiceOptions, "reconciliationMs" | "now"> = {},
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-execution-reconcile-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const publications = new SqliteExecutionPublicationRepository(databaseFile);
  const calls: unknown[] = [];
  const applyCalls: ExecutionPublicationPage[] = [];
  const replaceCalls: ExecutionPublicationPage[][] = [];
  const retryAttempts: number[] = [];
  let beforeObserve: (() => Promise<void>) | undefined;
  let index = 0;
  try {
    await instances.recordConfirmed({
      instance: registration.instance,
      locator: registration.locator,
    });
    const registered = await instances.getRegistration("Instance_1");
    assert.ok(registered);
    const service = new ExecutionPublicationReconciliationService({
      registrations: instances,
      publications: {
        get: (processInstanceId) => publications.get(processInstanceId),
        noteUnknown: (processInstanceId) => publications.noteUnknown(processInstanceId),
        applyPage: (value, page) => {
          applyCalls.push(structuredClone(page));
          return publications.applyPage(value, page);
        },
        replaceFromPages: (value, pages) => {
          replaceCalls.push([...structuredClone(pages)]);
          return publications.replaceFromPages(value, pages);
        },
        mark: (value, status, askedFrom) => publications.mark(value, status, askedFrom),
        page: (processInstanceId, request) => publications.page(processInstanceId, request),
        export: (processInstanceId) => publications.export(processInstanceId),
        headRevision: (processInstanceId) => publications.headRevision(processInstanceId),
      },
      gateway: {
        async observe(request) {
          calls.push(structuredClone(request));
          await beforeObserve?.();
          const result = results[index];
          index += 1;
          if (result === undefined) throw new Error("unexpected gateway call");
          if (result instanceof Error) throw result;
          return structuredClone(result);
        },
      },
      currentReadAttempts: 3,
      ...times,
      beforeCurrentReread: async (attempt) => {
        retryAttempts.push(attempt);
      },
    });
    await run({
      service,
      publications,
      registered,
      calls,
      applyCalls,
      replaceCalls,
      retryAttempts,
      setBeforeObserve(callback) {
        beforeObserve = callback;
      },
    });
  } finally {
    publications.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
}

function changedFirstPage(flow: string): ExecutionPublicationPage {
  const page = firstPage();
  const batch = page.batches[0]!;
  return {
    ...page,
    batches: [{
      ...batch,
      transitions: [batch.transitions[0]!, {
        ...batch.transitions[1]!,
        role: { kind: "arrive", flow },
      }],
    }],
  };
}

async function retainedSemanticBytes(
  publications: SqliteExecutionPublicationRepository,
): Promise<Uint8Array> {
  const retained = await publications.get("Instance_1");
  assert.ok(retained);
  return serializeCanonicalExecutionPublicationValue({
    identity: retained.identity,
    headRevision: retained.headRevision,
    producerHeadRevision: retained.producerHeadRevision,
    batches: retained.batches,
    current: retained.current,
  });
}
