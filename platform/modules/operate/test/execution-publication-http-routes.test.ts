import assert from "node:assert/strict";
import test from "node:test";

import {
  ExecutionPublicationCursorError,
  ExecutionPublicationHttpRoutes,
  ExecutionPublicationReconciliationKind,
} from "@bpmn-lean/platform-operate";
import {
  ExecutionPublicationUnavailableMessage,
  executionPublicationExportFormat,
  serializeCanonicalExecutionPublicationValue,
  serializeExecutionPublicationExport,
  LocalExecutionHistoryTooLongMessage,
  localExecutionRevisionLimit,
} from "@bpmn-lean/platform-contracts";
import type {
  ExecutionPublicationExport,
  InternalFailureReporter,
} from "@bpmn-lean/platform-contracts";
import {
  OperationsAuthorizationDecision,
  OperationsAuthorizationSurface,
} from "@bpmn-lean/platform-identity-policy";

import { firstPage } from "./execution-publication-fixture.ts";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import { PostgresqlProjectionReadKind } from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationReconciliationResult } from "@bpmn-lean/platform-operate";

test("serves the exact projected page and canonical export bytes", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });
  const pageResponse = await routes.handle(request(
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0&limit=1",
  ));
  assert.equal(pageResponse?.status, 200);
  assert.equal(pageResponse?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);
  assert.deepEqual(await pageResponse?.json(), { ...firstPage(), gaps: [] });

  const exportResponse = await routes.handle(request(
    "/api/v1/process-instances/Instance_1/execution/export",
  ));
  assert.equal(exportResponse?.status, 200);
  assert.equal(exportResponse?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);
  assert.equal(
    exportResponse?.headers.get("content-type"),
    "application/json; charset=utf-8",
  );
  assert.equal(
    exportResponse?.headers.get("content-disposition"),
    'attachment; filename="execution-Instance_1.json"',
  );
  // A reader of the answer can tell a file that did not arrive whole only by the length it was told.
  const toldLength = exportResponse?.headers.get("content-length");
  const exported = new Uint8Array(await exportResponse!.arrayBuffer());
  assert.equal(toldLength, String(exported.length));
  assert.deepEqual(
    exported,
    serializeExecutionPublicationExport(publicationExport(), {
      definition: firstPage().definition,
      processInstanceId: "Instance_1",
    }),
  );
  assert.deepEqual(calls.surfaces, [
    OperationsAuthorizationSurface.ExecutionHistory,
    OperationsAuthorizationSurface.ExecutionDiagram,
    OperationsAuthorizationSurface.ExecutionExport,
  ]);
  assert.deepEqual(calls.reconciliations, ["Instance_1", "Instance_1"]);
});

test("local mode shows no history beyond its measured length, and reads none that is already known to be longer", async () => {
  const limit = localExecutionRevisionLimit;
  for (const path of ["/execution?afterRevision=0", "/execution/export"]) {
    for (const [name, storedHeads, status, reads] of [
      ["longer before it is read", [limit + 1], 503, 0],
      ["longer once it is read on", [limit, limit + 1], 503, 1],
      ["as long as the limit", [limit, limit], 200, 1],
    ] as const) {
      const calls = counters();
      const response = await createRoutes({ calls, storedHeads: [...storedHeads] }).handle(request(`/api/v1/process-instances/Instance_1${path}`));
      assert.equal(response?.status, status, name);
      if (status === 503) assert.equal((await response!.json() as { error: { message: string } }).error.message, LocalExecutionHistoryTooLongMessage, name);
      assert.deepEqual([calls.reconciliations.length, calls.pages + calls.exports], [reads, status === 200 ? 1 : 0], name);
    }
  }
  assert.match(LocalExecutionHistoryTooLongMessage, /more than 16,000 revisions/u);
});

test("shared projected reads add freshness only to successful page and export responses", async () => {
  let projectedCalls = 0;
  const freshness = { observedAfterEpochMs: 8_388_001, nowEpochMs: 8_388_500, maxAgeMs: 5_000 };
  const routes = new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: ["operators"] }) },
    authorization: { decide: () => OperationsAuthorizationDecision.Permitted },
    projectedReads: {
      page: async () => {
        projectedCalls += 1;
        return {
          kind: PostgresqlProjectionReadKind.Available,
          read: { value: { ...firstPage(), gaps: [] }, freshness },
        };
      },
      export: async () => {
        projectedCalls += 1;
        const { batches: listed, ...envelope } = publicationExport();
        const batchBytes = listed.reduce((total, batch) => total + serializeCanonicalExecutionPublicationValue(batch).length, 0);
        return {
          kind: PostgresqlProjectionReadKind.Available,
          read: { value: { envelope, batchCount: listed.length, batchBytes }, freshness },
        };
      },
      exportPortion: async () => ({
        kind: PostgresqlProjectionReadKind.Available,
        portion: publicationExport().batches.map((batch) => ({ batch, text: new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(batch)) })),
      }),
    },
    reportInternalFailure: unexpectedInternalFailure,
  });
  for (const path of [
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0&limit=1",
    "/api/v1/process-instances/Instance_1/execution/export",
  ]) {
    const response = await routes.handle(request(path));
    assert.equal(response?.status, 200);
    assert.equal(response?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), "8388001");
    assert.equal(response?.headers.get("Bpmn-Projection-Now-Epoch-Ms"), "8388500");
    assert.equal(response?.headers.get("Bpmn-Projection-Max-Age-Ms"), "5000");
  }
  assert.equal(projectedCalls, 2);

  const unavailable = new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: ["operators"] }) },
    authorization: { decide: () => OperationsAuthorizationDecision.Permitted },
    projectedReads: {
      page: async (id) => ({ kind: PostgresqlProjectionReadKind.Unavailable, ...(id === "Instance_1" ? {} : { why: "It is too old." }) }),
      export: async () => ({ kind: PostgresqlProjectionReadKind.NotFound }),
      exportPortion: async () => assert.fail("nothing of an unknown instance is read"),
    },
    reportInternalFailure: unexpectedInternalFailure,
  });
  const unavailableResponse = await unavailable.handle(request(
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0",
  ));
  const missingResponse = await unavailable.handle(request(
    "/api/v1/process-instances/Instance_1/execution/export",
  ));
  assert.equal(unavailableResponse?.status, 503);
  const messageOf = async (response: Response | null) => (await response!.json() as { error: { message: string } }).error.message;
  assert.equal(await messageOf(await unavailable.handle(request("/api/v1/process-instances/Instance_1/execution?afterRevision=0"))), ExecutionPublicationUnavailableMessage);
  assert.equal(await messageOf(await unavailable.handle(request("/api/v1/process-instances/Instance_2/execution?afterRevision=0"))), "It is too old.");
  assert.equal(missingResponse?.status, 404);
  for (const response of [unavailableResponse, missingResponse]) {
    assert.equal(response?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);
    assert.equal(response?.headers.get("Bpmn-Projection-Max-Age-Ms"), null);
  }
});

test("reports the caught error, route, method and pathname without the query for each unexpected failure", async () => {
  const failure = new Error("private store failure");
  const page = "/api/v1/process-instances/Instance_1/execution";
  const cases = [
    { path: `${page}?afterRevision=0&limit=1`, expected: page, options: { reconciliationFailure: failure } },
    { path: `${page}/export`, expected: `${page}/export`, options: { reconciliationFailure: failure } },
    { path: `${page}?afterRevision=0`, expected: page, options: { actorFailure: failure } },
  ] as const;

  for (const { path, expected, options } of cases) {
    const recorded = recordingInternalFailures();
    const routes = createRoutes({
      calls: counters(),
      reportInternalFailure: recorded.reporter,
      ...options,
    });

    const response = await routes.handle(request(path));

    assert.equal(response?.status, 500);
    await assertError(
      response,
      "internalFailure",
      "The execution publication request could not be completed.",
    );
    assert.deepEqual(recorded.reports, [{
      route: "ExecutionPublicationHttpRoutes",
      method: "GET",
      path: expected,
      error: failure,
    }]);
  }
});

test("answers only a cursor no batch starts at as an invalid request, not any other range failure", async () => {
  const path = "/api/v1/process-instances/Instance_1/execution?afterRevision=9";
  const cursor = createRoutes({ calls: counters(), pageFailure: new ExecutionPublicationCursorError() });
  assert.equal((await cursor.handle(request(path)))?.status, 400);

  const failure = new RangeError("stored revision must be a nonnegative safe integer");
  for (const options of [{ pageFailure: failure }, { reconciliationFailure: failure }]) {
    const recorded = recordingInternalFailures();
    const routes = createRoutes({ calls: counters(), reportInternalFailure: recorded.reporter, ...options });
    assert.equal((await routes.handle(request(path)))?.status, 500);
    assert.deepEqual(recorded.reports.map(({ error }) => error), [failure]);
  }
});

test("authorizes before reconciliation or any projected repository read", async () => {
  const calls = counters();
  const routes = createRoutes({ calls, permitted: false });
  for (const path of [
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0",
    "/api/v1/process-instances/Instance_1/execution/export",
  ]) {
    const response = await routes.handle(request(path));
    assert.equal(response?.status, 403);
    await assertError(
      response,
      "forbidden",
      "The requested execution publication is forbidden.",
    );
  }
  assert.deepEqual(calls.reconciliations, []);
  assert.equal(calls.pages, 0);
  assert.equal(calls.exports, 0);
});

test("returns one private 503 body for unavailable and gap", async () => {
  for (const kind of [
    ExecutionPublicationReconciliationKind.Unavailable,
    ExecutionPublicationReconciliationKind.EndedOutside,
    ExecutionPublicationReconciliationKind.Gap,
  ] as const) {
    const calls = counters();
    const routes = createRoutes({ calls, reconciliationKind: kind });
    const response = await routes.handle(request(
      "/api/v1/process-instances/Instance_1/execution?afterRevision=2",
    ));
    assert.equal(response?.status, 503);
    const body: unknown = await response?.json();
    assert.deepEqual(body, {
      error: {
        code: "executionPublicationUnavailable",
        message: ExecutionPublicationUnavailableMessage,
      },
    });
    assert.equal(calls.pages, 0);
    assert.equal(JSON.stringify(body).includes("revision"), false);
    assert.equal(JSON.stringify(body).includes("locator"), false);
  }
});

test("reports why the reconciliation is unavailable or refused where it says so", async () => {
  const cause = new Error("engine connection lost");
  for (const kind of [
    ExecutionPublicationReconciliationKind.Unavailable,
    ExecutionPublicationReconciliationKind.Gap,
  ] as const) {
    const recorded = recordingInternalFailures();
    const routes = createRoutes({
      calls: counters(), reconciliationKind: kind, reconciliationCause: cause, reportInternalFailure: recorded.reporter,
    });
    const response = await routes.handle(request("/api/v1/process-instances/Instance_1/execution/export"));
    assert.equal(response?.status, 503);
    assert.deepEqual(recorded.reports.map(({ error }) => error), [cause]);
  }
});

test("distinguishes an unknown confirmed instance only after authorization", async () => {
  const calls = counters();
  const routes = createRoutes({
    calls,
    reconciliationKind: ExecutionPublicationReconciliationKind.NotFound,
  });
  const response = await routes.handle(request(
    "/api/v1/process-instances/unknown/execution?afterRevision=0",
  ));
  assert.equal(response?.status, 404);
  await assertError(response, "notFound", "The Process instance was not found.");
  assert.deepEqual(calls.reconciliations, ["unknown"]);
});

test("rejects malformed transport and methods before protected access", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });
  const malformed = await routes.handle(request(
    "/api/v1/process-instances/Instance_1/execution?limit=1&afterRevision=0",
  ));
  assert.equal(malformed?.status, 400);

  const method = await routes.handle(request(
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0",
    { method: "POST" },
  ));
  assert.equal(method?.status, 405);
  assert.equal(method?.headers.get("allow"), "GET");

  const body = await routes.handle(request(
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0",
    {
      method: "GET",
      headers: { "content-type": "application/json" },
    },
  ));
  assert.equal(body?.status, 400);
  const transferEncoded = await routes.handle(request(
    "/api/v1/process-instances/Instance_1/execution?afterRevision=0",
    { headers: { "transfer-encoding": "chunked" } },
  ));
  assert.equal(transferEncoded?.status, 400);
  assert.deepEqual(calls.reconciliations, []);
});

function createRoutes(options: Readonly<{
  calls: ReturnType<typeof counters>;
  permitted?: boolean;
  reconciliationKind?: Exclude<
    ExecutionPublicationReconciliationKind,
    typeof ExecutionPublicationReconciliationKind.Available
  >;
  reconciliationCause?: Error;
  reconciliationFailure?: Error;
  pageFailure?: Error;
  actorFailure?: Error;
  reportInternalFailure?: InternalFailureReporter;
  /** The stored heads, in the order in which they are asked for. */
  storedHeads?: number[];
}>) {
  return new ExecutionPublicationHttpRoutes({
    actors: {
      resolveActor: () => {
        if (options.actorFailure !== undefined) throw options.actorFailure;
        return { id: "operator-1", groups: ["operators"] };
      },
    },
    authorization: {
      decide: (_actor, surface) => {
        options.calls.surfaces.push(surface);
        return options.permitted === false
          ? OperationsAuthorizationDecision.Forbidden
          : OperationsAuthorizationDecision.Permitted;
      },
    },
    reconciliation: {
      reconcile: async (processInstanceId) => {
        options.calls.reconciliations.push(processInstanceId);
        if (options.reconciliationFailure !== undefined) throw options.reconciliationFailure;
        return options.reconciliationKind === undefined
          ? {
              kind: ExecutionPublicationReconciliationKind.Available,
              projection: {},
            } as never
          : { kind: options.reconciliationKind, ...(options.reconciliationCause === undefined ? {} : { cause: options.reconciliationCause }) } as ExecutionPublicationReconciliationResult;
      },
    },
    publications: {
      headRevision: async () => options.storedHeads?.shift() ?? 2,
      page: async () => {
        options.calls.pages += 1;
        if (options.pageFailure !== undefined) throw options.pageFailure;
        return { ...firstPage(), gaps: [] };
      },
      export: async () => {
        options.calls.exports += 1;
        return publicationExport();
      },
    },
    reportInternalFailure: options.reportInternalFailure ?? unexpectedInternalFailure,
  });
}

function publicationExport(): ExecutionPublicationExport {
  const page = firstPage();
  const batch = page.batches[0]!;
  return {
    format: executionPublicationExportFormat,
    definition: page.definition,
    processInstanceId: page.processInstanceId,
    headRevision: page.headRevision,
    batches: [batch],
    gaps: [],
    current: page.current!,
  };
}

function counters() {
  return {
    surfaces: [] as OperationsAuthorizationSurface[],
    reconciliations: [] as string[],
    pages: 0,
    exports: 0,
  };
}

function request(path: string, init?: RequestInit): Request {
  return new Request(`http://platform.test${path}`, init);
}

async function assertError(
  response: Response | null | undefined,
  code: string,
  message: string,
): Promise<void> {
  assert.deepEqual(await response?.json(), { error: { code, message } });
}
