import assert from "node:assert/strict";
import { test } from "node:test";
import type { FlowNodeMetricsResult } from "@bpmn-lean/platform-contracts";

import {
  FlowNodeMetricsHttpRoutes,
} from "@bpmn-lean/platform-operate";
import {
  OperationsAuthorizationDecision,
} from "@bpmn-lean/platform-identity-policy";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";

const route = "http://platform.example/api/v1/definitions/Process_1/versions/7/flow-node-metrics";

test("denies before definition, membership, reconciliation, or gateway work", async () => {
  let protectedCalls = 0;
  const routes = new FlowNodeMetricsHttpRoutes({
    actors: { resolveActor: () => ({ id: "reviewer", groups: ["reviewers"] }) },
    authorization: { decide: () => OperationsAuthorizationDecision.Forbidden },
    aggregation: {
      get: async () => {
        protectedCalls += 1;
        throw new Error("must not be called");
      },
    },
    reportInternalFailure: unexpectedInternalFailure,
  });
  const response = await routes.handle(new Request(route));
  assert.equal(response?.status, 403);
  assert.equal(protectedCalls, 0);
  assert.deepEqual(await response?.json(), {
    error: {
      code: "forbidden",
      message: "The requested flow-node metrics are forbidden.",
    },
  });
});

test("maps every unavailable aggregate to one privacy-preserving 503", async () => {
  const routes = permittedRoutes(async () => ({
    kind: "unavailable",
    reason: "flowNodeMetricsUnavailable",
  }));
  const response = await routes.handle(new Request(route));
  assert.equal(response?.status, 503);
  const body = await response?.text();
  assert.equal(body, JSON.stringify({
    error: {
      code: "flowNodeMetricsUnavailable",
      message: "Flow-node metrics are unavailable.",
    },
  }));
  assert.doesNotMatch(body ?? "", /instance|locator|workflow|101|member/u);
});

test("serves available exact-version metrics and maps absence to 404", async () => {
  const definition = {
    processId: "Process_1",
    version: 7,
    source: {
      kind: "bpmnSource" as const,
      id: "process.bpmn",
      sha256: "a".repeat(64),
      byteLength: 42,
      declaredEncoding: null,
      decodedAs: "UTF-8" as const,
    },
    semanticProfile: "profile",
    startCapabilities: { messageStarts: [], timerStarts: [] },
    sourceOverlay: null,
  };
  const result = {
    kind: "available" as const,
    snapshot: {
      definition,
      population: { processInstances: 0, label: "allRetainedEvidence" as const, stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 },
      flowNodes: [],
    },
  };
  const available = await permittedRoutes(async () => result).handle(new Request(route));
  assert.equal(available?.status, 200);
  assert.equal(available?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);
  assert.deepEqual(await available?.json(), result);

  const missing = await permittedRoutes(async () => null).handle(new Request(route));
  assert.equal(missing?.status, 404);
});

test("adds shared freshness only to successful metrics responses", async () => {
  const definition = {
    processId: "Process_1",
    version: 7,
    source: {
      kind: "bpmnSource" as const,
      id: "process.bpmn",
      sha256: "a".repeat(64),
      byteLength: 42,
      declaredEncoding: null,
      decodedAs: "UTF-8" as const,
    },
    semanticProfile: "profile",
    startCapabilities: { messageStarts: [], timerStarts: [] },
    sourceOverlay: null,
  };
  const result: FlowNodeMetricsResult = {
    kind: "available",
    snapshot: {
      definition,
      population: { processInstances: 0, label: "allRetainedEvidence", stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 },
      flowNodes: [],
    },
  };
  const response = await new FlowNodeMetricsHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator", groups: ["operators"] }) },
    authorization: { decide: () => OperationsAuthorizationDecision.Permitted },
    aggregation: {
      get: async () => ({
        value: result,
        freshness: { observedAfterEpochMs: 8_388_001, nowEpochMs: 8_388_500, maxAgeMs: 5_000 },
      }),
    },
    reportInternalFailure: unexpectedInternalFailure,
  }).handle(new Request(route));
  assert.equal(response?.status, 200);
  assert.equal(response?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), "8388001");
  assert.equal(response?.headers.get("Bpmn-Projection-Max-Age-Ms"), "5000");

  const unavailable = await permittedRoutes(async () => ({
    kind: "unavailable",
    reason: "flowNodeMetricsUnavailable",
  })).handle(new Request(route));
  assert.equal(unavailable?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);
});

test("reports the caught error, route, method and pathname for each unexpected failure", async () => {
  const failure = new Error("private store failure");
  const unknownKind = { kind: "mystery" } as unknown as FlowNodeMetricsResult;
  const cases = [
    { actorFailure: undefined, aggregate: async () => { throw failure; }, reported: (error: unknown) => error === failure },
    { actorFailure: failure, aggregate: async () => null, reported: (error: unknown) => error === failure },
    { actorFailure: undefined, aggregate: async () => unknownKind, reported: (error: unknown) => error instanceof TypeError },
  ];

  for (const { actorFailure, aggregate, reported } of cases) {
    const recorded = recordingInternalFailures();
    const response = await new FlowNodeMetricsHttpRoutes({
      actors: {
        resolveActor: () => {
          if (actorFailure !== undefined) throw actorFailure;
          return { id: "operator", groups: ["operators"] };
        },
      },
      authorization: { decide: () => OperationsAuthorizationDecision.Permitted },
      aggregation: { get: aggregate },
      reportInternalFailure: recorded.reporter,
    }).handle(new Request(route));

    assert.equal(response?.status, 500);
    assert.deepEqual(await response?.json(), {
      error: {
        code: "internalFailure",
        message: "The flow-node metrics request could not be completed.",
      },
    });
    assert.equal(recorded.reports.length, 1);
    assert.equal(recorded.reports[0]!.route, "FlowNodeMetricsHttpRoutes");
    assert.equal(recorded.reports[0]!.method, "GET");
    assert.equal(recorded.reports[0]!.path, new URL(route).pathname);
    assert.equal(reported(recorded.reports[0]!.error), true);
  }
});

test("reports the failure behind an unavailable aggregate and keeps it from the caller", async () => {
  const cause = new Error("PRIVATE cause");
  for (const [answer, reported] of [
    [{ kind: "unavailable", reason: "flowNodeMetricsUnavailable", cause }, [cause]],
    [{ kind: "unavailable", reason: "flowNodeMetricsUnavailable" }, []],
  ] as const) {
    const recorded = recordingInternalFailures();
    const response = await new FlowNodeMetricsHttpRoutes({
      actors: { resolveActor: () => ({ id: "operator", groups: ["operators"] }) },
      authorization: { decide: () => OperationsAuthorizationDecision.Permitted },
      aggregation: { get: async () => answer },
      reportInternalFailure: recorded.reporter,
    }).handle(new Request(route));
    assert.equal(response?.status, 503);
    assert.doesNotMatch(await response!.text(), /PRIVATE/u);
    assert.deepEqual(recorded.reports.map(({ error }) => error), reported);
  }
});

test("says why there are no metrics where the platform knows it", async () => {
  const routes = permittedRoutes(async () => ({ kind: "unavailable", reason: "flowNodeMetricsUnavailable", why: "There are too many." }));
  const response = await routes.handle(new Request(route));
  assert.deepEqual([response?.status, await response?.json()], [503, { error: { code: "flowNodeMetricsUnavailable", message: "There are too many." } }]);
});

test("admits only bodyless GET on the canonical route", async () => {
  const routes = permittedRoutes(async () => null);
  assert.equal((await routes.handle(new Request(route, { method: "POST" })))?.status, 405);
  assert.equal((await routes.handle(new Request(`${route}?unexpected=1`)))?.status, 400);
  assert.equal((await routes.handle(new Request(route, {
    method: "GET",
    headers: { "content-type": "application/json" },
  })))?.status, 400);
  assert.equal((await routes.handle(new Request(route, {
    headers: { "transfer-encoding": "chunked" },
  })))?.status, 400);
});

function permittedRoutes(
  get: () => Promise<FlowNodeMetricsResult | null>,
) {
  return new FlowNodeMetricsHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator", groups: ["operators"] }) },
    authorization: { decide: () => OperationsAuthorizationDecision.Permitted },
    aggregation: { get },
    reportInternalFailure: unexpectedInternalFailure,
  });
}
