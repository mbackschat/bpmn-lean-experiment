import assert from "node:assert/strict";
import test from "node:test";

import {
  IncidentEntryNotFoundError,
  IncidentEntryNotRecordedYetError,
  IncidentSnapshotUnavailableError,
  IncidentHttpRoutes,
} from "@bpmn-lean/platform-operate";
import type {
  IncidentMutationResult,
} from "@bpmn-lean/platform-operate";
import type {
  IncidentActionRequest,
  IncidentAuditPage,
  InternalFailureReporter,
  NormalizedIncidentAuditRequest,
  ProjectionRead,
  PublicEffectIncidentId,
  PublicIncident,
  PublicIncidentSnapshot,
} from "@bpmn-lean/platform-contracts";
import {
  ActionHistoryTooLongMessage, ActionHistoryUnusableMessage, DiagnosedFailure, FailureDiagnosis,
  decodeIncidentActionApiResponse, decodeIncidentAuditApiResponse, decodeIncidentDetailApiResponse, decodeIncidentListApiResponse,
} from "@bpmn-lean/platform-contracts";
import {
  OperationsAuthorizationDecision,
} from "@bpmn-lean/platform-identity-policy";
import {
  recordingInternalFailures,
  unexpectedInternalFailure, wholeHistory } from "@bpmn-lean/platform-contracts/testing";

const source = {
  kind: "bpmnSource",
  id: "incident.bpmn",
  sha256: "a".repeat(64),
  byteLength: 512,
  declaredEncoding: "UTF-8",
  decodedAs: "UTF-8",
} as const;

const occurrence = {
  processInstanceId: "process-1",
  elementId: "ServiceTask_Fail",
  activation: 1,
} as const;
const incidentId = { effectId: occurrence, generation: 1 } as const;
const retry = { kind: "retryIncident", incidentId } as const;
const cancel = {
  kind: "cancelIncidentProcess",
  processInstanceId: "process-1",
  incidentId,
} as const;
const release = {
  kind: "releaseHeldStep",
  heldStepId: { life: "life-1", number: 1, occurrence },
} as const;
const cancelInstance = { kind: "cancelInstance", processInstanceId: "process-1" } as const;
const incident = {
  hostingInstance: {
    processInstanceId: "process-1",
    definition: {
      processId: "IncidentProcess",
      version: 1,
      source,
      semanticProfile: "cib-seven-2.2.0:service-task-incident-cancellation",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  },
  incident: {
    kind: "effectExecutionFailed",
    id: incidentId,
    effect: {
      id: occurrence,
      descriptor: { protocol: "cibDelegate", operation: "fail" },
      withheldInputs: 0,
    },
  },
  availableInteractions: [retry, cancel],
} as const;

const entryNotKnown = "Whether this incident or held step is still current is not known at the moment. Try again in a moment.";
const entryNotFound = "This incident or held step was not found. It may be dealt with already, or its Process instance ended or was stopped. The platform could not ask every Process instance that may have it, so none of that is certain: try again later.";

test("serves strict list and exact detail without a delivery, and normalized audit filters after it", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });

  const list = await routes.handle(request("/api/v1/incidents"));
  assert.equal(list?.status, 200);
  assert.deepEqual(await list?.json(), { incidents: [incident] });

  const detail = await routes.handle(request(
    "/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1",
  ));
  assert.equal(detail?.status, 200);
  assert.deepEqual(await detail?.json(), incident);

  const missing = await routes.handle(request(
    "/api/v1/incidents/process-1/OtherTask/1/generations/1",
  ));
  assert.equal(missing?.status, 404);
  await assertError(missing, "notFound", "The current incident was not found.");

  const audit = await routes.handle(request(
    "/api/v1/incident-audit?actorId=operator-1&incidentProcessInstanceId=process-1&incidentElementId=ServiceTask_Fail&incidentActivation=1&incidentGeneration=1&limit=25",
  ));
  assert.equal(audit?.status, 200);
  assert.deepEqual(await audit?.json(), { events: [], nextCursor: null, ...wholeHistory });
  assert.deepEqual(calls.auditRequests, [{
    actorId: "operator-1",
    incidentProcessInstanceId: "process-1",
    incidentElementId: "ServiceTask_Fail",
    incidentActivation: 1,
    incidentGeneration: 1,
    limit: 25,
  }]);
  assert.equal(calls.outbox, 1);
});

test("a search reaches the list as it was typed, and one that is none or too long is refused before anything is read", async () => {
  const calls = counters();
  const sought: (string | undefined)[] = [];
  const routes = createRoutes({ calls, sought });
  assert.equal((await routes.handle(request(`/api/v1/incidents?find=${encodeURIComponent(" Charge order-1 ")}`)))?.status, 200);
  assert.deepEqual(sought, [" Charge order-1 "]);
  for (const [query, message] of [
    [`find=${"x".repeat(201)}`, "A search takes at most 200 characters, and this one has 201. Use fewer words."],
    ["find=", "A search needs at least one word."], ["other=x", "The incident request is invalid."],
  ] as const) {
    const refused = await routes.handle(request(`/api/v1/incidents?${query}`));
    assert.deepEqual([refused?.status, await refused?.json()], [400, { error: { code: "invalidRequest", message } }]);
  }
  assert.equal(calls.aggregations, 1);
  assert.equal((await createRoutes({ calls, permitted: false }).handle(request("/api/v1/incidents?find=charge")))?.status, 403);
  assert.equal(calls.aggregations, 1);
});

test("adds shared freshness only to successful projected list and detail responses", async () => {
  const routes = createRoutes({
    calls: counters(),
    freshness: { observedAfterEpochMs: 8388001, nowEpochMs: 8388500, maxAgeMs: 5_000 },
  });
  const list = await routes.handle(request("/api/v1/incidents"));
  const detail = await routes.handle(request(
    "/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1",
  ));
  for (const response of [list, detail]) {
    assert.equal(response?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), "8388001");
    assert.equal(response?.headers.get("Bpmn-Projection-Max-Age-Ms"), "5000");
  }

  const missing = await routes.handle(request(
    "/api/v1/incidents/process-1/Missing/1/generations/1",
  ));
  assert.equal(missing?.status, 404);
  assert.equal(missing?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);

  const unavailable = await createRoutes({
    calls: counters(),
    aggregateFailure: new IncidentSnapshotUnavailableError(),
    freshness: { observedAfterEpochMs: 8388001, nowEpochMs: 8388500, maxAgeMs: 5_000 },
  }).handle(request("/api/v1/incidents"));
  assert.equal(unavailable?.status, 503);
  assert.equal(unavailable?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), null);
});

test("serves the held steps beside the incidents and takes the release of one", async () => {
  const calls = counters();
  const result = { state: "indeterminate", actionId: "release-1", interaction: release } as const;
  const heldSteps = [{
    hostingInstance: incident.hostingInstance,
    heldStep: { id: release.heldStepId, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" },
  }] as const;
  const routes = createRoutes({ calls, heldSteps, mutationResult: { kind: "result", result } });
  assert.deepEqual(await (await routes.handle(request("/api/v1/incidents")))?.json(), { incidents: [incident], heldSteps });
  const response = await routes.handle(actionRequest("release-1", release));
  assert.equal(response?.status, 202);
  assert.deepEqual(await response?.json(), result);
  assert.deepEqual(calls.mutations, [{ actor: { actorId: "operator-1" }, actionId: "release-1", interaction: release }]);
});

test("takes the cancellation of an instance from the operations group and from nobody else", async () => {
  const calls = counters();
  const result = {
    state: "rejected", actionId: "cancel-1", interaction: cancelInstance, engineResult: { kind: "tooManyOpenSteps" },
  } as const;
  const response = await createRoutes({ calls, mutationResult: { kind: "result", result } }).handle(actionRequest("cancel-1", cancelInstance));
  assert.equal(response?.status, 200);
  assert.deepEqual(await response?.json(), result);
  assert.deepEqual(calls.mutations, [{ actor: { actorId: "operator-1" }, actionId: "cancel-1", interaction: cancelInstance }]);
  const refused = await createRoutes({ calls, permitted: false }).handle(actionRequest("cancel-2", cancelInstance));
  assert.equal(refused?.status, 403);
  assert.equal(calls.mutations.length, 1);
});

test("maps committed, rejected, and indeterminate action results without changing content", async () => {
  const cases = [
    {
      result: {
        kind: "result",
        result: { state: "committed", actionId: "action-1", interaction: retry },
      },
      status: 200,
    },
    {
      result: {
        kind: "result",
        result: {
          state: "rejected",
          actionId: "action-1",
          interaction: retry,
          engineResult: { kind: "semantic", outcome: "rolledBack" },
        },
      },
      status: 200,
    },
    {
      result: {
        kind: "result",
        result: { state: "indeterminate", actionId: "action-1", interaction: retry },
      },
      status: 202,
    },
  ] as const;

  for (const { result, status } of cases) {
    const calls = counters();
    const routes = createRoutes({ calls, mutationResult: result });
    const response = await routes.handle(actionRequest("action-1", retry));
    assert.equal(response?.status, status);
    assert.deepEqual(await response?.json(), result.result);
    assert.deepEqual(calls.mutations, [{
      actor: { actorId: "operator-1" },
      actionId: "action-1",
      interaction: retry,
    }]);
    assert.equal(calls.outbox, 0, "the service delivers for itself");
  }
});

test("denies every surface before a known foreign action or any protected access", async () => {
  const calls = counters();
  const routes = createRoutes({ calls, permitted: false });
  const requests = [
    request("/api/v1/incidents"),
    request("/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1"),
    actionRequest("known-foreign-action", retry),
    actionRequest("release-1", release),
    request("/api/v1/incident-audit"),
  ];

  for (const denied of requests) {
    const response = await routes.handle(denied);
    assert.equal(response?.status, 403);
    await assertError(
      response,
      "forbidden",
      "The requested incident operation is forbidden.",
    );
  }
  assert.equal(calls.outbox, 0);
  assert.equal(calls.aggregations, 0);
  assert.equal(calls.mutations.length, 0);
  assert.equal(calls.auditRequests.length, 0);
});

test("a delivery that fails suppresses the audit, and neither the list nor an incident", async () => {
  const calls = counters();
  const recorded = recordingInternalFailures();
  const routes = createRoutes({
    calls,
    outboxFailure: new Error("sink unavailable"),
    reportInternalFailure: recorded.reporter,
  });

  const response = await routes.handle(request("/api/v1/incident-audit"));
  assert.equal(response?.status, 500);
  await assertError(
    response,
    "internalFailure",
    "The incident request could not be completed.",
  );
  assert.deepEqual([calls.outbox, calls.auditRequests.length, recorded.reports.length], [1, 0, 1]);
  for (const path of ["/api/v1/incidents", "/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1"]) assert.equal((await routes.handle(request(path)))?.status, 200, path);
  assert.deepEqual([calls.outbox, recorded.reports.length], [1, 1]);
});

test("a look at a history whose records contradict each other, or that takes too long, tells what a person can do, and names its reason in the log", async () => {
  for (const [diagnosis, message] of [[FailureDiagnosis.ActionHistoryDisagrees, ActionHistoryUnusableMessage], [FailureDiagnosis.ActionHistoryTooLong, ActionHistoryTooLongMessage]] as const) {
    const recorded = recordingInternalFailures();
    const failure = new Error("unavailable", { cause: new DiagnosedFailure(diagnosis) });
    const response = await createRoutes({ calls: counters(), outboxFailure: failure, reportInternalFailure: recorded.reporter }).handle(request("/api/v1/incident-audit"));
    assert.equal(response?.status, 503);
    await assertError(response, "operatorNeeded", message);
    assert.deepEqual(recorded.reports.map(({ error }) => error), [failure]);
  }
});

test("reports the caught error, route, method and pathname without the query for each unexpected failure", async () => {
  const failure = new Error("private store failure");
  const cases = [
    { path: "/api/v1/incidents", options: { aggregateFailure: failure } },
    { path: "/api/v1/incident-audit?actorId=operator-1", options: { outboxFailure: failure } },
    { path: "/api/v1/incidents", options: { actorFailure: failure } },
  ] as const;

  for (const { path, options } of cases) {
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
      "The incident request could not be completed.",
    );
    assert.deepEqual(recorded.reports, [{
      route: "IncidentHttpRoutes",
      method: "GET",
      path: path.split("?", 1)[0],
      error: failure,
    }]);
  }
});

test("one incident is served without the list, and one nobody can tell of now is unavailable and not absent", async () => {
  const unread = { causes: [{ cause: "unanswered", processInstances: 1, sinceEpochMs: 1 }] } as const;
  const calls = counters();
  let known = true;
  let failure: Error = new IncidentEntryNotFoundError();
  const routes = createRoutes({ calls, unread, findIncident: async (id) => {
    if (id.effectId.elementId === incident.incident.id.effectId.elementId) return { value: incident, freshness: { observedAfterEpochMs: 7, nowEpochMs: 8, maxAgeMs: 5_000 } };
    if (known) return null;
    throw failure;
  } });
  assert.deepEqual(await (await routes.handle(request("/api/v1/incidents")))?.json(), { incidents: [incident], unread });
  const path = "/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1";
  const found = await routes.handle(request(path));
  assert.deepEqual([found?.status, found?.headers.get("Bpmn-Projection-Max-Age-Ms"), await found?.json()], [200, "5000", incident]);
  const other = request(path.replace("ServiceTask_Fail", "OtherTask"));
  assert.equal((await routes.handle(other.clone()))?.status, 404);
  known = false;
  const absent = await routes.handle(other.clone());
  assert.equal(absent?.status, 503);
  await assertError(absent, "incidentSnapshotUnavailable", entryNotFound);
  failure = new IncidentEntryNotFoundError(true);
  await assertError(await routes.handle(other.clone()), "incidentSnapshotUnavailable",
    "This incident or held step was not found, and the engine knows no such Process instance. Check the address. The platform found its engine less than an hour ago, so it cannot say for certain yet that there is none: once the hour is over, it can.");
  failure = new IncidentEntryNotRecordedYetError();
  const early = await routes.handle(other);
  assert.equal(early?.status, 503);
  await assertError(early, "incidentSnapshotUnavailable", "The Process instance of this incident or held step runs, but the platform has not taken it up yet. Try again in a few minutes.");
  assert.equal(calls.aggregations, 1, "only the list reads the list");
});

test("maps incomplete fresh snapshots to 503 while complete absence conflicts without reservation", async () => {
  for (const incomplete of [true, false]) {
    const calls = counters();
    let reservations = 0;
    const routes = createRoutes({
      calls,
      submit: async () => {
        if (incomplete) throw new IncidentSnapshotUnavailableError();
        const current = await Promise.resolve({ incidents: [] });
        if (current.incidents.length === 0) return { kind: "conflict" };
        reservations += 1;
        return { kind: "conflict" };
      },
    });
    const response = await routes.handle(actionRequest("unseen-action", retry));
    assert.equal(response?.status, incomplete ? 503 : 409);
    await assertError(
      response,
      incomplete ? "incidentSnapshotUnavailable" : "conflict",
      incomplete
        ? entryNotKnown
        : "The incident action conflicts with current state.",
    );
    assert.equal(reservations, 0);
  }
});

test("the cancellation of an instance the platform does not hold is answered as not found and not as a conflict", async () => {
  const response = await createRoutes({ calls: counters(), mutationResult: { kind: "notFound" } }).handle(actionRequest("cancel-1", cancelInstance));
  assert.equal(response?.status, 404);
  await assertError(response, "notFound", "The platform knows no such Process instance.");
});

test("a Retry beside a cancellation without a final result says so, that nothing was done, and when to try again", async () => {
  const response = await createRoutes({ calls: counters(), mutationResult: { kind: "cancelUnderway" } }).handle(actionRequest("retry-1", retry));
  assert.equal(response?.status, 409);
  await assertError(response, "cancelUnderway",
    "A cancellation of this Process instance has no final result yet, so nothing was stored or sent. If it ends without having cancelled the instance, the action can be given again.");
});

test("maps incomplete list and detail aggregates to only the canonical 503 error", async () => {
  const calls = counters();
  const routes = createRoutes({
    calls,
    aggregateFailure: new IncidentSnapshotUnavailableError(),
  });
  for (const [path, message] of [
    ["/api/v1/incidents", "The current incident snapshot is unavailable."],
    ["/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1", entryNotKnown],
  ] as const) {
    const response = await routes.handle(request(path));
    assert.equal(response?.status, 503);
    await assertError(
      response,
      "incidentSnapshotUnavailable",
      message,
    );
  }
});

test("reports the cause of an incomplete snapshot to the list, the detail and a new action", async () => {
  const unavailable = new IncidentSnapshotUnavailableError(new TypeError("no effect"));
  const recorded = recordingInternalFailures();
  const routes = createRoutes({
    calls: counters(),
    aggregateFailure: unavailable,
    submit: async () => { throw unavailable; },
    reportInternalFailure: recorded.reporter,
  });
  const requests = [
    request("/api/v1/incidents"),
    request("/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/1"),
    actionRequest("unseen-action", retry),
  ];
  for (const [index, each] of requests.entries()) {
    const response = await routes.handle(each);
    assert.equal(response?.status, 503);
    await assertError(response, "incidentSnapshotUnavailable", index === 0 ? "The current incident snapshot is unavailable." : entryNotKnown);
  }
  assert.deepEqual(recorded.reports.map(({ error }) => error), [unavailable, unavailable, unavailable]);
});

test("rejects methods, malformed paths and queries before protected access", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });

  const listMethod = await routes.handle(request("/api/v1/incidents", { method: "POST" }));
  assert.equal(listMethod?.status, 405);
  assert.equal(listMethod?.headers.get("allow"), "GET");
  const actionMethod = await routes.handle(request(
    "/api/v1/incident-actions/action-1",
    { method: "GET" },
  ));
  assert.equal(actionMethod?.status, 405);
  assert.equal(actionMethod?.headers.get("allow"), "PUT");

  for (const path of [
    "/api/v1/incidents/process-1/ServiceTask_Fail/1/generations/0",
    "/api/v1/incident-audit?actorId=one&actorId=two",
    "/api/v1/incident-audit?incidentElementId=ServiceTask_Fail",
  ]) {
    const response = await routes.handle(request(path));
    assert.equal(response?.status, 400);
    await assertError(response, "invalidRequest", "The incident request is invalid.");
  }
  assert.equal(await routes.handle(request("/api/v1/not-incidents")), null);
  assert.equal(calls.outbox, 0);
  assert.equal(calls.aggregations, 0);
  assert.equal(calls.mutations.length, 0);
  assert.equal(calls.auditRequests.length, 0);
});

test("strictly rejects GET bodies and invalid action transports before outbox or mutation", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });
  const getWithType = await routes.handle(request("/api/v1/incidents", {
    headers: { "content-type": "application/json" },
  }));
  assert.equal(getWithType?.status, 400);

  const getWithBody = new Request("http://platform.test/api/v1/incident-audit", {
    method: "POST",
    body: "x",
  });
  Object.defineProperty(getWithBody, "method", { value: "GET" });
  assert.equal((await routes.handle(getWithBody))?.status, 400);

  const invalidActions = [
    actionRequest("a", retry, { "content-type": "text/plain" }),
    actionRequest("a", { ...retry, extra: true }),
    request("/api/v1/incident-actions/a", {
      method: "PUT",
      headers: { "content-type": "application/json" },
      body: "{",
    }),
    request("/api/v1/incident-actions/a", {
      method: "PUT",
      headers: {
        "content-type": "application/json",
        "content-length": "4097",
      },
      body: "{}",
    }),
  ];
  const statuses = [415, 400, 400, 413];
  for (const [index, invalid] of invalidActions.entries()) {
    assert.equal((await routes.handle(invalid))?.status, statuses[index]);
  }
  assert.equal(calls.outbox, 0);
  assert.equal(calls.mutations.length, 0);
  assert.equal(calls.aggregations, 0);
  assert.equal(calls.auditRequests.length, 0);
});

test("rejects duplicate nested incident-action keys before outbox or mutation", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });
  const body = JSON.stringify(retry).replace(
    '"elementId":"ServiceTask_Fail"',
    '"elementId":"Other","\\u0065lementId":"ServiceTask_Fail"',
  );

  const response = await routes.handle(request("/api/v1/incident-actions/action-1", {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body,
  }));

  assert.equal(response?.status, 400);
  await assertError(response, "invalidRequest", "The incident request is invalid.");
  assert.equal(calls.outbox, 0);
  assert.equal(calls.mutations.length, 0);
});

type Calls = ReturnType<typeof counters>;

function counters() {
  return {
    outbox: 0,
    aggregations: 0,
    mutations: [] as unknown[],
    auditRequests: [] as NormalizedIncidentAuditRequest[],
  };
}

function createRoutes(options: Readonly<{
  calls: Calls;
  sought?: (string | undefined)[];
  permitted?: boolean;
  outboxFailure?: Error;
  actorFailure?: Error;
  aggregateFailure?: Error;
  reportInternalFailure?: InternalFailureReporter;
  freshness?: Readonly<{ observedAfterEpochMs: number; nowEpochMs: number; maxAgeMs: number }>;
  mutationResult?: IncidentMutationResult;
  unread?: PublicIncidentSnapshot["unread"];
  /** Without it the one incident of the snapshot is found, and nothing else. */
  findIncident?: (incidentId: PublicEffectIncidentId) => Promise<ProjectionRead<PublicIncident> | null>;
  heldSteps?: PublicIncidentSnapshot["heldSteps"];
  submit?: (
    actor: Readonly<{ actorId: string }>,
    actionId: string,
    interaction: IncidentActionRequest,
  ) => Promise<IncidentMutationResult>;
}>): IncidentHttpRoutes {
  const snapshot: PublicIncidentSnapshot = {
    incidents: [incident],
    ...options.heldSteps === undefined ? {} : { heldSteps: options.heldSteps },
    ...options.unread === undefined ? {} : { unread: options.unread },
  };
  const freshness = options.freshness === undefined ? null : { ...options.freshness };
  return withReadableRefusals(new IncidentHttpRoutes({
    actors: {
      resolveActor: () => {
        if (options.actorFailure !== undefined) throw options.actorFailure;
        return { id: "operator-1", groups: ["operators"] };
      },
    },
    authorization: {
      decide: () => options.permitted === false
        ? OperationsAuthorizationDecision.Forbidden
        : OperationsAuthorizationDecision.Permitted,
    },
    aggregation: {
      currentSnapshot: async (find) => {
        options.calls.aggregations += 1;
        options.sought?.push(find);
        if (options.aggregateFailure !== undefined) throw options.aggregateFailure;
        return {
          value: structuredClone(snapshot),
          freshness,
        };
      },
      findIncident: options.findIncident ?? (async (incidentId) => {
        options.calls.aggregations += 1;
        if (options.aggregateFailure !== undefined) throw options.aggregateFailure;
        return JSON.stringify(incidentId) === JSON.stringify(incident.incident.id) ? { value: structuredClone(incident), freshness } : null;
      }),
    },
    mutations: {
      submitAuthorized: async (actor, actionId, interaction) => {
        options.calls.mutations.push(structuredClone({ actor, actionId, interaction }));
        if (options.submit !== undefined) {
          return options.submit(actor, actionId, interaction);
        }
        return options.mutationResult ?? { kind: "conflict" };
      },
    },
    audit: {
      search: async (auditRequest): Promise<IncidentAuditPage> => {
        options.calls.auditRequests.push(structuredClone(auditRequest));
        return { events: [], nextCursor: null, ...wholeHistory };
      },
    },
    outbox: {
      reconcileAll: async () => {
        options.calls.outbox += 1;
        if (options.outboxFailure !== undefined) throw options.outboxFailure;
      },
    },
    reportInternalFailure: options.reportInternalFailure ?? unexpectedInternalFailure,
  }));
}

/** The routes, each refusal of which must be one that the page's decoder of that route takes: code and sentence. */
function withReadableRefusals(routes: IncidentHttpRoutes): IncidentHttpRoutes {
  const handle = routes.handle.bind(routes);
  routes.handle = async (asked) => {
    const response = await handle(asked);
    if (response !== null && response.status >= 400) {
      const { pathname } = new URL(asked.url);
      const decode = pathname.startsWith("/api/v1/incident-actions/") ? decodeIncidentActionApiResponse
        : pathname === "/api/v1/incident-audit" ? decodeIncidentAuditApiResponse
        : pathname === "/api/v1/incidents" ? decodeIncidentListApiResponse : decodeIncidentDetailApiResponse;
      const body: unknown = await response.clone().json();
      assert.deepEqual(decode(body), body);
    }
    return response;
  };
  return routes;
}

function request(path: string, init?: RequestInit): Request {
  return new Request(`http://platform.test${path}`, init);
}

function actionRequest(
  actionId: string,
  interaction: unknown,
  headers: Readonly<Record<string, string>> = {
    "content-type": "application/json",
  },
): Request {
  return request(`/api/v1/incident-actions/${actionId}`, {
    method: "PUT",
    headers,
    body: JSON.stringify(interaction),
  });
}

async function assertError(
  response: Response | null,
  code: string,
  message: string,
): Promise<void> {
  assert.deepEqual(await response?.json(), { error: { code, message } });
}

test("an action is taken under an actionId of 1,024 bytes, and refused under a longer one with a sentence before anything is asked", async () => {
  const calls = counters();
  const routes = createRoutes({ calls });
  const longest = "a".repeat(1_024);
  const refused = await routes.handle(actionRequest(`${longest}a`, retry));
  assert.equal(refused?.status, 400);
  await assertError(refused, "invalidRequest",
    "The actionId takes 1,025 bytes in UTF-8, and at most 1,024 are taken. This request did nothing: send it again under a shorter one.");
  assert.deepEqual([calls.outbox, calls.mutations.length], [0, 0]);
  await routes.handle(actionRequest(longest, retry));
  assert.equal(calls.mutations.length, 1);
});
