import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import {
  ActionHistoryTooLongMessage,
  ActionHistoryUnusableMessage,
  DiagnosedFailure,
  FailureDiagnosis,
  PublicApiErrorCode,
  StructuredWorkCompletionRequestBodyByteLimit,
  WorkApiErrorCodes,
  decodeWorkApiErrorResponse,
  singleTextBodyByteLimit,
  type InternalFailureReporter,
  type PublicWorkTaskId,
  type WorkClaimRequest,
  workCompletionPatchByteLimit,
} from "@bpmn-lean/platform-contracts";

import {
  ClaimsForbiddenError,
  encodeTaskPlace,
  TaskPart,
  WorkHttpRoutes,
  WorkSnapshotUnavailableError,
  WorkTaskNotFoundError,
  WorkTaskNotRecordedYetError,
  WorkTaskNotKnownError,
} from "@bpmn-lean/platform-work";
import type { WorkTaskPageRequest } from "@bpmn-lean/platform-work";
import {
  recordingInternalFailures,
  unexpectedInternalFailure, wholeHistory } from "@bpmn-lean/platform-contracts/testing";
import { withTakenErrors } from "../../../contracts/test/support/taken-errors.ts";

const taskId = {
  processInstanceId: "process-1",
  elementId: "Review",
  activation: 1,
};

test("serves the strict task snapshot and refuses a GET body before service entry", async () => {
  let calls = 0;
  let reconciliations = 0;
  const routes = createRoutes({
    listTasks: async () => {
      calls += 1;
      return { value: { tasks: [] }, freshness: null };
    },
  }, async () => { reconciliations += 1; });

  const success = await routes.handle(new Request("http://platform.test/api/v1/work-tasks"));
  assert.equal(success?.status, 200);
  assert.deepEqual(await success?.json(), { tasks: [] });
  const invalid = await routes.handle(new Request("http://platform.test/api/v1/work-tasks", {
    method: "GET",
    headers: { "content-type": "application/json" },
  }));
  assert.equal(invalid?.status, 400);
  assert.equal(calls, 1);
  assert.equal(reconciliations, 0, "what only reads waits for no delivery");
});

test("a search reaches the list as it was typed, and one that is none or too long is refused with a reason", async () => {
  const asked: (string | undefined)[] = [];
  const routes = createRoutes({ listTasks: async ({ find }: WorkTaskPageRequest) => { asked.push(find); return { value: { tasks: [] }, freshness: null }; } });
  const answer = async (query: string) => await routes.handle(new Request(`http://platform.test/api/v1/work-tasks${query}`));
  assert.equal((await answer(`?find=${encodeURIComponent(" Prüfung 4711 ")}`))?.status, 200);
  assert.equal((await answer(`?find=${"x".repeat(200)}`))?.status, 200);
  assert.deepEqual(asked, [" Prüfung 4711 ", "x".repeat(200)]);
  for (const [query, message] of [
    [`?find=${"x".repeat(201)}`, "A search takes at most 200 characters, and this one has 201. Use fewer words."],
    ["?find=%20", "A search needs at least one word."], ["?other=x", "The Work request is invalid."],
  ] as const) {
    const refused = await answer(query);
    assert.deepEqual([refused?.status, await refused?.json()], [400, { error: { code: "invalidRequest", message } }]);
  }
  assert.equal(asked.length, 2);
});

test("the place of a page reaches its own list as it was read, and any other text is refused before the list is asked", async () => {
  const asked: unknown[] = [];
  const list = async (page: WorkTaskPageRequest) => { asked.push(page); return { value: { tasks: [] }, freshness: null }; };
  const routes = createRoutes({ listTasks: list, listClaimedTasks: list });
  const order = { rank: 50, standsBack: true, place: 3, processInstanceId: "process-1", elementId: "Review", activation: 1 };
  const [free, claimed] = [{ part: TaskPart.Free, order }, { part: TaskPart.Claimed, holderKey: Buffer.from("ada"), order }] as const;
  const answer = async (path: string) => await routes.handle(new Request(`http://platform.test/api/v1/${path}`));
  assert.equal((await answer(`work-tasks?after=${encodeTaskPlace(free)}`))?.status, 200);
  assert.equal((await answer(`claimed-tasks?find=ada&after=${encodeTaskPlace(claimed)}`))?.status, 200);
  assert.deepEqual(asked, [{ after: free }, { find: "ada", after: claimed }]);
  for (const path of ["work-tasks?after=x", `work-tasks?after=${encodeTaskPlace(claimed)}`, `claimed-tasks?after=${encodeTaskPlace(free)}`]) {
    const refused = await answer(path);
    assert.deepEqual([refused?.status, await refused?.json()], [400, { error: { code: "invalidRequest", message: "This page of the list cannot be read any more. Go to its first page." } }], path);
  }
  assert.equal(asked.length, 2);
});

test("the task list says that instances without a record exist, asks for them before it is read, and is not given where nobody knows", async () => {
  const order: string[] = [];
  const list = async (hasUnrecordedInstances: () => Promise<boolean>, reporter = unexpectedInternalFailure) => {
    const routes = createRoutes({ listTasks: async () => {
      order.push("list");
      return { value: { tasks: [] }, freshness: { observedAfterEpochMs: 1, nowEpochMs: 2, maxAgeMs: 5_000 } };
    } }, undefined, reporter, hasUnrecordedInstances);
    return await routes.handle(new Request("http://platform.test/api/v1/work-tasks"));
  };
  const some = await list(async () => { order.push("asked"); return true; });
  assert.deepEqual([await some?.json(), some?.headers.get("Bpmn-Projection-Max-Age-Ms"), order], [{ tasks: [], unrecordedInstances: true }, "5000", ["asked", "list"]]);
  assert.deepEqual(await (await list(async () => false))?.json(), { tasks: [] });
  const recorded = recordingInternalFailures();
  const failed = await list(async () => { throw new Error("private store failure"); }, recorded.reporter);
  assert.deepEqual([failed?.status, recorded.reports.length], [500, 1], "a list that may lack tasks is never told as a whole one");
});

test("adds exact freshness headers only to a shared Work list success", async () => {
  const routes = createRoutes({
    listTasks: async () => ({
      value: { tasks: [] },
      freshness: { observedAfterEpochMs: 1_234, nowEpochMs: 1_300, maxAgeMs: 5_000 },
    }),
  });

  const response = await routes.handle(
    new Request("http://platform.test/api/v1/work-tasks"),
  );
  assert.equal(response?.status, 200);
  assert.equal(response?.headers.get("Bpmn-Projection-Observed-After-Epoch-Ms"), "1234");
  assert.equal(response?.headers.get("Bpmn-Projection-Max-Age-Ms"), "5000");
});

test("maps uniform hidden task and snapshot availability without private evidence", async () => {
  const routes = createRoutes({
    getTaskDetail: async () => null,
    listTasks: async () => { throw new WorkSnapshotUnavailableError(); },
  });

  const missing = await routes.handle(new Request(taskUrl()));
  assert.equal(missing?.status, 404);
  const unavailable = await routes.handle(new Request("http://platform.test/api/v1/work-tasks"));
  assert.equal(unavailable?.status, 503);
  assert.equal(unavailable?.headers.get("Bpmn-Projection-Max-Age-Ms"), null);
  assert.deepEqual(await unavailable?.json(), {
    error: {
      code: "workSnapshotUnavailable",
      message: "The current Work snapshot is unavailable.",
    },
  });
});

test("reports the caught error, route, method and pathname without the query for each unexpected failure", async () => {
  const failure = new Error("private store failure");
  const cases = [
    {
      overrides: { listTasks: async () => { throw failure; } },
      request: new Request("http://platform.test/api/v1/work-tasks"),
      method: "GET",
      path: "/api/v1/work-tasks",
    },
    {
      overrides: { claimTask: async () => { throw failure; } },
      request: new Request(`${taskUrl()}/claim`, {
        method: "PUT",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ actionId: "claim-1", expectedGeneration: 0 }),
      }),
      method: "PUT",
      path: "/api/v1/work-tasks/process-1/Review/1/claim",
    },
    {
      overrides: {},
      request: new Request("http://platform.test/api/v1/work-audit?actionKind=claim&limit=1"),
      method: "GET",
      path: "/api/v1/work-audit",
      outboxFailure: failure,
    },
  ];

  for (const { overrides, request, method, path, outboxFailure } of cases) {
    const recorded = recordingInternalFailures();
    const routes = createRoutes(
      overrides,
      async () => { if (outboxFailure !== undefined) throw outboxFailure; },
      recorded.reporter,
    );

    const response = await routes.handle(request);

    assert.equal(response?.status, 500, path);
    assert.deepEqual(await response?.json(), {
      error: {
        code: "internalFailure",
        message: "The Work request could not be completed.",
      },
    });
    assert.deepEqual(recorded.reports, [{
      route: "WorkHttpRoutes",
      method,
      path,
      error: failure,
    }]);
  }
});

test("answers a type error of the work as an internal failure and only one of the request as the caller's", async () => {
  const failure = new TypeError("User Task Review carries an assignee, which the Work contract cannot present");
  const fail = async () => { throw failure; };
  const json = (method: string, body: unknown) => ({
    method,
    headers: { "content-type": "application/json" },
    body: JSON.stringify(body),
  });
  const completion = {
    taskId,
    expectedClaimGeneration: 1,
    submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
  };
  const cases = [
    { overrides: { listTasks: fail }, request: new Request("http://platform.test/api/v1/work-tasks") },
    { overrides: { getTaskDetail: fail }, request: new Request(taskUrl()) },
    {
      overrides: { claimTask: fail },
      request: new Request(`${taskUrl()}/claim`, json("PUT", { actionId: "claim-1", expectedGeneration: 0 })),
    },
    {
      overrides: { completeTask: fail },
      request: new Request("http://platform.test/api/v1/work-task-completions/complete-1", json("PUT", completion)),
    },
    { overrides: {}, reconcileAll: fail, request: new Request("http://platform.test/api/v1/work-audit") },
  ];
  for (const { overrides, reconcileAll, request } of cases) {
    const recorded = recordingInternalFailures();
    const response = await createRoutes(overrides, reconcileAll, recorded.reporter).handle(request);
    assert.equal(response?.status, 500, request.url);
    assert.deepEqual(recorded.reports.map(({ error }) => error), [failure], request.url);
  }

  const broken = new Request(`${taskUrl()}/claim`, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: new ReadableStream({ pull: (controller) => { controller.error(new TypeError("terminated")); } }),
    duplex: "half",
  } as RequestInit);
  assert.equal((await createRoutes({}).handle(broken))?.status, 400);
});

test("a task nobody can tell of now is no 404 to whoever opens it or acts on it, and the answer says what is known", async () => {
  const caused = new WorkTaskNotKnownError(new TypeError("damaged"));
  const unread = "This task cannot be read at the moment. Nothing was changed, and a claim on it stays as it is. Try again in a moment.";
  const notFound = "This task was not found. It may be done already, or its Process instance ended or was stopped. The platform could not ask every Process instance that may have it, so none of that is certain: try again later, or ask an operator. A claim on it stays as it is.";
  const tooEarly = "This task was not found, and the engine knows no such Process instance. Check the address. The platform found its engine less than an hour ago, so it cannot say for certain yet that there is none: once the hour is over, it can.";
  const notRecorded = "The Process instance of this task runs, but the platform has not taken it up yet. Try again in a few minutes. If that does not help, ask an operator.";
  for (const [failure, message, reports] of [
    [new WorkTaskNotFoundError(true), tooEarly, []], [new WorkTaskNotKnownError(), unread, []], [caused, unread, [caused]], [new WorkTaskNotFoundError(), notFound, []], [new WorkTaskNotRecordedYetError(), notRecorded, []],
  ] as const) {
    const recorded = recordingInternalFailures();
    const fail = async () => { throw failure; };
    const routes = createRoutes({ getTaskDetail: fail, claimTask: fail }, undefined, recorded.reporter);
    for (const init of [null, { method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify({ actionId: "claim-1", expectedGeneration: 0 }) }]) {
      const response = await routes.handle(init === null ? new Request(taskUrl()) : new Request(`${taskUrl()}/claim`, init));
      assert.equal(response?.status, 503);
      assert.deepEqual(await response?.json(), { error: {
        code: "workSnapshotUnavailable",
        message,
      } });
    }
    assert.deepEqual(recorded.reports.map(({ error }) => error), [...reports, ...reports]);
  }
});

test("reports an unavailable snapshot only when a caught failure caused it", async () => {
  const caused = new WorkSnapshotUnavailableError(new TypeError("stored snapshot is not canonical"));
  for (const [failure, reported] of [[new WorkSnapshotUnavailableError(), []], [caused, [caused]]] as const) {
    const recorded = recordingInternalFailures();
    const routes = createRoutes({ listTasks: async () => { throw failure; } }, undefined, recorded.reporter);
    const response = await routes.handle(new Request("http://platform.test/api/v1/work-tasks"));
    assert.equal(response?.status, 503);
    assert.deepEqual(recorded.reports.map(({ error }) => error), reported);
  }
});

test("decodes claim JSON within the byte limit and maps the exact result status", async () => {
  let request: unknown;
  const routes = createRoutes({
    claimTask: async (
      _taskId: PublicWorkTaskId,
      value: WorkClaimRequest,
    ) => {
      request = value;
      return {
        kind: "claimed",
        result: { taskId, claim: { actorId: "demo-user", generation: 1 } },
      };
    },
  });

  const response = await routes.handle(new Request(`${taskUrl()}/claim`, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ actionId: "claim-1", expectedGeneration: 0 }),
  }));

  assert.equal(response?.status, 201);
  assert.deepEqual(request, { actionId: "claim-1", expectedGeneration: 0 });
  assert.deepEqual(await response?.json(), {
    taskId,
    claim: { actorId: "demo-user", generation: 1 },
  });
});

test("rejects escaped-equivalent duplicate claim keys before service entry", async () => {
  let calls = 0;
  const routes = createRoutes({
    claimTask: async () => {
      calls += 1;
      return {
        kind: "claimed",
        result: { taskId, claim: { actorId: "demo-user", generation: 1 } },
      };
    },
  });

  const response = await routes.handle(new Request(`${taskUrl()}/claim`, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: '{"actionId":"wrong","\\u0061ctionId":"claim-1","expectedGeneration":0}',
  }));

  assert.equal(response?.status, 400);
  assert.equal(calls, 0);
});

test("rejects noncanonical raw claim integers before service entry", async () => {
  let calls = 0;
  const routes = createRoutes({ claimTask: async () => {
    calls += 1;
    return { kind: "claimed", result: { taskId, claim: { actorId: "demo-user", generation: 1 } } };
  } });
  for (const token of ["1.0000000000000001", "9007199254740991.1", "1e-400", "1e400", "1.0", "1e1", "-0", "9007199254740992", "9007199254740993"]) {
    const response = await routes.handle(new Request(`${taskUrl()}/claim`, {
      method: "PUT", headers: { "content-type": "application/json" },
      body: `{"actionId":"claim-1","expectedGeneration":${token}}`,
    }));
    assert.equal(response?.status, 400, token);
  }
  assert.equal(calls, 0);
});

test("rejects noncanonical integers in the completion envelope and in structured fields before service entry", async () => {
  let calls = 0;
  let submitted: unknown;
  const routes = createRoutes({ completeTask: async (_actionId: string, value: unknown) => {
    calls += 1;
    submitted = value;
    return { kind: "notFound" };
  } });
  for (const token of ["1.0000000000000001", "9007199254740991.1", "1e-400", "1e400", "1.0", "1e1", "1.25e+2", "-0", "9007199254740992", "9007199254740993", "-9007199254740992"]) {
    const request = structuredCompletionRequest('{"count":125}');
    const body = (await request.text()).replace('"expectedClaimGeneration":1', `"expectedClaimGeneration":${token}`);
    const envelope = await routes.handle(new Request(request.url, { method: "PUT", headers: request.headers, body }));
    assert.equal(envelope?.status, 400, token);
    assert.equal((await routes.handle(structuredCompletionRequest(`{"count":${token}}`)))?.status, 400, token);
  }
  assert.equal(calls, 0);
  assert.equal((await routes.handle(structuredCompletionRequest('{"count":125,"zero":0,"maximum":9007199254740991,"debt":-3}')))?.status, 404);
  assert.equal(calls, 1);
  assert.deepEqual((submitted as { fields: Record<string, unknown> }).fields, { count: 125, zero: 0, maximum: 9007199254740991, debt: -3 });
});

test("raw Work integer admission preserves canonical controls and strict encoding refusal", async () => {
  let calls = 0;
  const routes = createRoutes({ claimTask: async () => {
    calls += 1;
    return { kind: "claimed", result: { taskId, claim: { actorId: "demo-user", generation: 1 } } };
  } });
  for (const token of ["0", "1", "9007199254740991"]) {
    const response = await routes.handle(new Request(`${taskUrl()}/claim`, {
      method: "PUT", headers: { "content-type": "application/json" },
      body: `{"actionId":"claim-${token}","expectedGeneration":${token}}`,
    }));
    assert.equal(response?.status, 201, token);
  }
  assert.equal(calls, 3);
  for (const body of [
    new Uint8Array([0xff]),
    new Uint8Array([0xef, 0xbb, 0xbf, ...new TextEncoder().encode('{"actionId":"one","expectedGeneration":0}')]),
    '{"actionId":"\\uD800","expectedGeneration":0}',
    '{"actionId":"one","\\u0061ctionId":"two","expectedGeneration":0}',
    '{"actionId":"one","expectedGeneration":0,"__proto__":{"polluted":true}}',
  ]) {
    const response = await routes.handle(new Request(`${taskUrl()}/claim`, {
      method: "PUT", headers: { "content-type": "application/json" }, body,
    }));
    assert.equal(response?.status, 400);
  }
  assert.equal(calls, 3);
  assert.equal(({} as { polluted?: boolean }).polluted, undefined);
});

test("distinguishes unsupported media type and oversized mutation payload", async () => {
  const routes = createRoutes({});
  const unsupported = await routes.handle(new Request(`${taskUrl()}/claim`, {
    method: "PUT",
    headers: { "content-type": "text/plain" },
    body: "not json",
  }));
  assert.equal(unsupported?.status, 415);
  const oversized = await routes.handle(new Request(`${taskUrl()}/claim`, {
    method: "PUT",
    headers: {
      "content-type": "application/json",
      "content-length": "4097",
    },
    body: "{}",
  }));
  assert.equal(oversized?.status, 413);
});

test("maps release, completion, and self-audit closed results", async () => {
  const routes = createRoutes({
    releaseTask: async () => ({
      kind: "released",
      result: { taskId, claimGeneration: 2, released: true },
    }),
    completeTask: async () => ({
      kind: "result",
      result: { state: "indeterminate", actionId: "complete-1", taskId },
    }),
  });
  const release = await routes.handle(new Request(
    `${taskUrl()}/claim?actionId=release-1&generation=1`,
    { method: "DELETE" },
  ));
  assert.equal(release?.status, 200);
  const completion = await routes.handle(new Request(
    "http://platform.test/api/v1/work-task-completions/complete-1",
    {
      method: "PUT",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        taskId,
        expectedClaimGeneration: 1,
        submittedValues: [{
          key: "approved",
          value: { kind: "boolean", value: false },
        }],
      }),
    },
  ));
  assert.equal(completion?.status, 202);
  const audit = await routes.handle(new Request(
    "http://platform.test/api/v1/work-audit?actionKind=claim",
  ));
  assert.equal(audit?.status, 200);
  assert.deepEqual(await audit?.json(), { events: [], nextCursor: null, ...wholeHistory });
});

const claimedUrl = "http://platform.test/api/v1/claimed-tasks";
const freeing = (body: unknown = { taskId, heldBy: "ada", generation: 1 }, method = "PUT") => new Request("http://platform.test/api/v1/freed-claims/free-1", {
  method, ...(method === "GET" ? {} : { headers: { "content-type": "application/json" }, body: JSON.stringify(body) }),
});

test("the list of claimed tasks takes a search and says what the inbox says of itself, and only operators get it", async () => {
  const asked: (string | undefined)[] = [];
  const routes = createRoutes({ listClaimedTasks: async ({ find }: WorkTaskPageRequest) => { asked.push(find); return { value: { tasks: [] }, freshness: null }; } }, undefined, undefined, async () => true);
  const answer = await routes.handle(new Request(`${claimedUrl}?find=ada`));
  assert.deepEqual([answer?.status, await answer?.json(), asked], [200, { tasks: [], unrecordedInstances: true }, ["ada"]]);
  assert.equal((await routes.handle(new Request(claimedUrl, { method: "DELETE" })))?.status, 405);

  const closed = createRoutes({ listClaimedTasks: async () => { throw new ClaimsForbiddenError(); }, freeTask: async () => { throw new ClaimsForbiddenError(); } });
  for (const request of [new Request(claimedUrl), freeing()]) {
    const refused = await closed.handle(request);
    assert.deepEqual([refused?.status, await refused?.json()],
      [403, { error: { code: "forbidden", message: "Only operators see which tasks others have claimed, and may free one." } }]);
  }
});

test("the freeing of a task tells each of its ends, and why a claim stays while a completion is on its way", async () => {
  const asked: unknown[] = [];
  const answerTo = async (result: unknown, request = freeing()) => await createRoutes({ freeTask: async (...given: unknown[]) => { asked.push(given); return result; } }).handle(request);
  const result = { taskId, claimGeneration: 2, released: true, heldBy: "ada" };
  for (const kind of ["released", "idempotent"]) {
    const done = await answerTo({ kind, result });
    assert.deepEqual([done?.status, await done?.json()], [200, result]);
  }
  assert.deepEqual(asked[0], ["free-1", { taskId, heldBy: "ada", generation: 1 }]);
  for (const [kind, status, code] of [["conflict", 409, "conflict"], ["completionUnderway", 409, "completionUnderway"], ["notFound", 404, "notFound"]] as const) {
    const refused = await answerTo({ kind });
    assert.deepEqual([refused?.status, (await refused?.json() as { error: { code: string } }).error.code], [status, code]);
  }
  const before = asked.length;
  assert.deepEqual([(await answerTo({}, freeing({ taskId, generation: 1 })))?.status, (await answerTo({}, freeing(undefined, "GET")))?.status], [400, 405]);
  assert.equal(asked.length, before);
});

test("a completion beside one that is on its way is told so, and how to learn the end of that one", async () => {
  const answer = await createRoutes({ completeTask: async () => ({ kind: "completionUnderway" }) }).handle(structuredCompletionRequest('{"riskFlags":[]}'));
  const { error } = await answer?.json() as { error: { code: string; message: string } };
  assert.deepEqual([answer?.status, error.code], [409, "completionUnderway"]);
  assert.match(error.message, /^An earlier completion of this task is on its way.* This one was not stored, and nothing of it was sent\. .*under its own action ID/u);
});

test("maps structured validation issues to the closed 422 Work error", async () => {
  const routes = createRoutes({
    completeTask: async () => ({
      kind: "formValidationFailed",
      issues: [{
        code: "requiredFieldMissing",
        target: { kind: "field", key: "resolutionReason" },
      }],
    }),
  });
  const response = await routes.handle(structuredCompletionRequest(
    '{"riskFlags":[]}',
  ));
  assert.equal(response?.status, 422);
  assert.deepEqual(await response?.json(), {
    error: {
      code: "formValidationFailed",
      message: "The structured Work form submission is invalid.",
      issues: [{
        code: "requiredFieldMissing",
        target: { kind: "field", key: "resolutionReason" },
      }],
    },
  });
});

test("rejects duplicate structured field keys before completion service entry", async () => {
  let calls = 0;
  const routes = createRoutes({
    completeTask: async () => {
      calls += 1;
      return { kind: "notFound" };
    },
  });
  const response = await routes.handle(structuredCompletionRequest(
    '{"riskFlags":["low"],"riskFlags":["high"]}',
  ));
  assert.equal(response?.status, 400);
  assert.equal(calls, 0);
});

test("a completion takes one full text however its JSON is escaped, and a structured one everything a completion writes", async () => {
  let structuredCalls = 0;
  const routes = createRoutes({
    completeTask: async () => {
      structuredCalls += 1;
      return { kind: "notFound" };
    },
  });
  const legacy = (text: string) => routes.handle(new Request("http://platform.test/api/v1/work-task-completions/legacy-large", {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ taskId, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "string", value: "TEXT" } }] })
      .replace("TEXT", text),
  }));
  assert.equal((await legacy("\\u00e4".repeat(4_096)))?.status, 404, "ä as a client writes it that sends ASCII alone");
  assert.equal((await legacy("x".repeat(singleTextBodyByteLimit)))?.status, 413);

  const structured = await routes.handle(structuredCompletionRequest(
    JSON.stringify({ note: "x".repeat(workCompletionPatchByteLimit) }),
  ));
  assert.equal(structured?.status, 404);
  assert.equal(structuredCalls, 2);

  const oversized = await routes.handle(structuredCompletionRequest(
    JSON.stringify({ note: "x".repeat(StructuredWorkCompletionRequestBodyByteLimit) }),
  ));
  assert.equal(oversized?.status, 413);
  assert.equal(structuredCalls, 2);
});

test("a look at a history whose records contradict each other, or that takes too long, tells what a person can do, and names its reason in the log", async () => {
  for (const [diagnosis, message] of [[FailureDiagnosis.ActionHistoryDisagrees, ActionHistoryUnusableMessage], [FailureDiagnosis.ActionHistoryTooLong, ActionHistoryTooLongMessage]] as const) {
    const recorded = recordingInternalFailures();
    const failure = new Error("unavailable", { cause: new DiagnosedFailure(diagnosis) });
    const response = await createRoutes({}, async () => { throw failure; }, recorded.reporter).handle(new Request("http://platform.test/api/v1/work-audit"));
    assert.deepEqual([response?.status, await response?.json()], [503, { error: { code: "operatorNeeded", message } }]);
    assert.deepEqual(recorded.reports.map(({ error }) => error), [failure]);
  }
});

test("the page takes every code that the Work routes name", async () => {
  const source = await readFile(new URL("../src/work-http-routes.ts", import.meta.url), "utf8");
  const named = [...source.matchAll(/PublicApiErrorCode\.(\w+)/gu)].map(([, name]) => PublicApiErrorCode[name as keyof typeof PublicApiErrorCode]);
  assert.deepEqual(WorkApiErrorCodes.filter((code) => !named.includes(code)), [], "a code that no route sends any more");
  assert.deepEqual(named.filter((code) => !(WorkApiErrorCodes as readonly string[]).includes(code)), []);
});

function createRoutes(
  overrides: Record<string, unknown>,
  reconcileAll: () => Promise<void> = async () => undefined,
  reportInternalFailure: InternalFailureReporter = unexpectedInternalFailure,
  hasUnrecordedInstances: () => Promise<boolean> = async () => false,
): WorkHttpRoutes {
  return withTakenErrors(new WorkHttpRoutes({
    tasks: {
      listTasks: async () => ({ value: { tasks: [] }, freshness: null }),
      ...overrides,
    } as never,
    audit: { search: async () => { await reconcileAll(); return { events: [], nextCursor: null, ...wholeHistory }; } },
    hasUnrecordedInstances,
    reportInternalFailure,
  }), () => decodeWorkApiErrorResponse);
}

function taskUrl(): string {
  return "http://platform.test/api/v1/work-tasks/process-1/Review/1";
}

function structuredCompletionRequest(fieldsJson: string): Request {
  return new Request("http://platform.test/api/v1/work-task-completions/structured-1", {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: `{"schemaVersion":"bpmn-lean-structured-work-completion/v1","taskId":{"processInstanceId":"process-1","elementId":"Review","activation":1},"expectedClaimGeneration":1,"resolutionActionId":"approve","fields":${fieldsJson}}`,
  });
}

test("a claim, a release and a completion are taken under an actionId of 1,024 bytes, and refused under a longer one with a sentence before anything is asked", async () => {
  const send = async (actionId: string) => {
    let calls = 0;
    const called = <Result>(result: Result) => async () => { calls += 1; return result; };
    const routes = createRoutes({
      claimTask: called({ kind: "claimed", result: { taskId, claim: { actorId: "demo-user", generation: 1 } } }),
      releaseTask: called({ kind: "released", result: { taskId, claimGeneration: 2, released: true } }),
      completeTask: called({ kind: "result", result: { state: "indeterminate", actionId, taskId } }),
    }, async () => { calls += 1; });
    const put = (url: string, body: unknown) => new Request(url, { method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(body) });
    const id = encodeURIComponent(actionId);
    const answers = await Promise.all([
      routes.handle(put(`${taskUrl()}/claim`, { actionId, expectedGeneration: 0 })),
      routes.handle(new Request(`${taskUrl()}/claim?actionId=${id}&generation=1`, { method: "DELETE" })),
      routes.handle(put(`http://platform.test/api/v1/work-task-completions/${id}`, { taskId, expectedClaimGeneration: 1, submittedValues: [] })),
    ]);
    return { answers, calls };
  };
  const longest = "ä".repeat(512);
  assert.deepEqual((await send(longest)).answers.map((answer) => answer?.status), [201, 200, 202]);
  const { answers, calls } = await send(`${longest}x`);
  for (const answer of answers) {
    assert.equal(answer?.status, 400);
    assert.deepEqual(await answer.json(), { error: { code: "invalidRequest",
      message: "The actionId takes 1,025 bytes in UTF-8, and at most 1,024 are taken. This request did nothing: send it again under a shorter one." } });
  }
  assert.equal(calls, 0);
});
