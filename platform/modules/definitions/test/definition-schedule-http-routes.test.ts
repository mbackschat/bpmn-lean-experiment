import assert from "node:assert/strict";
import { test } from "node:test";

import {
  DefinitionScheduleApiErrorCodes,
  DefinitionScheduleStatus,
  PublicApiErrorCode,
  decodePublicApiErrorResponse,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import {
  DefinitionScheduleConflict,
  DefinitionScheduleConflictError,
  DefinitionScheduleHttpRoutes,
  DefinitionScheduleIntegrityError,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleUnansweredError,
  DefinitionScheduleValidationError,
  definitionScheduleIdTaken,
  definitionScheduleUnconfirmed,
  definitionScheduleUnserved,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionReference,
  DefinitionSchedule,
  DefinitionScheduleRecord,
  DefinitionScheduleReference,
  DefinitionScheduleState,
  PutDefinitionSchedule,
  PutDefinitionScheduleResult,
} from "@bpmn-lean/platform-definitions";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import { withTakenErrors } from "../../../contracts/test/support/taken-errors.ts";

const dueAt = "2026-08-11T12:00:01.250Z";
const definition = {
  processId: "Process/Timer",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "timer-start.bpmn",
    sha256: "a".repeat(64),
    byteLength: 128,
    declaredEncoding: null,
    decodedAs: "UTF-8",
  },
  semanticProfile: "bpmn-2.0.2",
  startCapabilities: {
    messageStarts: [],
    timerStarts: [{ startEventId: "TimerStart_PT1S", durationMs: 1_000 }],
  },
  sourceOverlay: null,
} as const satisfies DefinitionMetadata;
const scheduled = {
  scheduleId: "schedule/one",
  definition,
  timerStart: definition.startCapabilities.timerStarts[0],
  dueAt,
  status: DefinitionScheduleStatus.Scheduled,
  instance: null,
} as const satisfies DefinitionSchedule;
const takenRecord: DefinitionScheduleRecord = {
  reference: { processId: definition.processId, version: definition.version, scheduleId: "evening" }, definition,
  timerStart: definition.startCapabilities.timerStarts[0], dueAt, identity: { processInstanceId: "private-instance", hostScheduleId: "private-host" },
  state: "creatingHost", cleanupComplete: false, cancellationOrigin: null, processLocator: null, refusalCode: null,
};
const cancelled = {
  ...scheduled,
  status: DefinitionScheduleStatus.Cancelled,
} as const satisfies DefinitionSchedule;

test("creates one exact definition schedule through the public PUT route", async () => {
  const fixture = createFixture();

  const response = await fixture.routes.handle(scheduleRequest("PUT", {
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ dueAt }),
  }));

  assert.equal(response?.status, 201);
  assert.deepEqual(await responseJson(response), scheduled);
  assert.deepEqual(fixture.puts, [{
    processId: definition.processId,
    version: definition.version,
    scheduleId: scheduled.scheduleId,
    dueAt,
  }]);
});

test("lists, reads, and cancels schedules without exposing private host identity", async () => {
  const fixture = createFixture();

  const listResponse = await fixture.routes.handle(new Request(collectionUrl()));
  const getResponse = await fixture.routes.handle(scheduleRequest("GET"));
  const deleteResponse = await fixture.routes.handle(scheduleRequest("DELETE"));

  assert.equal(listResponse?.status, 200);
  assert.deepEqual(await responseJson(listResponse), {
    definition,
    schedules: [scheduled],
  });
  assert.equal(getResponse?.status, 200);
  assert.deepEqual(await responseJson(getResponse), scheduled);
  assert.equal(deleteResponse?.status, 200);
  const deleted = await responseJson(deleteResponse);
  assert.deepEqual(deleted, cancelled);
  assert.equal(JSON.stringify(deleted).includes("workflowId"), false);
});

test("a schedule whose record is damaged is counted beside the others", async () => {
  const response = await createFixture({ damaged: 2 }).routes.handle(new Request(collectionUrl()));
  assert.deepEqual([response?.status, await responseJson(response)], [200, { definition, schedules: [scheduled], unnamed: 2 }]);
});

test("lists the engine's occurrences with an optional from and a bounded limit", async () => {
  const fixture = createFixture();
  const occurrences = (query: string) => fixture.routes.handle(new Request(
    `http://platform.test/api/v1/definitions/Process%2FTimer/versions/2/schedule-occurrences${query}`));

  const listed = await occurrences("");
  assert.equal(listed?.status, 200);
  assert.deepEqual(await responseJson(listed), {
    definition,
    timerStart: definition.startCapabilities.timerStarts[0],
    occurrences: [{ dueAt }],
  });
  assert.equal((await occurrences(`?from=${dueAt}&limit=100`))?.status, 200);
  assert.deepEqual(fixture.occurrenceQueries, [{ from: null, limit: 10 }, { from: dueAt, limit: 100 }]);
  for (const query of ["?limit=0", "?limit=101", "?limit=01", "?from=2026-08-11T12:00:01Z", "?limit=1&limit=2", "?cursor=1"]) {
    assert.equal((await occurrences(query))?.status, 400, query);
  }
  assert.equal(fixture.occurrenceQueries.length, 2, "a malformed query never reaches the service");
  assert.equal((await fixture.routes.handle(new Request(
    "http://platform.test/api/v1/definitions/Process%2FTimer/versions/3/schedule-occurrences")))?.status, 404);
  const refused = createFixture({ occurrencesError: new DefinitionScheduleValidationError("definition-not-deployed") });
  assert.equal((await refused.routes.handle(new Request(
    "http://platform.test/api/v1/definitions/Process%2FTimer/versions/2/schedule-occurrences")))?.status, 422);
});

test("publishes a refused firing with the engine's code and no instance", async () => {
  const refused = {
    ...scheduled,
    status: DefinitionScheduleStatus.Refused,
    refusal: "timer-start-superseded",
  } as const satisfies DefinitionSchedule;
  const fixture = createFixture({ getResult: refused });

  const response = await fixture.routes.handle(scheduleRequest("GET"));

  assert.equal(response?.status, 200);
  assert.deepEqual(await responseJson(response), refused);

  const explained = createFixture({ getResult: { ...refused, refusal: "host.capacity.pendingTimers" } });
  assert.deepEqual(await responseJson(await explained.routes.handle(scheduleRequest("GET"))),
    { ...refused, refusal: "host.capacity.pendingTimers", refusalReason: "tooManyTimers" });
});

test("publishes a schedule whose outcome nobody can tell any more", async () => {
  const unknown = { ...scheduled, status: DefinitionScheduleStatus.OutcomeUnknown } as const satisfies DefinitionSchedule;
  const fixture = createFixture({ getResult: unknown });

  const response = await fixture.routes.handle(scheduleRequest("GET"));

  assert.equal(response?.status, 200);
  assert.deepEqual(await responseJson(response), unknown);
});

test("returns 200 for an identical idempotent PUT retry", async () => {
  const fixture = createFixture({
    putResult: { created: false, schedule: structuredClone(scheduled) },
  });

  const response = await fixture.routes.handle(validPutRequest());

  assert.equal(response?.status, 200);
  assert.deepEqual(await responseJson(response), scheduled);
});

test("rejects malformed transport and request shapes before service entry", async () => {
  const cases = [
    { request: putRequest("{}"), status: 400 },
    { request: putRequest(JSON.stringify({ dueAt, extra: true })), status: 400 },
    { request: putRequest(JSON.stringify({ activationAt: dueAt })), status: 400 },
    { request: putRequest(JSON.stringify({ dueAt: 42 })), status: 400 },
    {
      request: putRequest(
        `{"dueAt":"2026-08-11T11:00:00.000Z","\\u0064ueAt":"${dueAt}"}`,
      ),
      status: 400,
    },
    { request: putRequest("{"), status: 400 },
    { request: putRequest(JSON.stringify({ dueAt: "2026-08-11T12:00:01Z" })), status: 422 },
    {
      request: scheduleRequest("PUT", {
        headers: { "content-type": "text/plain" },
        body: JSON.stringify({ dueAt }),
      }),
      status: 415,
    },
    {
      request: scheduleRequest("PUT", {
        headers: {
          "content-type": "application/json",
          "content-length": "1025",
        },
        body: "{}",
      }),
      status: 413,
    },
    {
      request: scheduleRequest("PUT", {
        headers: { "content-type": "application/json" },
        body: new Uint8Array([0xff]),
      }),
      status: 400,
    },
  ] as const;

  for (const { request, status } of cases) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(request);
    assert.equal(response?.status, status, request.url);
    assert.equal(fixture.puts.length, 0, request.url);
  }
});

test("maps missing, conflict, validation, and integrity outcomes exactly", async () => {
  const missingDefinition = createFixture({ definition: null });
  const missingResponse = await missingDefinition.routes.handle(validPutRequest());
  assert.equal(missingResponse?.status, 404);
  assert.equal(await responseCode(missingResponse), PublicApiErrorCode.NotFound);

  const cases = [
    {
      error: new DefinitionScheduleConflictError("private conflict detail", DefinitionScheduleConflict.DateHeld, "evening"),
      status: 409,
      code: PublicApiErrorCode.Conflict,
    },
    {
      error: new DefinitionScheduleValidationError("dueAt is no longer future"),
      status: 422,
      code: PublicApiErrorCode.InvalidRequest,
    },
    {
      error: new DefinitionScheduleIntegrityError("private host identity drift"),
      status: 500,
      code: PublicApiErrorCode.InternalFailure,
    },
    {
      error: new Error("private Temporal failure"),
      status: 500,
      code: PublicApiErrorCode.InternalFailure,
    },
  ] as const;
  for (const { error, status, code } of cases) {
    const recorded = recordingInternalFailures();
    const fixture = createFixture({ putError: error, reportInternalFailure: recorded.reporter });
    const response = await fixture.routes.handle(validPutRequest());
    assert.equal(response?.status, status);
    const body = await response!.text();
    assert.equal(
      (JSON.parse(body) as { error: { code: string } }).error.code,
      code,
    );
    if (status === 500) {
      assert.doesNotMatch(body, /private|Temporal|identity/u);
    }
    assert.deepEqual(
      recorded.reports.map((report) => report.error),
      status === 500 ? [error] : [],
    );
  }
});

test("an engine that does not answer has one code where nothing is stored and another where something is, and only a failure fills the log", async () => {
  for (const cause of [undefined, new Error("private Temporal failure")]) {
    for (const [record, code] of [[null, PublicApiErrorCode.EngineUnanswered], [takenRecord, PublicApiErrorCode.StartUndecided]] as const) {
      const recorded = recordingInternalFailures();
      const error = new DefinitionScheduleUnansweredError(record, cause === undefined ? {} : { cause });
      const response = await createFixture({ putError: error, reportInternalFailure: recorded.reporter }).routes.handle(validPutRequest());
      const { error: told } = decodePublicApiErrorResponse(await response!.json(), DefinitionScheduleApiErrorCodes);
      assert.deepEqual([response?.status, response?.headers.get("retry-after"), told.code], [503, "5", code]);
      assert.match(told.message, record === null ? /Nothing was planned by this request/u : /^The planned start "evening" is stored/u);
      assert.doesNotMatch(told.message, /private|Temporal/u);
      assert.deepEqual(recorded.reports.map((report) => report.error), cause === undefined ? [] : [cause]);
    }
  }
});

test("every conflict with a planned start that is stored names it, what is so and a way on", async () => {
  const words: Readonly<Record<DefinitionScheduleConflict, string>> = {
    dateHeld: 'The planned start "evening" has this date already, and a date of a version takes only one at a time. Read how it stands. To plan a further one, choose another date and another ID.',
    dateNotFreed: 'The planned start "evening" still has this date: its cancellation is stored, but not confirmed, so it may still start its instance. Read it again: that confirms the cancellation as soon as the engine answers. When it is told as cancelled, the date can be planned again with another ID.',
    idUsed: 'The planned start "evening" has another date. An ID keeps its date for good, also after a cancellation, so nothing was planned now. Choose another ID for this date.',
    pastCancelling: 'The planned start "evening" cannot be cancelled any more, since its date has come. Read it again: it tells whether it started an instance, and that instance can be cancelled by itself. While it is still told as scheduled, the engine has not answered yet, so ask again after a moment.',
    notRemovableYet: 'The planned start "evening" cannot be removed yet, because a late request for it may still reach the engine. Remove it again in a few minutes.',
    removed: 'The planned start "evening" was removed by another request in the meantime. Read the planned starts of this version again before you plan anew.',
  };
  const refused = async (conflict: DefinitionScheduleConflict, scheduleId: string | null): Promise<string> => {
    const error = new DefinitionScheduleConflictError("private conflict detail", conflict, scheduleId);
    const response = await createFixture({ putError: error }).routes.handle(validPutRequest());
    assert.equal(response?.status, 409);
    const { error: { code, message } } = decodePublicApiErrorResponse(await response.json(), DefinitionScheduleApiErrorCodes);
    assert.equal(code, PublicApiErrorCode.Conflict);
    return message;
  };
  for (const conflict of Object.values(DefinitionScheduleConflict)) assert.equal(await refused(conflict, "evening"), words[conflict]);
  assert.match(await refused(DefinitionScheduleConflict.DateHeld, null), /^Another planned start, which the list of this version does not show, has this date already/u);
});

test("an ID of the engine that another installation holds has a code of its own, what is so and who can end it, and fills no log", async () => {
  const words = async (state: DefinitionScheduleState, cancellationOrigin: "creatingHost" | "scheduled" | null = null): Promise<string> => {
    const error = new DefinitionScheduleNotInForceError({ ...takenRecord, state, cancellationOrigin }, definitionScheduleIdTaken);
    const recorded = recordingInternalFailures();
    const response = await createFixture({ putError: error, reportInternalFailure: recorded.reporter }).routes.handle(validPutRequest());
    assert.equal(response?.status, 409);
    assert.deepEqual(recorded.reports, [], "the service tells the operator log, which holds repeats back");
    const { error: { code, message } } = decodePublicApiErrorResponse(await response.json(), DefinitionScheduleApiErrorCodes);
    assert.equal(code, PublicApiErrorCode.ScheduleIdTaken);
    assert.match(message, /by another installation on the same engine or by an earlier one of your own, as from before an update\..*ask whoever runs the platform to end it/u);
    assert.doesNotMatch(message, /at least until|asks? again/u, "nobody knows how long the other one stays, and a local platform asks only when somebody reads it");
    assert.doesNotMatch(message, /Temporal|Namespace|Task Queue|Run ID|private/iu);
    return message;
  };
  assert.match(await words("creatingHost"), /^The planned start "evening" is stored here, .*it starts nothing.*by hand/u);
  assert.match(await words("cancelling", "creatingHost"), /^The cancellation of the planned start "evening" is stored, so it is not planned later either\. It is complete only once the ID is free\. .*starts nothing/u);
  for (const sent of [await words("scheduled"), await words("cancelling", "scheduled")]) {
    assert.match(sent, /list of process instances/u);
    assert.doesNotMatch(sent, /starts nothing/u, "it may have fired");
  }
});

test("a schedule that the engine does not have as stored has a code of its own, says what is stored and whom to tell, and fills no log", async () => {
  const words = async (status: DefinitionScheduleNotInForceError["status"], state: DefinitionScheduleState): Promise<string> => {
    const error = new DefinitionScheduleNotInForceError({ ...takenRecord, state, cancellationOrigin: null }, status, { cause: new Error("private evidence") });
    const recorded = recordingInternalFailures();
    const response = await createFixture({ putError: error, reportInternalFailure: recorded.reporter }).routes.handle(validPutRequest());
    assert.equal(response?.status, 409);
    assert.deepEqual(recorded.reports, []);
    const { error: { code, message } } = decodePublicApiErrorResponse(await response.json(), DefinitionScheduleApiErrorCodes);
    assert.equal(code, PublicApiErrorCode.ScheduleNotInForce);
    assert.match(message, /Tell whoever runs the platform, whose log says more\./u);
    assert.doesNotMatch(message, /Temporal|Namespace|Task Queue|Run ID|private/iu);
    return message;
  };
  assert.match(await words(definitionScheduleUnserved, "creatingHost"), /^The planned start "evening" is stored here, but the engine has not taken the start, because it lacks something that this version of the process needs\. So it starts nothing\. .*Do not count on its date/u);
  assert.match(await words(definitionScheduleUnconfirmed, "scheduled"), /^The planned start "evening" is stored here, but not confirmed: .*nobody can say whether it starts an instance at its date\..*look in the list of process instances/u);
  assert.match(await words(definitionScheduleUnconfirmed, "cancelling"), /^The cancellation of the planned start "evening" is stored, but not confirmed: .*whether it starts an instance/u);
});

test("reports the caught error, route, method and pathname without the query of a failed occurrence preview", async () => {
  const failure = new Error("private Temporal failure");
  const recorded = recordingInternalFailures();
  const fixture = createFixture({ occurrencesError: failure, reportInternalFailure: recorded.reporter });

  const response = await fixture.routes.handle(new Request(
    `http://platform.test/api/v1/definitions/Process%2FTimer/versions/2/schedule-occurrences?from=${dueAt}&limit=2`,
  ));

  assert.equal(response?.status, 500);
  assert.deepEqual(await responseJson(response), {
    error: {
      code: PublicApiErrorCode.InternalFailure,
      message: "The definition schedule request could not be completed.",
    },
  });
  assert.deepEqual(recorded.reports, [{
    route: "DefinitionScheduleHttpRoutes",
    method: "GET",
    path: "/api/v1/definitions/Process%2FTimer/versions/2/schedule-occurrences",
    error: failure,
  }]);
});

test("returns 404 for missing schedule items and exact Allow headers for wrong methods", async () => {
  const missing = createFixture({ getResult: null, deleteResult: null });
  assert.equal(
    (await missing.routes.handle(scheduleRequest("GET")))?.status,
    404,
  );
  const absent = await missing.routes.handle(scheduleRequest("DELETE"));
  assert.deepEqual([absent?.status, await absent?.json()], [404, { error: { code: "notFound",
    message: "The definition schedule was not found. A request to plan it may still be under way: ask again before you rely on it." } }]);

  const itemWrong = await createFixture().routes.handle(scheduleRequest("POST"));
  assert.equal(itemWrong?.status, 405);
  assert.equal(itemWrong?.headers.get("allow"), "DELETE, GET, PUT");
  const collectionWrong = await createFixture().routes.handle(
    new Request(collectionUrl(), { method: "PUT" }),
  );
  assert.equal(collectionWrong?.status, 405);
  assert.equal(collectionWrong?.headers.get("allow"), "GET");
});

test("rejects malformed/query/body route input and leaves unknown paths unclaimed", async () => {
  const fixture = createFixture();
  assert.equal(
    (await fixture.routes.handle(putRequest(
      JSON.stringify({ dueAt }),
      `${scheduleUrl()}?private=1`,
    )))?.status,
    400,
  );
  assert.equal(
    (await fixture.routes.handle(new Request(scheduleUrl(), {
      headers: { "content-type": "application/json" },
    })))?.status,
    400,
  );
  assert.equal(
    (await fixture.routes.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/02/schedules/id",
    )))?.status,
    400,
  );
  assert.equal(
    await fixture.routes.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/2/starts/id",
    )),
    null,
  );
  assert.equal(fixture.puts.length, 0);
});

test("only a member of the operations group plans a start or cancels one, and everybody signed in reads them", async () => {
  const fixture = createFixture({ operator: () => null });
  const unread = validPutRequest();
  for (const request of [unread, putRequest("nonsense"), scheduleRequest("DELETE"), new Request(`${scheduleUrl()}?why=1`, { method: "DELETE" })]) {
    const response = await fixture.routes.handle(request);
    assert.deepEqual([response?.status, await responseJson(response)], [403, { error: {
      code: PublicApiErrorCode.Forbidden, message: "Only members of the operations group can plan a start for a date or cancel one. This request changed nothing.",
    } }]);
  }
  assert.equal(unread.bodyUsed, false);
  assert.deepEqual([fixture.puts, fixture.deletes], [[], []]);
  for (const url of [collectionUrl(), scheduleUrl(), "http://platform.test/api/v1/definitions/Process%2FTimer/versions/2/schedule-occurrences"]) {
    assert.equal((await fixture.routes.handle(new Request(url)))?.status, 200, url);
  }
});

type FixtureOptions = Readonly<{
  operator?: () => Readonly<{ actorId: string }> | null;
  damaged?: number;
  reportInternalFailure?: InternalFailureReporter;
  definition?: DefinitionMetadata | null;
  putResult?: PutDefinitionScheduleResult;
  putError?: unknown;
  getResult?: DefinitionSchedule | null;
  deleteResult?: DefinitionSchedule | null;
  occurrencesError?: unknown;
}>;

function createFixture(options: FixtureOptions = {}): Readonly<{
  routes: DefinitionScheduleHttpRoutes;
  puts: PutDefinitionSchedule[];
  deletes: DefinitionScheduleReference[];
  occurrenceQueries: Array<Readonly<{ from: string | null; limit: number }>>;
}> {
  const puts: PutDefinitionSchedule[] = [];
  const deletes: DefinitionScheduleReference[] = [];
  const occurrenceQueries: Array<Readonly<{ from: string | null; limit: number }>> = [];
  const service = {
    put: async (request: PutDefinitionSchedule): Promise<PutDefinitionScheduleResult> => {
      puts.push(structuredClone(request));
      if (options.putError !== undefined) {
        throw options.putError;
      }
      return structuredClone(
        options.putResult ?? { created: true, schedule: scheduled },
      );
    },
    get: async (_reference: DefinitionScheduleReference) =>
      structuredClone(options.getResult === undefined ? scheduled : options.getResult),
    list: async (_reference: DefinitionReference) => ({ schedules: [structuredClone(scheduled)], unnamed: options.damaged ?? 0 }),
    occurrences: async (_reference: DefinitionReference, from: string | null, limit: number) => {
      occurrenceQueries.push({ from, limit });
      if (options.occurrencesError !== undefined) throw options.occurrencesError;
      return { definition, timerStart: definition.startCapabilities.timerStarts[0], occurrences: [{ dueAt }] };
    },
    delete: async (reference: DefinitionScheduleReference) => {
      deletes.push(reference);
      return structuredClone(options.deleteResult === undefined ? cancelled : options.deleteResult);
    },
  };
  const definitions = {
    getDefinitionMetadata: async (reference: DefinitionReference) =>
      reference.processId === definition.processId &&
        reference.version === definition.version
        ? structuredClone(options.definition === undefined
          ? definition
          : options.definition)
        : null,
  };
  return {
    routes: withTakenErrors(new DefinitionScheduleHttpRoutes(
      service,
      definitions,
      options.reportInternalFailure ?? unexpectedInternalFailure,
      options.operator ?? (() => ({ actorId: "olga" })),
    ), () => (body) => decodePublicApiErrorResponse(body, DefinitionScheduleApiErrorCodes)),
    puts,
    deletes,
    occurrenceQueries,
  };
}

function scheduleRequest(method: string, init: RequestInit = {}): Request {
  return new Request(
    scheduleUrl(),
    { ...init, method },
  );
}

function validPutRequest(): Request {
  return putRequest(JSON.stringify({ dueAt }));
}

function putRequest(
  body: NonNullable<RequestInit["body"]>,
  url: string = scheduleUrl(),
): Request {
  return new Request(url, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body,
  });
}

function scheduleUrl(): string {
  return `${collectionUrl()}/schedule%2Fone`;
}

function collectionUrl(): string {
  return "http://platform.test/api/v1/definitions/Process%2FTimer/versions/2/schedules";
}

async function responseJson(response: Response | null): Promise<unknown> {
  assert.ok(response !== null);
  return await response.json();
}

async function responseCode(response: Response | null): Promise<string> {
  const value = await responseJson(response) as { error: { code: string } };
  return value.error.code;
}
