import assert from "node:assert/strict";
import test from "node:test";

import {
  CorrelatedMessageApiErrorCodes,
  DefinitionCorrelatedMessageResolutionKind,
  DefinitionCorrelatedMessageSemanticOutcomeKind,
  PublicApiErrorCode,
  decodePublicApiErrorResponse,
  singleTextBodyByteLimit,
} from "@bpmn-lean/platform-contracts";
import type {
  InternalFailureReporter,
  DefinitionCorrelatedMessageCapabilities,
  DefinitionCorrelatedMessagePublication,
  PutDefinitionCorrelatedMessagePublicationRequest,
} from "@bpmn-lean/platform-contracts";
import {
  DefinitionCorrelatedMessageHttpRoutes,
  DefinitionCorrelatedMessageIntegrityError,
  DefinitionCorrelatedMessagePublishStatus,
  DefinitionCorrelatedMessageUnavailableError,
  unansweredCorrelatedMessage,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionCorrelatedMessagePublishCommand,
  DefinitionCorrelatedMessagePublishResult,
  DefinitionReference,
} from "@bpmn-lean/platform-definitions";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import { withTakenErrors } from "../../../contracts/test/support/taken-errors.ts";

const definition = {
  processId: "Correlated/Settlement",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "correlated-settlement.bpmn",
    sha256: "a".repeat(64),
    byteLength: 4096,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  },
  semanticProfile: "bpmn-2.0.2-bpmn-lean-message-key-correlation-v1",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const;
const correlatedMessage = {
  catches: [{ elementId: "Catch/Settlement" }],
  channel: {
    kind: "operationMessage",
    interfaceId: "SettlementInterface",
    interfaceOperationId: "receiveSettlement",
    messageId: "SettlementReceived",
  },
  correlationKeyId: "SettlementCorrelationKey",
} as const;
const capabilities = {
  definition,
  messages: [correlatedMessage],
} as const satisfies DefinitionCorrelatedMessageCapabilities;
const publication = {
  definition,
  correlatedMessage,
  resolution: {
    kind: DefinitionCorrelatedMessageResolutionKind.Semantic,
    commandId: "command/42",
    ingressOrdinal: 7,
    outcome: {
      kind: DefinitionCorrelatedMessageSemanticOutcomeKind.RejectedAmbiguous,
    },
  },
} as const satisfies DefinitionCorrelatedMessagePublication;
const putBody = {
  channel: correlatedMessage.channel,
  correlationKeyId: correlatedMessage.correlationKeyId,
  payload: { kind: "string", value: "invoice-42" },
} as const satisfies PutDefinitionCorrelatedMessagePublicationRequest;

test("returns exact capabilities as 200 and an undelivered publication as 409 with its body", async () => {
  const fixture = createFixture();

  const capabilitiesResponse = await fixture.routes.handle(
    new Request(collectionUrl()),
  );
  const publicationResponse = await fixture.routes.handle(validPutRequest());

  assert.equal(capabilitiesResponse?.status, 200);
  assert.deepEqual(await responseJson(capabilitiesResponse), capabilities);
  assert.equal(publicationResponse?.status, 409);
  assert.deepEqual(await responseJson(publicationResponse), publication);
  assert.deepEqual(fixture.describes, [{
    processId: definition.processId,
    version: definition.version,
  }]);
  assert.deepEqual(fixture.publishes, [{
    definition: {
      processId: definition.processId,
      version: definition.version,
    },
    commandId: publication.resolution.commandId,
    ...putBody,
  }]);
});

test("a publication whose outcome nobody knows is answered as that, and its cause goes to the log", async () => {
  const cause = new Error("private Temporal detail");
  const uncertain = { ...publication, resolution: { kind: DefinitionCorrelatedMessageResolutionKind.Indeterminate, commandId: "command/42" } };
  const recorded = recordingInternalFailures();
  const response = await createFixture({
    publishResult: { status: DefinitionCorrelatedMessagePublishStatus.Resolved, publication: uncertain, cause }, reportInternalFailure: recorded.reporter,
  }).routes.handle(validPutRequest());
  assert.deepEqual([response?.status, response?.headers.get("retry-after")], [503, "5"]);
  assert.deepEqual(await responseJson(response), uncertain);
  assert.deepEqual(recorded.reports.map(({ error }) => String(error)), [String(cause)]);
});

test("a delivered Message is answered 200, and one the engine does not accept 503 without a pause", async () => {
  const resolved = async (resolution: DefinitionCorrelatedMessagePublication["resolution"]) => {
    const response = await createFixture({ publishResult: { status: DefinitionCorrelatedMessagePublishStatus.Resolved, publication: { ...publication, resolution } } })
      .routes.handle(validPutRequest());
    return [response?.status, response?.headers.get("retry-after"), (await responseJson(response) as { resolution: unknown }).resolution];
  };
  const { Semantic, NotAccepted } = DefinitionCorrelatedMessageResolutionKind;
  const delivered = { kind: Semantic, commandId: "command/42", ingressOrdinal: 1, outcome: { kind: DefinitionCorrelatedMessageSemanticOutcomeKind.Committed, target: { processInstanceId: "I" } } } as const;
  const notAccepted = { kind: NotAccepted, commandId: "command/42", code: "code" } as const;
  assert.deepEqual(await resolved(delivered), [200, null, delivered]);
  assert.deepEqual(await resolved(notAccepted), [503, null, notAccepted]);
});

test("a publication that got no answer in time is told as open and says that a repeat is safe, which no other request is", async () => {
  const response = unansweredCorrelatedMessage(validPutRequest());
  assert.deepEqual([response?.status, response?.headers.get("retry-after")], [503, "5"]);
  assert.deepEqual(await responseJson(response), { error: { code: "engineUnanswered",
    message: "The request got no answer in time, and the Message may still be delivered. Send exactly the same request again: the answer then tells what became of it, and it is not delivered twice." } });
  for (const other of [new Request(collectionUrl()), new Request(publicationUrl()), new Request("http://platform.test/api/v1/definitions/P/versions/1/starts/s", { method: "PUT" }),
    new Request("http://platform.test/api/v1/definitions/%E0%A4%A/versions/1/correlated-messages/publications/c", { method: "PUT" })]) {
    assert.equal(unansweredCorrelatedMessage(other), null);
  }
});

test("only a member of the operations group sends a Message to a waiting instance, and everybody signed in reads which ones a version waits for", async () => {
  let isOperator = false;
  const { routes, publishes } = createFixture({ operator: () => isOperator ? { actorId: "olga" } : null });
  const send = async (body: string) => (await routes.handle(new Request(publicationUrl(), { method: "PUT", headers: { "content-type": "application/json" }, body })))!;
  for (const body of ["{}", "not JSON"]) {
    const refused = await send(body);
    assert.equal(refused.status, 403);
    assert.deepEqual(await refused.json(), { error: { code: "forbidden", message: "Only members of the operations group can send a Message to a waiting instance. This request sent nothing." } });
  }
  assert.equal((await routes.handle(new Request(collectionUrl())))!.status, 200);
  isOperator = true;
  assert.equal((await send("{}")).status, 400);
  assert.deepEqual(publishes, []);
});

test("rejects target smuggling and malformed bodies before service entry", async () => {
  const cases = [
    putRequest("{"),
    putRequest("{}"),
    putRequest(JSON.stringify({ ...putBody, processInstanceId: "caller-target" })),
    putRequest(JSON.stringify({ ...putBody, payload: { ...putBody.payload, value: "" } })),
    putRequest(
      '{"payload":{"kind":"string","value":"one","\\u0076alue":"two"}}',
    ),
    new Request(publicationUrl(), {
      method: "PUT",
      headers: { "content-type": "text/plain" },
      body: JSON.stringify(putBody),
    }),
    putRequest(JSON.stringify(putBody), `${publicationUrl()}?target=private`),
  ];

  for (const request of cases) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(request);
    assert.ok(response?.status === 400 || response?.status === 415, request.url);
    assert.equal(fixture.publishes.length, 0, request.url);
  }
});

test("enforces the request ceiling of a single text before service entry", async () => {
  const fixture = createFixture();
  const response = await fixture.routes.handle(new Request(publicationUrl(), {
    method: "PUT",
    headers: { "content-type": "application/json", "content-length": String(singleTextBodyByteLimit + 1) },
    body: "{}",
  }));

  assert.equal(response?.status, 413);
  assert.equal(await responseCode(response), PublicApiErrorCode.PayloadTooLarge);
  assert.equal(fixture.publishes.length, 0);
});

test("maps definition/capability absence, command conflict, and private failures", async () => {
  const cases = [
    {
      result: { status: DefinitionCorrelatedMessagePublishStatus.DefinitionNotFound },
      status: 404,
      code: PublicApiErrorCode.NotFound,
    },
    {
      result: { status: DefinitionCorrelatedMessagePublishStatus.CapabilityNotFound },
      status: 404,
      code: PublicApiErrorCode.NotFound,
    },
    {
      result: { status: DefinitionCorrelatedMessagePublishStatus.IdentityConflict },
      status: 409,
      code: PublicApiErrorCode.Conflict,
    },
  ] as const;
  for (const { result, status, code } of cases) {
    const response = await createFixture({ publishResult: result }).routes.handle(
      validPutRequest(),
    );
    assert.equal(response?.status, status);
    assert.equal(await responseCode(response), code);
  }

  for (const error of [
    new DefinitionCorrelatedMessageIntegrityError("private Workflow detail"),
    new Error("private Temporal detail"),
  ]) {
    const recorded = recordingInternalFailures();
    const response = await createFixture({
      publishError: error,
      reportInternalFailure: recorded.reporter,
    }).routes.handle(validPutRequest());
    const body = await response!.text();
    assert.equal(response?.status, 500);
    assert.doesNotMatch(body, /Workflow|Temporal|private/u);
    assert.equal(recorded.reports.length, 1);
    assert.equal(recorded.reports[0]!.error, error);
  }
});

test("reports the caught error, route, method and pathname of a failed publication and a failed discovery", async () => {
  const failure = new Error("private Temporal detail");
  for (const { request, method, url } of [
    { request: validPutRequest(), method: "PUT", url: publicationUrl() },
    { request: new Request(collectionUrl()), method: "GET", url: collectionUrl() },
  ]) {
    const recorded = recordingInternalFailures();
    const response = await createFixture({
      publishError: failure,
      describeError: failure,
      reportInternalFailure: recorded.reporter,
    }).routes.handle(request);

    assert.equal(response?.status, 500);
    assert.deepEqual(await responseJson(response), {
      error: {
        code: PublicApiErrorCode.InternalFailure,
        message: "The correlated Message request could not be completed.",
      },
    });
    assert.deepEqual(recorded.reports, [{
      route: "DefinitionCorrelatedMessageHttpRoutes",
      method,
      path: new URL(url).pathname,
      error: failure,
    }]);
  }
});

test("returns definition absence for capability GET and sanitizes discovery failures", async () => {
  const missing = await createFixture({ describeResult: null }).routes.handle(
    new Request(collectionUrl()),
  );
  assert.equal(missing?.status, 404);
  assert.equal(await responseCode(missing), PublicApiErrorCode.NotFound);

  const drift = new DefinitionCorrelatedMessageIntegrityError("private source drift");
  const recorded = recordingInternalFailures();
  const failed = await createFixture({
    describeError: drift,
    reportInternalFailure: recorded.reporter,
  }).routes.handle(new Request(collectionUrl()));
  assert.equal(failed?.status, 500);
  assert.doesNotMatch(await failed!.text(), /private|drift/u);
  assert.deepEqual(recorded.reports.map((report) => report.error), [drift]);
});

test("an engine that cannot correlate answers 503 correlationUnavailable without its private evidence", async () => {
  const unavailable = new DefinitionCorrelatedMessageUnavailableError("engine.correlationUnavailable", "private evidence");
  for (const response of [
    await createFixture({ describeError: unavailable }).routes.handle(new Request(collectionUrl())),
    await createFixture({ publishError: unavailable }).routes.handle(validPutRequest()),
  ]) {
    assert.equal(response?.status, 503);
    const body = await response!.text();
    assert.equal(JSON.parse(body).error.code, PublicApiErrorCode.CorrelationUnavailable);
    assert.doesNotMatch(body, /private|engine\./u);
  }
});

test("rejects bodies, queries, malformed identities, and unsupported methods", async () => {
  const fixture = createFixture();
  const getWithBody = new Request(collectionUrl(), {
    body: "{}",
    method: "POST",
  });
  Object.defineProperty(getWithBody, "method", { value: "GET" });
  assert.equal(
    (await fixture.routes.handle(getWithBody))?.status,
    400,
  );
  assert.equal(
    (await fixture.routes.handle(new Request(`${collectionUrl()}?private=true`)))?.status,
    400,
  );
  assert.equal(
    (await fixture.routes.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/02/correlated-messages",
    )))?.status,
    400,
  );
  const wrongCollectionMethod = await fixture.routes.handle(new Request(collectionUrl(), {
    method: "PUT",
  }));
  assert.equal(wrongCollectionMethod?.status, 405);
  assert.equal(wrongCollectionMethod?.headers.get("allow"), "GET");
  const wrongPublicationMethod = await fixture.routes.handle(new Request(publicationUrl(), {
    method: "GET",
  }));
  assert.equal(wrongPublicationMethod?.status, 405);
  assert.equal(wrongPublicationMethod?.headers.get("allow"), "PUT");
  assert.equal(
    await fixture.routes.handle(new Request(`${publicationUrl()}/extra`)),
    null,
  );
});

type FixtureOptions = Readonly<{
  reportInternalFailure?: InternalFailureReporter;
  describeResult?: DefinitionCorrelatedMessageCapabilities | null;
  describeError?: unknown;
  publishResult?: DefinitionCorrelatedMessagePublishResult;
  publishError?: unknown;
  operator?: () => Readonly<{ actorId: string }> | null;
}>;

function createFixture(options: FixtureOptions = {}) {
  const describes: DefinitionReference[] = [];
  const publishes: DefinitionCorrelatedMessagePublishCommand[] = [];
  const routes = withTakenErrors(new DefinitionCorrelatedMessageHttpRoutes({
    describe: async (reference) => {
      describes.push(structuredClone(reference));
      if (options.describeError !== undefined) throw options.describeError;
      return structuredClone(
        options.describeResult === undefined ? capabilities : options.describeResult,
      );
    },
    publish: async (command) => {
      publishes.push(structuredClone(command));
      if (options.publishError !== undefined) throw options.publishError;
      return structuredClone(options.publishResult ?? {
        status: DefinitionCorrelatedMessagePublishStatus.Resolved,
        publication,
      });
    },
  }, options.reportInternalFailure ?? unexpectedInternalFailure, options.operator ?? (() => ({ actorId: "olga" }))), () => (body) => decodePublicApiErrorResponse(body, CorrelatedMessageApiErrorCodes));
  return { routes, describes, publishes };
}

function collectionUrl(): string {
  return "http://platform.test/api/v1/definitions/Correlated%2FSettlement/versions/2/correlated-messages";
}

function publicationUrl(): string {
  return `${collectionUrl()}/publications/command%2F42`;
}

function validPutRequest(): Request {
  return putRequest(JSON.stringify(putBody));
}

function putRequest(body: string, url = publicationUrl()): Request {
  return new Request(url, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body,
  });
}

async function responseJson(response: Response | null): Promise<unknown> {
  assert.notEqual(response, null);
  return await response!.json();
}

async function responseCode(response: Response | null): Promise<string> {
  const value = await responseJson(response) as { error: { code: string } };
  return value.error.code;
}

test("a correlated Message is taken under a commandId of 1,024 bytes, and refused under a longer one with a sentence before service entry", async () => {
  const under = (commandId: string) => putRequest(JSON.stringify(putBody), `${collectionUrl()}/publications/${commandId}`);
  const longest = "c".repeat(1_024);
  const fixture = createFixture();
  assert.deepEqual(await responseJson(await fixture.routes.handle(under(longest))), publication);
  const refused = await fixture.routes.handle(under(`${longest}c`));
  assert.equal(refused?.status, 400);
  assert.deepEqual(await responseJson(refused), { error: { code: PublicApiErrorCode.InvalidRequest,
    message: "The commandId takes 1,025 bytes in UTF-8, and at most 1,024 are taken. This request did nothing: send it again under a shorter one." } });
  assert.equal(fixture.publishes.length, 1);
});
