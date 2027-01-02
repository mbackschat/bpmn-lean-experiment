import assert from "node:assert/strict";
import { test } from "node:test";

import {
  MessageStartApiErrorCodes,
  MessageStartPublicationStatus,
  PublicApiErrorCode,
  decodePublicApiErrorResponse,
} from "@bpmn-lean/platform-contracts";
import type {
  InternalFailureReporter,
  MessageStartPublication,
  PutMessageStartPublicationRequest,
} from "@bpmn-lean/platform-contracts";
import {
  HeldStartAddress,
  MessageStartPublicationConflictError,
  MessageStartPublicationDeliveryUnavailableError,
  MessageStartPublicationHttpRoutes,
  MessageStartPublicationIntegrityError,
  MessageStartPublicationNotFoundError,
  MessageStartPublicationProgramChangedError,
  MessageStartPublicationUnregisteredError,
  MessageStartPublicationUnderWayError,
  MessageStartPublicationValidationError,
} from "@bpmn-lean/platform-definitions";
import type {
  PutMessageStartPublicationResult,
} from "@bpmn-lean/platform-definitions";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import { withTakenErrors } from "../../../contracts/test/support/taken-errors.ts";

const messageStart = {
  startEventId: "MessageStart_Order",
  channel: {
    kind: "operationMessage",
    interfaceId: "OrderInterface",
    interfaceOperationId: "SubmitOrder",
    messageId: "OrderSubmitted",
  },
} as const;
const definition = {
  processId: "Process/Message",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "message-start.bpmn",
    sha256: "a".repeat(64),
    byteLength: 256,
    declaredEncoding: null,
    decodedAs: "UTF-8",
  },
  semanticProfile: "bpmn-2.0.2",
  startCapabilities: { messageStarts: [messageStart], timerStarts: [] },
  sourceOverlay: null,
} as const;
const accepted = {
  publicationId: "publication/one",
  definition,
  messageStart,
  status: MessageStartPublicationStatus.Accepted,
  instance: {
    processInstanceId: "semantic-instance-one",
    definition,
  },
} as const satisfies MessageStartPublication;
const pending = {
  ...accepted,
  status: MessageStartPublicationStatus.Pending,
  instance: null,
} as const satisfies MessageStartPublication;
const indeterminate = {
  ...accepted,
  status: MessageStartPublicationStatus.Indeterminate,
  instance: null,
} as const satisfies MessageStartPublication;

test("maps first acceptance, accepted retry, and non-success PUT states exactly", async () => {
  const cases = [
    { result: { created: true, publication: accepted }, status: 201 },
    { result: { created: false, publication: accepted }, status: 200 },
    { result: { created: true, publication: pending }, status: 202 },
    { result: { created: false, publication: indeterminate }, status: 202 },
  ] as const;

  for (const { result, status } of cases) {
    const fixture = createFixture({ putResult: result });
    const response = await fixture.routes.handle(validPutRequest());
    assert.equal(response?.status, status);
    assert.deepEqual(await responseJson(response), result.publication);
    assert.deepEqual(fixture.puts, [{
      publicationId: "publication/one",
      request: putBody,
      actorId: "anna",
    }]);
  }
});

test("returns every public GET state as 200 and returns missing as route-owned 404", async () => {
  for (const publication of [accepted, pending, indeterminate]) {
    const response = await createFixture({ getResult: publication }).routes.handle(
      publicationRequest("GET"),
    );
    assert.equal(response?.status, 200);
    assert.deepEqual(await responseJson(response), publication);
  }

  const missing = await createFixture({ getResult: null }).routes.handle(
    publicationRequest("GET"),
  );
  assert.equal(missing?.status, 404);
  assert.deepEqual(await responseJson(missing), { error: { code: PublicApiErrorCode.NotFound, message:
    "The Message Start publication was not found. If its request was sent, it may still be under way, also at another server. Send the same PUT again, with the same publication ID: that tells what became of it, whereas another ID can start a second instance." } });

  // Nothing failed, so nothing is reported, which the fixture would refuse.
  const underWay = await createFixture({ getError: new MessageStartPublicationUnderWayError() }).routes.handle(publicationRequest("GET"));
  assert.deepEqual([underWay?.status, underWay?.headers.get("retry-after"), await responseCode(underWay)], [503, "5", PublicApiErrorCode.StartUndecided]);
});

test("rejects an oversized streamed publication body before service entry", async () => {
  const fixture = createFixture();
  const stream = new ReadableStream<Uint8Array>({
    start(controller) {
      controller.enqueue(new Uint8Array(7_169));
      controller.close();
    },
  });
  const init = {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: stream,
    duplex: "half",
  } satisfies RequestInit & { duplex: "half" };

  const response = await fixture.routes.handle(new Request(publicationUrl(), init));

  assert.equal(response?.status, 413);
  assert.equal(await responseCode(response), PublicApiErrorCode.PayloadTooLarge);
  assert.equal(fixture.puts.length, 0);
});

test("rejects malformed, unsupported, and query PUT input before service entry", async () => {
  const cases = [
    { request: putRequest("{"), status: 400 },
    { request: putRequest("{}"), status: 400 },
    { request: putRequest(JSON.stringify({ ...putBody, extra: true })), status: 400 },
    {
      request: putRequest(
        JSON.stringify(putBody).replace(
          '"processId":"Process/Message"',
          '"processId":"Other","\\u0070rocessId":"Process/Message"',
        ),
      ),
      status: 400,
    },
    {
      request: publicationRequest("PUT", {
        headers: { "content-type": "application/json" },
      }),
      status: 400,
    },
    {
      request: publicationRequest("PUT", {
        headers: { "content-type": "application/json" },
        body: new Uint8Array([0xff]),
      }),
      status: 400,
    },
    {
      request: publicationRequest("PUT", {
        headers: { "content-type": "text/plain" },
        body: JSON.stringify(putBody),
      }),
      status: 415,
    },
    {
      request: publicationRequest("PUT", {
        headers: {
          "content-type": "application/json",
          "content-length": "7169",
        },
        body: "{}",
      }),
      status: 413,
    },
    {
      request: putRequest(JSON.stringify(putBody), `${publicationUrl()}?latest=true`),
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

test("a publication takes a business key of 1 to 255 characters and says of any other what is wrong", async () => {
  // A client that writes JSON in ASCII alone sends such a character as an escape of twelve bytes.
  const escaped = JSON.stringify({ ...putBody, businessKey: "KEY" }).replace("KEY", "\\ud83d\\ude80".repeat(255));
  for (const body of [JSON.stringify({ ...putBody, businessKey: " 4711 " }), escaped]) {
    const fixture = createFixture();
    assert.equal((await fixture.routes.handle(putRequest(body)))?.status, 201);
    assert.deepEqual(fixture.puts.map(({ request }) => request), [JSON.parse(body)]);
  }
  for (const businessKey of ["", "x".repeat(256), 4711, null]) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(putRequest(JSON.stringify({ ...putBody, businessKey })));
    assert.equal(response?.status, 422);
    assert.deepEqual(await responseJson(response), { error: {
      code: PublicApiErrorCode.InvalidRequest, message: "The business key must have 1 to 255 characters. Leave it out for an instance without one.",
    } });
    assert.deepEqual(fixture.puts, []);
  }
});

test("maps changed-target conflict and all private failures without evidence leakage", async () => {
  const cases = [
    {
      error: new MessageStartPublicationConflictError(HeldStartAddress.OtherStart),
      status: 409,
      code: PublicApiErrorCode.Conflict,
    },
    {
      error: new MessageStartPublicationNotFoundError(putBody.definition),
      status: 404,
      code: PublicApiErrorCode.NotFound,
    },
    {
      error: new MessageStartPublicationValidationError("private admission evidence"),
      status: 422,
      code: PublicApiErrorCode.InvalidRequest,
    },
    {
      error: new MessageStartPublicationProgramChangedError("The version is registered with other files."),
      status: 422,
      code: PublicApiErrorCode.InvalidRequest,
    },
    {
      error: new MessageStartPublicationUnregisteredError(),
      status: 422,
      code: PublicApiErrorCode.InvalidRequest,
    },
    {
      error: new MessageStartPublicationIntegrityError("private Workflow identity drift"),
      status: 500,
      code: PublicApiErrorCode.InternalFailure,
    },
    {
      error: new MessageStartPublicationDeliveryUnavailableError(),
      status: 503,
      code: PublicApiErrorCode.StartUndecided,
    },
    {
      error: new Error("private Temporal connection detail"),
      status: 500,
      code: PublicApiErrorCode.InternalFailure,
    },
  ] as const;

  for (const { error, status, code } of cases) {
    const recorded = recordingInternalFailures();
    const response = await createFixture({
      putError: error,
      reportInternalFailure: recorded.reporter,
    }).routes.handle(validPutRequest());
    assert.equal(response?.status, status);
    const body = await response!.text();
    assert.equal((JSON.parse(body) as { error: { code: string } }).error.code, code);
    assert.equal(/host\.deployment\.programChanged.*registered with other files/u.test(body), error instanceof MessageStartPublicationProgramChangedError);
    assert.doesNotMatch(body, /Temporal|Workflow|admission evidence|identity drift/u);
    assert.deepEqual(
      recorded.reports.map((report) => report.error),
      status >= 500 ? [error] : [],
    );
    assert.equal(response?.headers.get("retry-after"), status === 503 ? "5" : null);
  }
});

test("a conflict says what the identity names and what to do about it", async () => {
  for (const [held, told] of [
    [HeldStartAddress.OtherStart, "This publication ID was already used with different details or by another person. You can't add or change a business key by retrying. This request started nothing. To retry your own start, send its original details. Use a new publication ID only if you want to start another instance."],
    [HeldStartAddress.OtherDefinition, "This publication ID belongs to a start made when this version number had another file, semantic profile or overlay. This request started nothing. Use a new publication ID only if you want to start another instance."],
    [HeldStartAddress.OtherPerson, "This publication ID was already used by another person. This request started nothing. The start made with it stays as it is. If it was yours under another name, give the operations group this ID. Use a new publication ID only if you want to start another instance."],
    [HeldStartAddress.Gone, "This publication ID belongs to an earlier start that the engine no longer keeps. This request started nothing. Use a new publication ID only if you want to start another instance."],
  ] as const) {
    const response = await createFixture({ putError: new MessageStartPublicationConflictError(held) }).routes.handle(validPutRequest());
    assert.equal(response?.status, 409);
    assert.equal((JSON.parse(await response!.text()) as { error: { message: string } }).error.message, told);
  }
});

test("reports the caught error, route, method and pathname of a failed publication read", async () => {
  const failure = new Error("private Temporal connection detail");
  const recorded = recordingInternalFailures();

  const response = await createFixture({
    getError: failure,
    reportInternalFailure: recorded.reporter,
  }).routes.handle(new Request(publicationUrl()));

  assert.equal(response?.status, 500);
  assert.deepEqual(await responseJson(response), {
    error: {
      code: PublicApiErrorCode.InternalFailure,
      message: "The Message Start publication request could not be completed.",
    },
  });
  assert.deepEqual(recorded.reports, [{
    route: "MessageStartPublicationHttpRoutes",
    method: "GET",
    path: new URL(publicationUrl()).pathname,
    error: failure,
  }]);
});

test("rejects GET input, malformed identities, and every unsupported operation", async () => {
  const fixture = createFixture();
  assert.equal(
    (await fixture.routes.handle(new Request(publicationUrl(), {
      headers: { "content-type": "application/json" },
    })))?.status,
    400,
  );
  assert.equal(
    (await fixture.routes.handle(new Request(`${publicationUrl()}?private=true`)))?.status,
    400,
  );
  for (const url of [
    "http://platform.test/api/v1/message-start-publications/",
    "http://platform.test/api/v1/message-start-publications/%FF",
  ]) {
    assert.equal((await fixture.routes.handle(new Request(url)))?.status, 400, url);
  }
  for (const method of ["POST", "DELETE", "PATCH"] as const) {
    const response = await fixture.routes.handle(publicationRequest(method));
    assert.equal(response?.status, 405, method);
    assert.equal(response?.headers.get("allow"), "GET, PUT", method);
  }
  assert.equal(fixture.puts.length, 0);
});

test("claims only the global publication item route", async () => {
  const routes = createFixture().routes;
  assert.equal(
    await routes.handle(new Request(
      "http://platform.test/api/v1/message-start-publications",
    )),
    null,
  );
  assert.equal(
    await routes.handle(new Request(
      "http://platform.test/api/v1/message-start-publications/one/extra",
    )),
    null,
  );
  assert.equal(
    await routes.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/1",
    )),
    null,
  );
});

type FixtureOptions = Readonly<{
  reportInternalFailure?: InternalFailureReporter;
  putResult?: PutMessageStartPublicationResult;
  putError?: unknown;
  getResult?: MessageStartPublication | null;
  getError?: unknown;
}>;

function createFixture(options: FixtureOptions = {}): Readonly<{
  routes: MessageStartPublicationHttpRoutes;
  puts: Array<Readonly<{
    publicationId: string;
    request: PutMessageStartPublicationRequest;
    actorId: string | null | undefined;
  }>>;
}> {
  const puts: Array<Readonly<{
    publicationId: string;
    request: PutMessageStartPublicationRequest;
    actorId: string | null | undefined;
  }>> = [];
  const routes = withTakenErrors(new MessageStartPublicationHttpRoutes({
    put: async (publicationId, request, actorId) => {
      puts.push({ publicationId, request: structuredClone(request), actorId });
      if (options.putError !== undefined) {
        throw options.putError;
      }
      return structuredClone(
        options.putResult ?? { created: true, publication: accepted },
      );
    },
    get: async () => {
      if (options.getError !== undefined) {
        throw options.getError;
      }
      return structuredClone(
        options.getResult === undefined ? accepted : options.getResult,
      );
    },
  }, options.reportInternalFailure ?? unexpectedInternalFailure, () => "anna"), () => (body) => decodePublicApiErrorResponse(body, MessageStartApiErrorCodes));
  return { routes, puts };
}

const putBody = {
  definition: {
    processId: definition.processId,
    version: definition.version,
  },
  messageStart,
} as const satisfies PutMessageStartPublicationRequest;

test("refuses noncanonical Message Start version tokens before publication service entry", async () => {
  for (const token of ["-1", "1.0000000000000001", "9007199254740991.1", "1e-400", "1e400", "2.0", "2e0", "-0", "9007199254740992", "9007199254740993"]) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(putRequest(JSON.stringify(putBody).replace('"version":2', `"version":${token}`)));
    assert.equal(response?.status, 400, token);
    assert.equal(fixture.puts.length, 0, token);
  }
  const control = createFixture();
  assert.equal((await control.routes.handle(validPutRequest()))?.status, 201);
  assert.equal(control.puts.length, 1);
});

function validPutRequest(): Request {
  return putRequest(JSON.stringify(putBody));
}

function putRequest(body: string, url: string = publicationUrl()): Request {
  return new Request(url, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body,
  });
}

function publicationRequest(
  method: string,
  init: Omit<RequestInit, "method"> = {},
): Request {
  return new Request(publicationUrl(), { ...init, method });
}

function publicationUrl(): string {
  return "http://platform.test/api/v1/message-start-publications/publication%2Fone";
}

async function responseJson(response: Response | null): Promise<unknown> {
  assert.notEqual(response, null);
  return response!.json();
}

async function responseCode(response: Response | null): Promise<string> {
  const body = await responseJson(response) as { error: { code: string } };
  return body.error.code;
}

test("a publication is taken under a publicationId of 1,024 bytes, refused under a longer one with a sentence, and read under any", async () => {
  const under = (publicationId: string) => `http://platform.test/api/v1/message-start-publications/${publicationId}`;
  const longest = "p".repeat(1_024);
  const fixture = createFixture();
  assert.equal((await fixture.routes.handle(putRequest(JSON.stringify(putBody), under(longest))))?.status, 201);
  const refused = await fixture.routes.handle(putRequest(JSON.stringify(putBody), under(`${longest}p`)));
  assert.equal(refused?.status, 400);
  assert.deepEqual(await responseJson(refused), { error: { code: PublicApiErrorCode.InvalidRequest,
    message: "The publicationId takes 1,025 bytes in UTF-8, and at most 1,024 are taken. This request did nothing: send it again under a shorter one." } });
  assert.equal(fixture.puts.length, 1);
  assert.equal((await fixture.routes.handle(new Request(under(`${longest}p`))))?.status, 200);
});
