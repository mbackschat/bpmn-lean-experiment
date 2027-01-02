import assert from "node:assert/strict";
import { test } from "node:test";

import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import {
  DefinitionStartApiErrorCodes,
  ProcessInstanceStartStatus,
  PublicApiErrorCode,
  decodePublicApiErrorResponse,
  undecidedStartRetrySeconds,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import {
  DefinitionCompilationStatus,
  DefinitionStartDescriptionStatus,
  DefinitionStartReadinessStatus,
  definitionStartAddressTakenCode,
  DefinitionStartStatus as EngineDefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  DefinitionCompiler,
  DefinitionVersionRegistrar,
  DefinitionStartDescriptionResult,
  DefinitionVersionStarter,
} from "@bpmn-lean/platform-engine-gateway";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionDeploymentService,
  DefinitionHttpRoutes,
  DefinitionStartFailingError,
  DefinitionStartUndecidedError,
  DefinitionStartService,
  InMemoryConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionCallRepository,
  DefinitionHistoryDaysRepository,
  DefinitionNumberRepository,
  DefinitionEngineRegistrationRepository,
  DefinitionRepository,
  ExactArtifactStore,
  NewDefinitionMetadata,
} from "@bpmn-lean/platform-definitions";
import { registeringEngine } from "./support/engine-registration.ts";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import { testDeployment } from "./support/direct-start-host.ts";
import { noCalls } from "./support/no-calls.ts";
import { withTakenErrors } from "../../../contracts/test/support/taken-errors.ts";

const bytes = new TextEncoder().encode("<exact-process/>");
const storedDefinition = {
  processId: "Process/One",
  version: 1,
  source: {
    kind: "bpmnSource",
    id: "uploaded.bpmn",
    sha256: "a".repeat(64),
    byteLength: bytes.byteLength,
    declaredEncoding: null,
    decodedAs: "UTF-8",
  },
  semanticProfile: "test/profile",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const satisfies DefinitionMetadata;

const prepareFailure = new Error("private prepare detail");

const StartBehavior = {
  Started: "started",
  Rejected: "rejected",
  IntegrityFailure: "integrityFailure",
  PrepareThrow: "prepareThrow",
  Throw: "throw",
  AddressTaken: "addressTaken",
} as const;

type StartBehavior = typeof StartBehavior[keyof typeof StartBehavior];

test("starts an exact definition version and returns only the public instance identity", async () => {
  const fixture = createFixture();
  const command = {
    initialVariables: [{
      name: "DataObject_InputItems",
      value: { kind: "stringList", value: ["contract", "invoice", "receipt"] },
    }],
  } as const;

  const response = await fixture.routes.handle(startRequest(command));

  assert.equal(response?.status, 201);
  assert.equal(response?.headers.get("content-type"), "application/json; charset=utf-8");
  assert.deepEqual(await responseJson(response), {
    status: ProcessInstanceStartStatus.Started,
    contentCompared: true,
    instance: {
      processInstanceId: "public-instance-1",
      definition: storedDefinition,
    },
  });
  assert.equal(fixture.repositoryGets, 1);
  assert.equal(fixture.startCalls, 1);
  assert.deepEqual(fixture.initialVariableCalls, [command.initialVariables]);
});

test("a start takes a business key of up to 255 characters, and refuses an empty or longer one with a sentence before the engine is asked", async () => {
  for (const businessKey of ["7", "K".repeat(255)]) {
    assert.equal((await createFixture(StartBehavior.Started).routes.handle(startRequest({ initialVariables: [], businessKey })))?.status, 201);
  }
  for (const businessKey of ["", "K".repeat(256)]) {
    const fixture = createFixture(StartBehavior.Started);
    const response = await fixture.routes.handle(startRequest({ initialVariables: [], businessKey }));
    assert.equal(response?.status, 422);
    assert.deepEqual(await responseJson(response), { error: {
      code: PublicApiErrorCode.InvalidRequest,
      message: "The business key must have 1 to 255 characters. Leave it out for an instance without one.",
    } });
    assert.equal(fixture.startCalls, 0);
  }
});

test("maps pre-start rejection to 422 with the exact definition and opaque failure", async () => {
  const fixture = createFixture(StartBehavior.Rejected);

  const response = await fixture.routes.handle(startRequest());

  assert.equal(response?.status, 422);
  assert.deepEqual(await responseJson(response), {
    status: ProcessInstanceStartStatus.Rejected,
    definition: storedDefinition,
    failure: {
      code: "unsupportedHostShape",
      evidence: "bounded opaque evidence",
    },
  });
});

test("a start the engine fails to carry on is told as such, and the cause goes to the internal report alone", async () => {
  const internal = recordingInternalFailures();
  const failing = new DefinitionStartFailingError(storedDefinition, { cause: new Error("private engine detail") });
  const refused = async (): Promise<never> => { throw failing; };
  const routes = withTakenErrors(new DefinitionHttpRoutes(
    {} as DefinitionDeploymentService,
    { start: refused } as unknown as DefinitionStartService,
    { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_000, reportInternalFailure: internal.reporter },
  ), () => (body) => decodePublicApiErrorResponse(body, DefinitionStartApiErrorCodes));

  const response = await routes.handle(startRequest({ initialVariables: [] }));

  assert.equal(response?.status, 503, "the outcome is open, so the same start may be sent again");
  assert.deepEqual(await responseJson(response), { error: {
    code: PublicApiErrorCode.StartFailing,
    message: "The engine has this start and failed at least five times in a row to carry it on. It keeps trying by itself.",
  } });
  assert.equal(internal.reports[0]?.error, failing);
});

test("a start whose outcome is open has a code of its own, tells to repeat the same request and when, and is no internal failure", async () => {
  const internal = recordingInternalFailures();
  const undecided = new DefinitionStartUndecidedError(storedDefinition, { cause: new Error("private engine detail") });
  const refused = async (): Promise<never> => { throw undecided; };
  const routes = withTakenErrors(new DefinitionHttpRoutes(
    {} as DefinitionDeploymentService,
    { start: refused } as unknown as DefinitionStartService,
    { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_000, reportInternalFailure: internal.reporter },
  ), () => (body) => decodePublicApiErrorResponse(body, DefinitionStartApiErrorCodes));

  const response = await routes.handle(startRequest({ initialVariables: [] }));

  assert.equal(response?.status, 503);
  assert.equal(response.headers.get("retry-after"), String(undecidedStartRetrySeconds));
  assert.deepEqual(await responseJson(response), { error: {
    code: PublicApiErrorCode.StartUndecided,
    message: "It cannot be confirmed yet whether the instance was started; it may already exist. Wait, then repeat this request to exactly the same URL with the same body: that cannot create a second instance. Another version or another startId can.",
  } });
  assert.deepEqual(internal.reports, []);
});

test("returns 404 for an unknown exact version without entering engine start", async () => {
  const fixture = createFixture(StartBehavior.Started, []);

  const response = await fixture.routes.handle(startRequest());

  assert.equal(response?.status, 404);
  assert.equal(fixture.startCalls, 0);
  assert.equal(
    (await responseJson(response) as { error: { code: string } }).error.code,
    PublicApiErrorCode.NotFound,
  );
});

test("rejects query, missing or wrong media type, and malformed claimed length before service entry", async () => {
  const cases = [
    { request: startRequest({ initialVariables: [] }, `${startUrl()}?unexpected=1`), status: 400 },
    { request: new Request(startUrl(), { method: "PUT" }), status: 415 },
    new Request(startUrl(), {
      method: "PUT",
      headers: { "content-type": "text/plain" },
      body: '{"initialVariables":[]}',
    }),
    { request: new Request(startUrl(), {
      method: "PUT",
      headers: { "content-type": "application/json", "content-length": "invalid" },
      body: '{"initialVariables":[]}',
    }), status: 400 },
  ];
  for (const candidate of cases) {
    const { request, status } = candidate instanceof Request
      ? { request: candidate, status: 415 }
      : candidate;
    const fixture = createFixture();
    const response = await fixture.routes.handle(request);
    assert.equal(response?.status, status, request.url);
    assert.equal(fixture.repositoryGets, 0, request.url);
    assert.equal(fixture.startCalls, 0, request.url);
  }
});

test("rejects malformed chunked JSON and recursively invalid commands before service entry", async () => {
  const fixture = createFixture();
  const stream = new ReadableStream<Uint8Array>({
    start(controller) {
      controller.enqueue(new TextEncoder().encode('{"initialVariables":['));
      controller.close();
    },
  });
  const init = {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: stream,
    duplex: "half",
  } satisfies RequestInit & { duplex: "half" };

  const response = await fixture.routes.handle(new Request(startUrl(), init));

  assert.equal(response?.status, 400);
  assert.equal(fixture.repositoryGets, 0);
  assert.equal(fixture.startCalls, 0);

  const invalid = await fixture.routes.handle(startRequest({
    initialVariables: [{ name: "input", value: { kind: "integer", value: "1" } }],
  }));
  assert.equal(invalid?.status, 422);
  assert.equal(fixture.repositoryGets, 0);
  assert.equal(fixture.startCalls, 0);
});

test("refuses raw noncanonical start integers before typed command decoding", async () => {
  for (const token of ["-9007199254740992", "1.0000000000000001", "9007199254740991.1", "1e-400", "1e400", "1.0", "1e1", "-0", "9007199254740992", "9007199254740993"]) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(new Request(startUrl(), {
      method: "PUT", headers: { "content-type": "application/json" },
      body: `{"initialVariables":[{"name":"input","value":{"kind":"integer","value":${token}}}]}`,
    }));
    assert.equal(response?.status, 400, token);
    assert.equal(fixture.repositoryGets, 0, token);
    assert.equal(fixture.startCalls, 0, token);
  }
  // Every numeral in the closed command is a wire integer, so a noncanonical number refuses as transport
  // even at a position whose typed decoder would reject any number (contracts README, exact scalar boundary).
  const positioned = createFixture();
  const refused = await positioned.routes.handle(new Request(startUrl(), {
    method: "PUT", headers: { "content-type": "application/json" },
    body: '{"initialVariables":[{"name":"input","value":{"kind":"string","value":1.5}}]}',
  }));
  assert.equal(refused?.status, 400);
  assert.match(JSON.stringify(await refused?.json()), /canonical safe integers, below zero only as an Integer value/u);
  assert.equal(positioned.startCalls, 0);
  const control = createFixture();
  const response = await control.routes.handle(startRequest({
    initialVariables: [{ name: "input", value: { kind: "integer", value: 1 } }],
  }));
  assert.equal(response?.status, 201);
  assert.equal(control.startCalls, 1);
  const negative = createFixture();
  const started = await negative.routes.handle(startRequest({
    initialVariables: [{ name: "input", value: { kind: "integer", value: -1 } }],
  }));
  assert.equal(started?.status, 201);
  assert.equal(negative.startCalls, 1);
});

test("requires a nonempty start-command body", async () => {
  const fixture = createFixture();
  const stream = new ReadableStream<Uint8Array>({
    start(controller) {
      controller.close();
    },
  });
  const init = {
    method: "PUT",
    headers: { "content-type": "application/json", "content-length": "0" },
    body: stream,
    duplex: "half",
  } satisfies RequestInit & { duplex: "half" };

  const response = await fixture.routes.handle(new Request(startUrl(), init));

  assert.equal(response?.status, 400);
  assert.equal(fixture.startCalls, 0);
});

test("returns Allow PUT for every wrong method on the recognized start path", async () => {
  for (const method of ["GET", "POST", "DELETE"] as const) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(new Request(startUrl(), { method }));
    assert.equal(response?.status, 405, method);
    assert.equal(response?.headers.get("allow"), "PUT", method);
    assert.equal(fixture.repositoryGets, 0, method);
  }
});

test("rejects malformed references and leaves unknown paths unclaimed", async () => {
  const invalidUrls = [
    "http://platform.test/api/v1/definitions//versions/1/starts/once",
    "http://platform.test/api/v1/definitions/%FF/versions/1/starts/once",
    "http://platform.test/api/v1/definitions/Process/versions/0/starts/once",
    "http://platform.test/api/v1/definitions/Process/versions/1.5/starts/once",
    "http://platform.test/api/v1/definitions/Process/versions/9007199254740992/starts/once",
    "http://platform.test/api/v1/definitions/Process/versions/1/starts/",
    "http://platform.test/api/v1/definitions/Process/versions/1/starts/%FF",
  ];
  for (const url of invalidUrls) {
    const fixture = createFixture();
    const response = await fixture.routes.handle(startRequest({ initialVariables: [] }, url));
    assert.equal(response?.status, 400, url);
    assert.equal(fixture.repositoryGets, 0, url);
  }
  const fixture = createFixture();
  assert.equal(
    await fixture.routes.handle(new Request(
      "http://platform.test/api/v1/definitions/Process/versions/1/run",
      { method: "PUT" },
    )),
    null,
  );
});

test("tells a start the engine gave no answer to as open, damaged data as a failure, and private detail of neither", async () => {
  for (const [behavior, status, reports] of [[StartBehavior.Throw, 503, 0], [StartBehavior.IntegrityFailure, 500, 1]] as const) {
    const recorded = recordingInternalFailures();
    const fixture = createFixture(behavior, [storedDefinition], recorded.reporter);
    const response = await fixture.routes.handle(startRequest());
    assert.equal(response?.status, status, behavior);
    assert.doesNotMatch(
      await response!.text(),
      /private start detail|bounded opaque evidence|sha256/u,
      behavior,
    );
    assert.equal(recorded.reports.length, reports, behavior);
  }
});

test("reports the caught start failure with the start route's route, method and pathname", async () => {
  const recorded = recordingInternalFailures();
  const fixture = createFixture(StartBehavior.PrepareThrow, [storedDefinition], recorded.reporter);

  const response = await fixture.routes.handle(startRequest());

  assert.equal(response?.status, 500);
  assert.deepEqual(await responseJson(response), {
    error: {
      code: PublicApiErrorCode.InternalFailure,
      message: "The definition request could not be completed.",
    },
  });
  assert.deepEqual(recorded.reports, [{
    route: "DefinitionHttpRoutes",
    method: "PUT",
    path: "/api/v1/definitions/Process%2FOne/versions/1/starts/once",
    error: prepareFailure,
  }]);
});

test("a start whose address another one holds is a conflict that says what the identity names and what to do about it", async () => {
  const { processId, semanticProfile, version, source } = storedDefinition;
  const holding = (other: Readonly<{ sourceSha256?: string; semanticProfile?: string }>) =>
    ({ status: DefinitionStartDescriptionStatus.Divergent, held: { processId, semanticProfile, sourceOverlay: null, version, sourceSha256: source.sha256, ...other } });
  const { routes } = createFixture(StartBehavior.AddressTaken, [storedDefinition], unexpectedInternalFailure, [
    holding({}), { status: DefinitionStartDescriptionStatus.Divergent },
    holding({ sourceSha256: "c".repeat(64) }), holding({ semanticProfile: "another-profile" }), { status: DefinitionStartDescriptionStatus.Missing },
  ]);
  const onlyForAnother = "This request started nothing. Use a new start ID only if you want to start another instance.";
  const otherDetails = "was already used with different details or by another person. You can't add or change a business key by retrying. This request started nothing. To retry your own start, send its original details. Use a new start ID only if you want to start another instance.";
  for (const told of [
    `This start ID ${otherDetails}`,
    `This start ID ${otherDetails}`,
    `This start ID belongs to a start made when this version number had another file, semantic profile or overlay. ${onlyForAnother}`,
    `This start ID belongs to a start made when this version number had another file, semantic profile or overlay. ${onlyForAnother}`,
    `This start ID belongs to an earlier start that the engine no longer keeps. ${onlyForAnother}`,
  ]) {
    const response = await routes.handle(startRequest({ initialVariables: [] }));
    assert.equal(response?.status, 409);
    assert.equal((JSON.parse(await response!.text()) as { error: { message: string } }).error.message, told);
  }
});

function createFixture(
  behavior: StartBehavior = StartBehavior.Started,
  definitions: ReadonlyArray<DefinitionMetadata> = [storedDefinition],
  reportInternalFailure: InternalFailureReporter = unexpectedInternalFailure,
  descriptions: DefinitionStartDescriptionResult[] = [],
): Readonly<{
  repositoryGets: number;
  routes: DefinitionHttpRoutes;
  startCalls: number;
  initialVariableCalls: unknown[];
}> {
  let repositoryGets = 0;
  const repository: DefinitionRepository & DefinitionEngineRegistrationRepository & DefinitionNumberRepository & DefinitionCallRepository & DefinitionHistoryDaysRepository = {
    storedNumbers: async () => { throw new Error("deployment is outside this fixture"); },
    allocateAt: async () => { throw new Error("deployment is outside this fixture"); },
    allocateNext: async (_metadata: NewDefinitionMetadata) => {
      throw new Error("deployment is outside this fixture");
    },
    listLatest: async () => [],
    decisionFiles: async () => [], historyDays: async () => null, decisionsElsewhere: async () => [], listVersions: async () => [],
    engineRegistration: async () => { throw new Error("the search is outside this fixture"); },
    hasRegisteredVersion: async () => true,
    ...noCalls,
    listPendingEngineRegistrations: async () => {
      throw new Error("deployment is outside this fixture");
    },
    recordEngineRegistration: async () => {
      throw new Error("deployment is outside this fixture");
    },
    get: async (reference) => {
      repositoryGets += 1;
      return definitions.find(
        (candidate) =>
          candidate.processId === reference.processId &&
          candidate.version === reference.version,
      ) ?? null;
    },
  };
  const artifacts: ExactArtifactStore = {
    put: async () => ({ status: ArtifactPutStatus.Stored }),
    get: async () => Uint8Array.from(bytes),
  };
  let startCalls = 0;
  const initialVariableCalls: unknown[] = [];
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async (request) => {
      startCalls += 1;
      initialVariableCalls.push(structuredClone(request.initialVariables));
      if (behavior === StartBehavior.PrepareThrow) {
        throw prepareFailure;
      }
      const common = {
        source: { ...storedDefinition.source },
        definition: {
        sourceOverlay: null,
          processId: storedDefinition.processId,
          semanticProfile: storedDefinition.semanticProfile,
        },
      } as const;
      switch (behavior) {
        case StartBehavior.Started:
        case StartBehavior.Throw:
        case StartBehavior.AddressTaken:
          return {
            status: EngineDefinitionStartStatus.Admitted,
            ...common,
            processInstanceId: request.processInstanceId,
            locator: "private-direct-locator",
            intent: {
              protocol: "bpmn-direct-start-v1",
              intentSha256: "b".repeat(64),
            },
            deployment: testDeployment,
          };
        case StartBehavior.Rejected:
          return {
            status: EngineDefinitionStartStatus.Rejected,
            ...common,
            failure: {
              code: "unsupportedHostShape",
              evidence: "bounded opaque evidence",
            },
          };
        case StartBehavior.IntegrityFailure:
          return {
            status: EngineDefinitionStartStatus.IntegrityFailure,
            ...common,
            failure: {
              code: "sourceIdentityDrift",
              evidence: "bounded opaque evidence",
            },
          };
        default:
          throw new Error("unreachable throw behavior");
      }
    },
    readyDefinitionVersionStart: async (request) => ({
      status: DefinitionStartReadinessStatus.Ready,
      send: async () => {
        if (behavior === StartBehavior.Throw) {
          throw new Error("private start detail");
        }
        if (behavior === StartBehavior.AddressTaken) {
          return {
            status: EngineDefinitionStartStatus.IntegrityFailure,
            source: { ...storedDefinition.source },
            definition: { sourceOverlay: null, processId: storedDefinition.processId, semanticProfile: storedDefinition.semanticProfile },
            processInstanceId: request.processInstanceId,
            failure: { code: definitionStartAddressTakenCode, evidence: "bounded opaque evidence" },
          };
        }
        return {
          status: EngineDefinitionStartStatus.Started,
          source: { ...storedDefinition.source },
          definition: {
          sourceOverlay: null,
            processId: storedDefinition.processId,
            semanticProfile: storedDefinition.semanticProfile,
          },
          processInstanceId: request.processInstanceId,
        };
      },
    }),
    describeDefinitionVersionStart: async () => descriptions.shift() ?? { status: DefinitionStartDescriptionStatus.Unavailable },
    startDefinitionVersion: async () => {
      throw new Error("legacy direct start must not be used");
    },
  };
  const compiler: DefinitionCompiler & DefinitionVersionRegistrar = {
    ...registeringEngine(),
    compileDefinition: async () => ({
      status: DefinitionCompilationStatus.Accepted,
      source: { ...storedDefinition.source },
      diagnostics: [],
      notices: [],
      historyDays: { kind: "none" },
      timerStartSchedule: null,
      userTasks: [],
      resources: [],
      definition: {
      sourceOverlay: null,
        processId: storedDefinition.processId,
        semanticProfile: storedDefinition.semanticProfile,
      },
      startCapabilities: { messageStarts: [], timerStarts: [] },
    }),
  };
  const deployment = new DefinitionDeploymentService(
    compiler,
    artifacts,
    repository,
  );
  const start = new DefinitionStartService(
    starter,
    artifacts,
    repository,
    () => "public-instance-1",
    new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: new InMemoryConfirmedProcessInstanceRepository(),
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    }),
  );
  const routes = withTakenErrors(new DefinitionHttpRoutes(
    deployment,
    start,
    { operator: () => ({ actorId: "olga" }), maxSourceBytes: 128, reportInternalFailure },
  ), () => (body) => decodePublicApiErrorResponse(body, DefinitionStartApiErrorCodes));
  return {
    get repositoryGets() {
      return repositoryGets;
    },
    routes,
    initialVariableCalls,
    get startCalls() {
      return startCalls;
    },
  };
}

function startUrl(): string {
  return "http://platform.test/api/v1/definitions/Process%2FOne/versions/1/starts/once";
}

function startRequest(
  command: unknown = { initialVariables: [] },
  url = startUrl(),
): Request {
  return new Request(url, {
    method: "PUT",
    headers: { "content-type": "application/json" },
    body: JSON.stringify(command),
  });
}

async function responseJson(response: Response | null): Promise<unknown> {
  assert.ok(response !== null);
  return await response.json();
}

test("a start is taken under a startId of 1,024 bytes, and refused under a longer one with a sentence before the engine is asked", async () => {
  const under = (startId: string) => startRequest({ initialVariables: [] }, startUrl().replace(/[^/]*$/u, startId));
  const longest = "s".repeat(1_024);
  assert.equal((await createFixture(StartBehavior.Started).routes.handle(under(longest)))?.status, 201);
  const fixture = createFixture(StartBehavior.Started);
  const refused = await fixture.routes.handle(under(`${longest}s`));
  assert.equal(refused?.status, 400);
  assert.deepEqual(await responseJson(refused), { error: { code: PublicApiErrorCode.InvalidRequest,
    message: "The startId takes 1,025 bytes in UTF-8, and at most 1,024 are taken. This request did nothing: send it again under a shorter one." } });
  assert.equal(fixture.startCalls, 0);
});
