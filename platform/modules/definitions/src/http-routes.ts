import {
  DefinitionDeployStatus,
  ProcessInstanceStartStatus,
  InstanceDeletedError,
  PublicApiErrorCode,
  deletedInstanceWords,
  reportInternalFailure,
  undecidedStartRetrySeconds,
} from "@bpmn-lean/platform-contracts";
import type {
  AdmissionDiagnostic,
  CalledDefinitionResponse,
  DefinitionDecisionFilesResponse,
  DefinitionDeployResult,
  DefinitionListResponse,
  DefinitionNoticesResponse,
  DefinitionVersionListResponse,
  DeploymentNotice,
  InternalFailureReporter,
  LostDefinitionVersionsResponse,
  ProcessInstanceStartResult,
  ResolvedBpmnDiagramPresentation,
} from "@bpmn-lean/platform-contracts";

import { LayoutLimit, LayoutUnsupportedError } from "@bpmn-lean/platform-bpmn-definition-projection";
import { DefinitionDrawingUnusableError } from "./definition-presentation-contracts.js";
import {
  definitionDecisionFilesDriftCode, definitionDeploymentsFullCode, definitionMessageNameTakenCode, definitionStoredFileUnfitCodes, engineDeploymentCapacity,
} from "@bpmn-lean/platform-engine-gateway";

import {
  DefinitionCallsUnfitError,
  DefinitionDeploymentStatus,
  DefinitionEngineRegistrationError,
  DefinitionEngineVersionsUntoldError,
  DefinitionNotRestorableError,
  DefinitionStartFailingError,
  DefinitionStartUndecidedError,
  KeptBackStart,
  StartKeptBackError,
  DefinitionVersionPendingError,
  DefinitionVersionStartStatus,
  versionReplacedCode,
} from "./contracts.js";
import type {
  DefinitionDeploymentResult,
  DefinitionDiagnostic,
  DefinitionNotice,
  DefinitionReference,
  DefinitionVersionStartResult,
} from "./contracts.js";
import { DefinitionCallersCursorError } from "./definition-calls.js";
import { unansweredCorrelatedMessage } from "./definition-correlated-message-http-routes.js";
import type { DefinitionDeploymentService } from "./definition-deployment-service.js";
import { keptBackWords, populationWords, withPopulationWords } from "./engine-population-words.js";
import { unansweredMessageStart } from "./message-start-publication-http-routes.js";
import { pendingVersionWords } from "./pending-version-words.js";
import { readDefinitionDeploymentBody } from "./http-deployment-request.js";
import { readDefinitionVersionStartCommand } from "./definition-start-http-request.js";
import {
  toPublicDefinition,
  toPublicSource,
} from "./definition-public-values.js";
import {
  errorResponse,
  jsonResponse,
  methodNotAllowed,
  requireNoQuery,
} from "./definition-http-responses.js";
import type { DefinitionStartService } from "./definition-start-service.js";
import { heldStartMessage } from "./held-start-message.js";
import {
  decodeDecisionFileName,
  decodeProcessId,
  decodeStartId,
  HttpRequestFailure,
  parseDeploymentQuery,
  parsePositiveVersion,
} from "./http-request.js";
import type { RequestOperator } from "./http-request.js";

const definitionsPath = "/api/v1/definitions";
const lostVersionsPath = `${definitionsPath}/lost-versions`;
const versionsRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions$/u;
const sourceRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/source$/u;
const presentationRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/presentation$/u;
const decisionFilesRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/decision-files(?:\/([^/]*))?$/u;
const noticesRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/notices$/u;
const callsRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/calls(\/callers-in-force)?$/u;
const calledDefinitionRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/calls\/([^/]*)\/([^/]*)\/([0-9a-f]{64})$/u;
const startRoute = /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/starts\/([^/]*)$/u;

const DefinitionRouteKind = {
  Collection: "collection",
  LostVersions: "lostVersions",
  Versions: "versions",
  Source: "source",
  Presentation: "presentation",
  DecisionFiles: "decisionFiles",
  DecisionFile: "decisionFile",
  Notices: "notices",
  Calls: "calls",
  CallersInForce: "callersInForce",
  CalledDefinition: "calledDefinition",
  Start: "start",
} as const;

type DefinitionRoute =
  | Readonly<{ kind: typeof DefinitionRouteKind.Collection | typeof DefinitionRouteKind.LostVersions }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.Versions;
      rawProcessId: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.Source;
      rawProcessId: string;
      rawVersion: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.Presentation;
      rawProcessId: string;
      rawVersion: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.DecisionFiles;
      rawProcessId: string;
      rawVersion: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.Notices | typeof DefinitionRouteKind.Calls | typeof DefinitionRouteKind.CallersInForce;
      rawProcessId: string;
      rawVersion: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.CalledDefinition;
      rawProcessId: string;
      rawVersion: string;
      rawCalledId: string;
      rawCalledVersion: string;
      sourceSha256: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.DecisionFile;
      rawProcessId: string;
      rawVersion: string;
      rawName: string;
    }>
  | Readonly<{
      kind: typeof DefinitionRouteKind.Start;
      rawProcessId: string;
      rawVersion: string;
      rawStartId: string;
    }>;

export type DefinitionHttpRoutesOptions = Readonly<{
  maxSourceBytes: number;
  reportInternalFailure: InternalFailureReporter;
  /** Who deploys, `null` for somebody who may not. Starting and reading are for everybody signed in. */
  operator: RequestOperator;
  /** Who asks for a start, kept where a timer starts instances of the version as well. */
  actorId?: () => string;
}>;

export interface DefinitionPresentationResolver {
  resolve(reference: Readonly<{
    processId: string;
    version: number;
  }>): Promise<ResolvedBpmnDiagramPresentation | null>;
}

/**
 * What a request is told that got no answer in time and that its sender may repeat without a second effect, `null` for any other. A start
 * goes on in the server and may reach the engine only after its answer, also where nothing of it is stored yet, so it is never known then
 * that none will begin.
 */
export function unansweredDefinitionRequest(request: Request): Response | null {
  if (request.method === "PUT" && startRoute.test(new URL(request.url).pathname)) return undecidedStart();
  return unansweredMessageStart(request) ?? unansweredCorrelatedMessage(request);
}

function undecidedStart(): Response {
  return errorResponse(
    503,
    PublicApiErrorCode.StartUndecided,
    "It cannot be confirmed yet whether the instance was started; it may already exist. Wait, then repeat this request to exactly the same URL with the same body: that cannot create a second instance. Another version or another startId can.",
    { "retry-after": String(undecidedStartRetrySeconds) },
  );
}

/** Definition module contribution to the platform's Fetch-compatible HTTP boundary. */
export class DefinitionHttpRoutes {
  readonly #deploymentService: DefinitionDeploymentService;
  readonly #startService: DefinitionStartService;
  readonly #presentationService: DefinitionPresentationResolver | undefined;
  readonly #maxSourceBytes: number;
  readonly #operator: RequestOperator;
  readonly #actorId: () => string | null;
  readonly #reportInternalFailure: InternalFailureReporter;

  constructor(
    deploymentService: DefinitionDeploymentService,
    startService: DefinitionStartService,
    options: DefinitionHttpRoutesOptions,
    presentationService?: DefinitionPresentationResolver,
  ) {
    if (
      !Number.isSafeInteger(options.maxSourceBytes) ||
      options.maxSourceBytes <= 0
    ) {
      throw new RangeError("maxSourceBytes must be a positive safe integer");
    }
    this.#deploymentService = deploymentService;
    this.#startService = startService;
    this.#presentationService = presentationService;
    this.#maxSourceBytes = options.maxSourceBytes;
    this.#operator = options.operator;
    this.#actorId = options.actorId ?? (() => null);
    this.#reportInternalFailure = options.reportInternalFailure;
  }

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    const route = matchRoute(url.pathname);
    if (route === null) {
      return null;
    }
    try {
      return await this.#handleRoute(route, request, url);
    } catch (error: unknown) {
      if (error instanceof HttpRequestFailure) {
        return errorResponse(error.status, error.code, error.message);
      }
      // No failure of the server's: the service told why it does not know the outcome.
      if (error instanceof DefinitionStartUndecidedError) {
        return undecidedStart();
      }
      if (error instanceof StartKeptBackError) {
        // Why a stored one could not be sent was told there.
        if (error.start !== KeptBackStart.Unsent) reportInternalFailure(this.#reportInternalFailure, "DefinitionHttpRoutes", request, error.cause);
        return errorResponse(503, PublicApiErrorCode.OperatorNeeded, keptBackWords(error));
      }
      if (error instanceof InstanceDeletedError) {
        return errorResponse(410, PublicApiErrorCode.InstanceDeleted,
          `${deletedInstanceWords("The instance of this start", error)} Nothing was started. To start another instance, use a new startId.`);
      }
      // Nor is this one's for the operator: its sender alone can end it, or time does.
      if (error instanceof DefinitionVersionPendingError && error.cause instanceof DefinitionCallsUnfitError) {
        return pendingVersion(error);
      }
      reportInternalFailure(
        this.#reportInternalFailure,
        "DefinitionHttpRoutes",
        request,
        error,
      );
      if (error instanceof DefinitionStartFailingError) {
        return errorResponse(
          503,
          PublicApiErrorCode.StartFailing,
          "The engine has this start and failed at least five times in a row to carry it on. It keeps trying by itself.",
        );
      }
      if (error instanceof DefinitionEngineRegistrationError && error.code === definitionDecisionFilesDriftCode) {
        return errorResponse(409, PublicApiErrorCode.Conflict, usedUpNumber(error.definition));
      }
      if (error instanceof DefinitionEngineRegistrationError && error.code === definitionMessageNameTakenCode) {
        return errorResponse(409, PublicApiErrorCode.Conflict, takenMessageName(error.definition));
      }
      if (error instanceof DefinitionEngineRegistrationError && error.code === definitionDeploymentsFullCode) {
        return errorResponse(409, PublicApiErrorCode.EngineDeploymentsFull, noMoreDeployments(error.definition));
      }
      if (error instanceof DefinitionEngineRegistrationError && error.code === versionReplacedCode) {
        return errorResponse(409, PublicApiErrorCode.Conflict, replacedVersion(error));
      }
      if (error instanceof DefinitionEngineRegistrationError && definitionStoredFileUnfitCodes.has(error.code)) {
        return errorResponse(409, PublicApiErrorCode.Conflict, unfitStoredFile(error));
      }
      if (error instanceof DefinitionEngineRegistrationError) {
        return errorResponse(409, PublicApiErrorCode.Conflict, refusedVersion(error));
      }
      if (error instanceof DefinitionVersionPendingError) {
        return pendingVersion(error);
      }
      if (error instanceof DefinitionNotRestorableError) {
        return errorResponse(409, PublicApiErrorCode.VersionNotRestorable, notRestorable(error.definition));
      }
      if (error instanceof DefinitionEngineVersionsUntoldError) {
        return errorResponse(503, PublicApiErrorCode.EngineVersionsUnavailable,
          `Nothing was stored. ${populationWords(error) ??
            "The engine did not say in time which versions it already has, so no version number could be given. Try again; if it stays so, check that the engine runs."}`);
      }
      return errorResponse(
        500,
        PublicApiErrorCode.InternalFailure,
        withPopulationWords("The definition request could not be completed.", error),
      );
    }
  }

  async #handleRoute(
    route: DefinitionRoute,
    request: Request,
    url: URL,
  ): Promise<Response> {
    switch (route.kind) {
      case DefinitionRouteKind.Collection:
        return request.method === "POST"
          ? await this.#deploy(request, url)
          : request.method === "GET"
            ? await this.#list(request, url)
            : methodNotAllowed("GET, POST");
      case DefinitionRouteKind.LostVersions:
        return request.method === "GET" ? await this.#listLostVersions(request, url) : methodNotAllowed("GET");
      case DefinitionRouteKind.Versions:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#listVersions(route.rawProcessId, request, url);
      case DefinitionRouteKind.Source:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getSource(
          route.rawProcessId,
          route.rawVersion,
          request,
          url,
        );
      case DefinitionRouteKind.Presentation:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getPresentation(
          route.rawProcessId,
          route.rawVersion,
          request,
          url,
        );
      case DefinitionRouteKind.DecisionFiles:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#listDecisionFiles(route.rawProcessId, route.rawVersion, request, url);
      case DefinitionRouteKind.DecisionFile:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getDecisionFile(route.rawProcessId, route.rawVersion, route.rawName, request, url);
      case DefinitionRouteKind.Notices:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getNotices(route.rawProcessId, route.rawVersion, request, url);
      case DefinitionRouteKind.Calls:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getCalls(route.rawProcessId, route.rawVersion, request, url);
      case DefinitionRouteKind.CallersInForce:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getCallersInForce(route.rawProcessId, route.rawVersion, url);
      case DefinitionRouteKind.CalledDefinition:
        if (request.method !== "GET") {
          return methodNotAllowed("GET");
        }
        return await this.#getCalledDefinition(route, request, url);
      case DefinitionRouteKind.Start:
        if (request.method !== "PUT") {
          return methodNotAllowed("PUT");
        }
        return await this.#start(
          route.rawProcessId,
          route.rawVersion,
          route.rawStartId,
          request,
          url,
        );
      default:
        return assertNever(route);
    }
  }

  async #deploy(request: Request, url: URL): Promise<Response> {
    if (this.#operator() === null) {
      return errorResponse(403, PublicApiErrorCode.Forbidden, "Only members of the operations group can deploy a process model. This request stored nothing.");
    }
    const query = parseDeploymentQuery(url);
    const body = await readDefinitionDeploymentBody(request, this.#maxSourceBytes);
    const result = await this.#deploymentService.deploy({
      ...body,
      sourceId: query.sourceId,
      semanticProfile: query.semanticProfile,
      expectedSha256: undefined,
      asVersion: query.asVersion,
    });
    const publicResult = toPublicDeployment(result, query.semanticProfile);
    switch (publicResult.status) {
      case DefinitionDeployStatus.Deployed:
        return jsonResponse(201, publicResult);
      case DefinitionDeployStatus.Rejected:
        return jsonResponse(422, publicResult);
      default:
        return assertNever(publicResult);
    }
  }

  async #list(request: Request, url: URL): Promise<Response> {
    requireNoQuery(request, url);
    const { definitions, unnamed } = await this.#deploymentService.listLatestDefinitions();
    const result = {
      definitions: definitions.map(toPublicDefinition),
      ...unnamed === 0 ? {} : { unnamed },
    } as const satisfies DefinitionListResponse;
    return jsonResponse(200, result);
  }

  async #listLostVersions(request: Request, url: URL): Promise<Response> {
    requireNoQuery(request, url);
    const { versions, unreadable } = await this.#deploymentService.listLostVersions();
    return jsonResponse(200, {
      versions: versions.map(({ processId, version, deploymentId, sourceSha256, semanticProfile, sourceOverlay, decisionFiles, current }) => ({
        processId, version, deployment: deploymentId, sourceSha256, semanticProfile, sourceOverlayId: sourceOverlay?.id ?? null, decisionFiles, current,
      })),
      unreadableDeployments: unreadable,
    } satisfies LostDefinitionVersionsResponse);
  }

  async #listVersions(
    rawProcessId: string,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    const processId = decodeProcessId(rawProcessId);
    const { versions, pending, unnamed } = await this.#deploymentService.listDefinitionVersions(processId);
    const result = {
      processId,
      versions: versions.map(toPublicDefinition),
      ...pending.length === 0 ? {} : { pending },
      ...unnamed === 0 ? {} : { unnamed },
    } as const satisfies DefinitionVersionListResponse;
    return jsonResponse(200, result);
  }

  async #getSource(
    rawProcessId: string,
    rawVersion: string,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    const reference = {
      processId: decodeProcessId(rawProcessId),
      version: parsePositiveVersion(rawVersion),
    };
    const metadata = await this.#deploymentService.getDefinitionMetadata(reference);
    if (metadata === null) {
      return errorResponse(
        404,
        PublicApiErrorCode.NotFound,
        "The definition version was not found.",
      );
    }
    const bytes = await this.#deploymentService.getDefinitionSource(reference);
    if (bytes === null) {
      return errorResponse(
        404,
        PublicApiErrorCode.NotFound,
        "The definition version was not found.",
      );
    }
    if (bytes.byteLength !== metadata.source.byteLength) {
      throw new Error("definition source length does not match metadata");
    }
    return new Response(bytes, {
      status: 200,
      headers: {
        "content-type": "application/xml",
        "content-length": String(bytes.byteLength),
        etag: `"sha256-${metadata.source.sha256}"`,
      },
    });
  }

  async #listDecisionFiles(rawProcessId: string, rawVersion: string, request: Request, url: URL): Promise<Response> {
    requireNoQuery(request, url);
    const reference = { processId: decodeProcessId(rawProcessId), version: parsePositiveVersion(rawVersion) };
    const held = await this.#deploymentService.getDecisionFiles(reference);
    if (held === null) return errorResponse(404, PublicApiErrorCode.NotFound, "The definition version was not found.");
    const result = {
      ...reference,
      files: held.files.map(({ name, sha256, byteLength, decisions }) => ({
        name, sha256, byteLength,
        decisions: decisions.map((id) => ({
          id,
          elsewhere: held.elsewhere.filter(({ decision }) => decision === id).map(({ processId, version }) => ({ processId, version })),
        })),
      })),
    } as const satisfies DefinitionDecisionFilesResponse;
    return jsonResponse(200, result);
  }

  async #getNotices(rawProcessId: string, rawVersion: string, request: Request, url: URL): Promise<Response> {
    requireNoQuery(request, url);
    const reference = { processId: decodeProcessId(rawProcessId), version: parsePositiveVersion(rawVersion) };
    const told = await this.#deploymentService.getNotices(reference);
    if (told === null) return errorResponse(404, PublicApiErrorCode.NotFound, "The definition version was not found.");
    return jsonResponse(200, { ...reference, notices: told.notices?.map(toPublicNotice) ?? null, historyDays: told.historyDays, ...(told.isRegisteredOtherwise === true ? { isRegisteredOtherwise: true } : {}), ...(told.messageNames === undefined ? {} : { messageNames: told.messageNames }) } satisfies DefinitionNoticesResponse);
  }

  async #getCalls(rawProcessId: string, rawVersion: string, request: Request, url: URL): Promise<Response> {
    requireNoQuery(request, url);
    const calls = await this.#deploymentService.getCalls({ processId: decodeProcessId(rawProcessId), version: parsePositiveVersion(rawVersion) });
    return calls === null ? errorResponse(404, PublicApiErrorCode.NotFound, "The definition version was not found.") : jsonResponse(200, calls);
  }

  async #getCalledDefinition(route: Extract<DefinitionRoute, Readonly<{ kind: typeof DefinitionRouteKind.CalledDefinition }>>, request: Request, url: URL): Promise<Response> {
    requireNoQuery(request, url);
    const called = { processId: decodeProcessId(route.rawCalledId), version: parsePositiveVersion(route.rawCalledVersion), sourceSha256: route.sourceSha256 };
    const definition = await this.#deploymentService.getCalledDefinition({ processId: decodeProcessId(route.rawProcessId), version: parsePositiveVersion(route.rawVersion) }, called);
    if (definition === undefined) return errorResponse(404, PublicApiErrorCode.NotFound, "The definition version was not found.");
    return jsonResponse(200, { called, definition: definition === null ? null : toPublicDefinition(definition) } satisfies CalledDefinitionResponse);
  }

  async #getCallersInForce(rawProcessId: string, rawVersion: string, url: URL): Promise<Response> {
    const reference = { processId: decodeProcessId(rawProcessId), version: parsePositiveVersion(rawVersion) };
    const [[name, cursor] = ["cursor", null], ...others] = [...url.searchParams];
    if (name !== "cursor" || others.length > 0) return unknownCursor();
    try {
      const callers = await this.#deploymentService.getCallers(reference, cursor);
      return callers === null ? errorResponse(404, PublicApiErrorCode.NotFound, "The definition version was not found.") : jsonResponse(200, callers);
    } catch (error: unknown) {
      if (!(error instanceof DefinitionCallersCursorError)) throw error;
      return unknownCursor();
    }
  }

  async #getDecisionFile(
    rawProcessId: string, rawVersion: string, rawName: string, request: Request, url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    const file = await this.#deploymentService.getDecisionFile(
      { processId: decodeProcessId(rawProcessId), version: parsePositiveVersion(rawVersion) }, decodeDecisionFileName(rawName),
    );
    if (file === null) return errorResponse(404, PublicApiErrorCode.NotFound, "The definition version has no DMN file of this name.");
    return new Response(Uint8Array.from(file.bytes), {
      status: 200,
      headers: {
        "content-type": "application/xml",
        "content-length": String(file.bytes.byteLength),
        "content-disposition": `attachment; filename*=UTF-8''${encodeExtendedHeaderValue(file.name)}`,
        etag: `"sha256-${file.sha256}"`,
      },
    });
  }

  async #start(
    rawProcessId: string,
    rawVersion: string,
    rawStartId: string,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    const command = await readDefinitionVersionStartCommand(request);
    const result = await this.#startService.start(
      {
        processId: decodeProcessId(rawProcessId),
        version: parsePositiveVersion(rawVersion),
        startId: decodeStartId(rawStartId),
      },
      command,
      this.#actorId(),
    );
    switch (result.status) {
      case DefinitionVersionStartStatus.Started:
        return jsonResponse(result.created ? 201 : 200, toPublicStartResult(result));
      case DefinitionVersionStartStatus.Rejected:
      case DefinitionVersionStartStatus.Refused:
        return jsonResponse(422, toPublicStartResult(result));
      case DefinitionVersionStartStatus.NotFound:
        return errorResponse(
          404,
          PublicApiErrorCode.NotFound,
          "The definition version was not found.",
        );
      case DefinitionVersionStartStatus.Conflict:
        return errorResponse(
          409,
          PublicApiErrorCode.Conflict,
          heldStartMessage(result.held, "start ID"),
        );
      default:
        return assertNever(result);
    }
  }

  async #getPresentation(
    rawProcessId: string,
    rawVersion: string,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    if (this.#presentationService === undefined) {
      throw new Error("definition presentation service is unavailable");
    }
    const reference = { processId: decodeProcessId(rawProcessId), version: parsePositiveVersion(rawVersion) };
    try {
      const result = await this.#presentationService.resolve(reference);
      return result === null
        ? errorResponse(404, PublicApiErrorCode.NotFound, "The definition version was not found.")
        : jsonResponse(200, result);
    } catch (error: unknown) {
      if (error instanceof LayoutUnsupportedError) return errorResponse(404, PublicApiErrorCode.NoDiagram, noDiagram(reference, error.limit));
      if (error instanceof DefinitionDrawingUnusableError) return errorResponse(404, PublicApiErrorCode.NoDiagram, unusableDrawing(reference));
      throw error;
    }
  }
}

function matchRoute(pathname: string): DefinitionRoute | null {
  if (pathname === definitionsPath) {
    return { kind: DefinitionRouteKind.Collection };
  }
  if (pathname === lostVersionsPath) {
    return { kind: DefinitionRouteKind.LostVersions };
  }
  const startMatch = startRoute.exec(pathname);
  if (startMatch !== null) {
    return {
      kind: DefinitionRouteKind.Start,
      rawProcessId: startMatch[1] ?? "",
      rawVersion: startMatch[2] ?? "",
      rawStartId: startMatch[3] ?? "",
    };
  }
  const sourceMatch = sourceRoute.exec(pathname);
  if (sourceMatch !== null) {
    return {
      kind: DefinitionRouteKind.Source,
      rawProcessId: sourceMatch[1] ?? "",
      rawVersion: sourceMatch[2] ?? "",
    };
  }
  const presentationMatch = presentationRoute.exec(pathname);
  if (presentationMatch !== null) {
    return {
      kind: DefinitionRouteKind.Presentation,
      rawProcessId: presentationMatch[1] ?? "",
      rawVersion: presentationMatch[2] ?? "",
    };
  }
  const decisionFilesMatch = decisionFilesRoute.exec(pathname);
  if (decisionFilesMatch !== null) {
    const [, rawProcessId = "", rawVersion = "", rawName] = decisionFilesMatch;
    return rawName === undefined
      ? { kind: DefinitionRouteKind.DecisionFiles, rawProcessId, rawVersion }
      : { kind: DefinitionRouteKind.DecisionFile, rawProcessId, rawVersion, rawName };
  }
  const noticesMatch = noticesRoute.exec(pathname);
  if (noticesMatch !== null) {
    return { kind: DefinitionRouteKind.Notices, rawProcessId: noticesMatch[1] ?? "", rawVersion: noticesMatch[2] ?? "" };
  }
  const callsMatch = callsRoute.exec(pathname);
  if (callsMatch !== null) {
    return { kind: callsMatch[3] === undefined ? DefinitionRouteKind.Calls : DefinitionRouteKind.CallersInForce, rawProcessId: callsMatch[1] ?? "", rawVersion: callsMatch[2] ?? "" };
  }
  const calledMatch = calledDefinitionRoute.exec(pathname);
  if (calledMatch !== null) {
    const [, rawProcessId = "", rawVersion = "", rawCalledId = "", rawCalledVersion = "", sourceSha256 = ""] = calledMatch;
    return { kind: DefinitionRouteKind.CalledDefinition, rawProcessId, rawVersion, rawCalledId, rawCalledVersion, sourceSha256 };
  }
  const versionsMatch = versionsRoute.exec(pathname);
  if (versionsMatch !== null) {
    return {
      kind: DefinitionRouteKind.Versions,
      rawProcessId: versionsMatch[1] ?? "",
    };
  }
  return null;
}

const unknownCursor = (): Response =>
  errorResponse(400, PublicApiErrorCode.InvalidRequest, "This route takes no query, or the one cursor of an earlier answer.");

function pendingVersion(error: DefinitionVersionPendingError): Response {
  return errorResponse(409, PublicApiErrorCode.VersionPending, pendingVersionWords(error), {}, error.definition);
}

function takenMessageName({ processId }: DefinitionReference): string {
  return `The engine refused ${processId}: another process already starts by a message of the same name, and each name can start only one process. ` +
    "The version cannot be started and is not listed. If no process under Definitions has that message, one that the platform lost still has it: " +
    "“Add BPMN definition” names the lost versions. Give the message another name, or bring that process back and deploy a version of it without the message.";
}

function noMoreDeployments({ processId, version }: DefinitionReference): string {
  return `The engine has taken all ${engineDeploymentCapacity.toLocaleString("en")} deployments that it can ever take, so it refused version ${version} of ${processId}. ` +
    "That version cannot be started and is not listed, and deploying it again does not help. The versions deployed before can still be started, and running instances go on. " +
    "New versions need another installation with an engine of its own: ask the operator of this one.";
}

function replacedVersion({ definition: { processId, version }, evidence }: DefinitionEngineRegistrationError): string {
  return `Version ${version} of ${processId} cannot come into use any more and is not listed. ${evidence ?? `Another file of ${processId} was deployed before the engine took it.`} ` +
    "Look at the current version first; if yours is to be the current one, send the file again.";
}

/** Every limit that a model can pass is told before its version is stored; this is for a refusal that only the registration can find. */
function refusedVersion({ definition: { processId, version }, code }: DefinitionEngineRegistrationError): string {
  return `The engine refused version ${version} of ${processId} for good (${code}). That version cannot be started and is not listed. ` +
    "Sending the same file again does not help: change what the code names and deploy the changed file.";
}

function unfitStoredFile({ definition: { processId, version }, code }: DefinitionEngineRegistrationError): string {
  return `The engine refused version ${version} of ${processId} for good (${code}), because it no longer reads the stored file as the platform did. ` +
    "That version cannot be started and is not listed. Send the file again: it becomes a new version, or the answer says what to change in it. " +
    "If this message comes again, tell whoever operates this platform.";
}

function noDiagram({ processId, version }: DefinitionReference, limit: LayoutLimit): string {
  return `The file of ${processId}, version ${version}, contains no drawing, and the platform cannot draw it because the file ${undrawn(limit)}. ` +
    "That changes nothing in how the version runs. To see a diagram, draw the file in a BPMN editor and deploy it as a new version.";
}

function unusableDrawing({ processId, version }: DefinitionReference): string {
  return `The file of ${processId}, version ${version}, contains a drawing that cannot be shown: it leaves out a part of this process or all of it, draws a part twice, or is not valid. ` +
    "That changes nothing in how the version runs. To see a diagram, complete the drawing in a BPMN editor and deploy the file as a new version.";
}

function undrawn(limit: LayoutLimit): string {
  switch (limit) {
    case LayoutLimit.SeveralProcesses: return "has more than one process";
    case LayoutLimit.Collaboration: return "has pools";
    case LayoutLimit.CallActivity: return "has a call activity";
    case LayoutLimit.DataStore: return "has a data store";
    case LayoutLimit.Group: return "has a group";
    case LayoutLimit.TextAnnotation: return "has a text annotation";
    case LayoutLimit.Association: return "has an association without two drawn ends";
    case LayoutLimit.SeveralDataSources: return "has a data association with several sources";
  }
}

function notRestorable({ processId, version }: DefinitionReference): string {
  return `The engine has no version ${version} of ${processId} that was deployed with exactly this BPMN file, semantic profile, source overlay and DMN files. ` +
    "Nothing was stored. Choose the files that version was deployed with, or deploy these as a new version.";
}

/** Another platform on the same engine took the number after this one had asked for it. */
function usedUpNumber({ processId, version }: DefinitionReference): string {
  return `The engine already has version ${version} of ${processId} with other DMN files than the ones sent, probably because the platform's database was restored from a backup. ` +
    `Number ${version} is used up, and the platform can never show the instances that run it. ` +
    "Deploying again makes the next version.";
}

/** The name as RFC 8187 writes it in a header, where `encodeURIComponent` leaves four characters that it does not allow. */
function encodeExtendedHeaderValue(name: string): string {
  return encodeURIComponent(name).replace(/['()*]/gu, (character) => `%${character.charCodeAt(0).toString(16).toUpperCase()}`);
}

function toPublicStartResult(
  result: Exclude<
    DefinitionVersionStartResult,
    { status: typeof DefinitionVersionStartStatus.NotFound | typeof DefinitionVersionStartStatus.Conflict }
  >,
): ProcessInstanceStartResult {
  switch (result.status) {
    case DefinitionVersionStartStatus.Started:
      return {
        status: ProcessInstanceStartStatus.Started,
        contentCompared: result.contentCompared,
        instance: {
          processInstanceId: result.instance.processInstanceId,
          definition: toPublicDefinition(result.instance.definition),
        },
      };
    case DefinitionVersionStartStatus.Rejected:
      return {
        status: ProcessInstanceStartStatus.Rejected,
        definition: toPublicDefinition(result.definition),
        failure: { ...result.failure },
      };
    case DefinitionVersionStartStatus.Refused:
      return { status: ProcessInstanceStartStatus.Refused, definition: toPublicDefinition(result.definition), refusal: result.refusal };
    default:
      return assertNever(result);
  }
}

function toPublicDeployment(
  result: DefinitionDeploymentResult,
  semanticProfile: string,
): DefinitionDeployResult {
  switch (result.status) {
    case DefinitionDeploymentStatus.Deployed:
      return {
        status: DefinitionDeployStatus.Deployed,
        definition: toPublicDefinition(result.definition),
        notices: result.notices.map(toPublicNotice),
        historyDays: result.historyDays,
        timerStart: result.timerStart,
        ...result.callersBehind === 0 ? {} : { callersBehind: result.callersBehind },
      };
    case DefinitionDeploymentStatus.Rejected: {
      const [first, ...remainder] = result.diagnostics.map(toPublicDiagnostic);
      if (first === undefined) {
        throw new Error("rejected definition has no diagnostic");
      }
      return {
        status: DefinitionDeployStatus.Rejected,
        source: toPublicSource(result.source),
        semanticProfile,
        diagnostics: [first, ...remainder],
      };
    }
    default:
      return assertNever(result);
  }
}

function toPublicNotice({ code, element, detail }: DefinitionNotice): DeploymentNotice {
  return { code, element, detail };
}

function toPublicDiagnostic(
  diagnostic: DefinitionDiagnostic,
): AdmissionDiagnostic {
  return {
    code: diagnostic.code,
    element: diagnostic.element,
    evidence: diagnostic.evidence,
  };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition route value: ${String(value)}`);
}
