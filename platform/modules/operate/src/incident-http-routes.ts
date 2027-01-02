import {
  AuditDeliveryStandsStillMessage,
  CallerIdentifierTooLongError,
  FindTextError,
  IncidentMutationBodyByteLimit,
  IncidentSnapshotUnavailableMessage,
  InstanceDeletedError,
  InvalidAuditCursorError,
  PublicApiErrorCode,
  decodeIncidentActionRequest,
  decodeIncidentActionResult,
  decodeIncidentAuditPage,
  decodePublicIncident,
  decodePublicIncidentSnapshot,
  deletedInstanceWords,
  historyRefusalMessage,
  isUnreadableAuditEvent,
  matchIncidentActionPath,
  matchIncidentAuditPath,
  matchIncidentDetailPath,
  matchIncidentsPath,
  parseWireJson,
  projectionFreshnessResponseHeaders,
  reportInternalFailure,
  requireIncidentRequestBodyLength,
} from "@bpmn-lean/platform-contracts";
import type {
  IncidentActionRequest,
  IncidentAuditPage,
  InternalFailureReporter,
  NormalizedIncidentAuditRequest,
  PublicApiErrorCatalogCode,
  PublicApiErrorResponse,
  PublicEffectIncidentId,
  ProjectionRead,
  PublicIncident,
  PublicIncidentSnapshot,
} from "@bpmn-lean/platform-contracts";
import {
  OperationsAuthorizationDecision,
  OperationsAuthorizationSurface,
} from "@bpmn-lean/platform-identity-policy";
import type {
  ActorResolver,
  OperationsAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

import { readBoundedBody } from "./bounded-body.js";
import {
  IncidentEntryNotFoundError,
  IncidentEntryNotRecordedYetError,
  IncidentSnapshotUnavailableError,
} from "./incident-contracts.js";
import type {
  IncidentMutationResult,
} from "./incident-contracts.js";
import type { IncidentMutationService } from "./incident-mutation-service.js";

type IncidentAggregationOperations = Readonly<{
  /** The list, or with `find` its matching incidents and held steps. */
  currentSnapshot(find?: string): Promise<ProjectionRead<PublicIncidentSnapshot>>;
  /** One incident by its own identity, `null` only where it is certain that it stands no more. */
  findIncident(incidentId: PublicEffectIncidentId): Promise<ProjectionRead<PublicIncident> | null>;
}>;

type IncidentMutationOperations = Pick<
  IncidentMutationService,
  "submitAuthorized"
>;

type IncidentAuditOperations = Readonly<{
  search(request: NormalizedIncidentAuditRequest, signal?: AbortSignal): Promise<IncidentAuditPage>;
}>;

type IncidentHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  aggregation: IncidentAggregationOperations;
  mutations: IncidentMutationOperations;
  audit: IncidentAuditOperations;
  /** Delivers what was done before, ahead of the action history. It tells itself of an event that cannot be read. */
  outbox: Readonly<{ reconcileAll(): Promise<void> }>;
  reportInternalFailure: InternalFailureReporter;
}>;

const RouteKind = {
  Action: "action",
  Audit: "audit",
  Detail: "detail",
  List: "list",
} as const;

type MatchedRoute =
  | Readonly<{ kind: typeof RouteKind.List; find?: string }>
  | Readonly<{
      kind: typeof RouteKind.Detail;
      incidentId: PublicEffectIncidentId;
    }>
  | Readonly<{ kind: typeof RouteKind.Action; actionId: string }>
  | Readonly<{
      kind: typeof RouteKind.Audit;
      request: NormalizedIncidentAuditRequest;
    }>;

/** Strict authorized Fetch boundary for current incidents, actions, and audit. */
export class IncidentHttpRoutes {
  constructor(private readonly options: IncidentHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    let route: MatchedRoute | null;
    try {
      route = matchRoute(request.url);
    } catch (error: unknown) {
      return error instanceof TypeError
        ? invalidRequest(error)
        : this.#internalFailure(request, error);
    }
    if (route === null) return null;

    const expectedMethod = route.kind === RouteKind.Action ? "PUT" : "GET";
    if (request.method !== expectedMethod) return methodNotAllowed(expectedMethod);

    let actorId: string;
    try {
      const actor = this.options.actors.resolveActor();
      if (
        this.options.authorization.decide(actor, authorizationSurface(route)) !==
          OperationsAuthorizationDecision.Permitted
      ) {
        return forbidden();
      }
      actorId = actor.id;
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }

    try {
      const actionRequest = route.kind === RouteKind.Action
        ? await readActionRequest(request)
        : await requireEmptyGet(request);
      return await this.#dispatch(route, actorId, actionRequest, request.signal);
    } catch (error: unknown) {
      if (error instanceof IncidentHttpRequestError) {
        return errorResponse(error.status, error.code, error.message);
      }
      if (error instanceof InvalidAuditCursorError) return invalidRequest();
      if (error instanceof InstanceDeletedError) return errorResponse(410, PublicApiErrorCode.InstanceDeleted, deletedInstanceWords("The Process instance", error));
      if (error instanceof IncidentSnapshotUnavailableError) {
        if (error.cause !== undefined) this.#report(request, error);
        return snapshotUnavailable(route.kind === RouteKind.Detail || route.kind === RouteKind.Action
          ? error instanceof IncidentEntryNotRecordedYetError
            ? "The Process instance of this incident or held step runs, but the platform has not taken it up yet. Try again in a few minutes."
            : error instanceof IncidentEntryNotFoundError
            ? error.isTooEarly
              ? "This incident or held step was not found, and the engine knows no such Process instance. Check the address. The platform found its engine less than an hour ago, so it cannot say for certain yet that there is none: once the hour is over, it can."
              : "This incident or held step was not found. It may be dealt with already, or its Process instance ended or was stopped. The platform could not ask every Process instance that may have it, so none of that is certain: try again later."
            : "Whether this incident or held step is still current is not known at the moment. Try again in a moment."
          : IncidentSnapshotUnavailableMessage);
      }
      const historyRefusal = historyRefusalMessage(error);
      if (historyRefusal !== null) {
        this.#report(request, error);
        return errorResponse(503, PublicApiErrorCode.OperatorNeeded, historyRefusal);
      }
      return isUnreadableAuditEvent(error)
        ? errorResponse(503, PublicApiErrorCode.OperatorNeeded, AuditDeliveryStandsStillMessage)
        : this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return internalFailure();
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(
      this.options.reportInternalFailure,
      "IncidentHttpRoutes",
      request,
      error,
    );
  }

  async #dispatch(
    route: MatchedRoute,
    actorId: string,
    actionRequest: IncidentActionRequest | null,
    signal: AbortSignal,
  ): Promise<Response> {
    switch (route.kind) {
      case RouteKind.List:
        return await this.#list(route.find);
      case RouteKind.Detail:
        return await this.#detail(route.incidentId);
      case RouteKind.Action:
        if (actionRequest === null) throw new TypeError("action request is missing");
        return await this.#action(route.actionId, actorId, actionRequest);
      case RouteKind.Audit:
        // The history is shown whole or not at all.
        await this.options.outbox.reconcileAll();
        return jsonResponse(
          200,
          decodeIncidentAuditPage(await this.options.audit.search(route.request, signal)),
        );
    }
  }

  async #list(find: string | undefined): Promise<Response> {
    const read = await this.options.aggregation.currentSnapshot(find);
    const snapshot = decodePublicIncidentSnapshot(
      read.value,
    );
    return projectionResponse(snapshot, read);
  }

  async #detail(incidentId: PublicEffectIncidentId): Promise<Response> {
    const read = await this.options.aggregation.findIncident(incidentId);
    return read === null ? notFound() : projectionResponse(decodePublicIncident(read.value), read);
  }

  async #action(
    actionId: string,
    actorId: string,
    interaction: IncidentActionRequest,
  ): Promise<Response> {
    const result = await this.options.mutations.submitAuthorized(
      { actorId },
      actionId,
      interaction,
    );
    return incidentMutationResponse(result);
  }
}

function matchRoute(requestUrl: string): MatchedRoute | null {
  const url = new URL(requestUrl);
  const target = `${url.pathname}${url.search}${url.hash}`;
  const actionId = matchIncidentActionPath(target);
  if (actionId !== null) return { kind: RouteKind.Action, actionId };
  const audit = matchIncidentAuditPath(target);
  if (audit !== null) return { kind: RouteKind.Audit, request: audit };
  const incidentId = matchIncidentDetailPath(target);
  if (incidentId !== null) return { kind: RouteKind.Detail, incidentId };
  const list = matchIncidentsPath(target);
  return list === null ? null : { kind: RouteKind.List, ...list };
}

function authorizationSurface(
  route: MatchedRoute,
): OperationsAuthorizationSurface {
  switch (route.kind) {
    case RouteKind.List:
      return OperationsAuthorizationSurface.IncidentList;
    case RouteKind.Detail:
      return OperationsAuthorizationSurface.IncidentDetail;
    case RouteKind.Action:
      return OperationsAuthorizationSurface.IncidentAction;
    case RouteKind.Audit:
      return OperationsAuthorizationSurface.IncidentAudit;
  }
}

async function readActionRequest(request: Request): Promise<IncidentActionRequest> {
  const mediaType = request.headers.get("content-type")
    ?.split(";", 1)[0]
    ?.trim()
    .toLowerCase();
  if (mediaType !== "application/json") throw unsupportedMediaType();
  const bytes = await readBody(request);
  try {
    requireIncidentRequestBodyLength("PUT", bytes.byteLength);
    return decodeIncidentActionRequest(
      parseWireJson(bytes),
    );
  } catch (error: unknown) {
    if (error instanceof RangeError) throw payloadTooLarge();
    throw invalidTransport();
  }
}

async function requireEmptyGet(request: Request): Promise<null> {
  if (request.headers.get("content-type") !== null) throw invalidTransport();
  try {
    const bytes = await readBody(request);
    requireIncidentRequestBodyLength("GET", bytes.byteLength);
  } catch {
    throw invalidTransport();
  }
  return null;
}

function readBody(request: Request): Promise<Uint8Array> {
  return readBoundedBody(request, IncidentMutationBodyByteLimit, { invalid: invalidTransport, tooLarge: payloadTooLarge });
}

function incidentMutationResponse(result: IncidentMutationResult): Response {
  switch (result.kind) {
    case "forbidden":
      return forbidden();
    case "conflict":
      return conflict();
    case "cancelUnderway":
      return errorResponse(409, PublicApiErrorCode.CancelUnderway, "A cancellation of this Process instance has no final result yet, so nothing was stored or sent. If it ends without having cancelled the instance, the action can be given again.");
    case "notFound":
      return errorResponse(404, PublicApiErrorCode.NotFound, "The platform knows no such Process instance.");
    case "result": {
      const decoded = decodeIncidentActionResult(result.result);
      return jsonResponse(decoded.state === "indeterminate" ? 202 : 200, decoded);
    }
  }
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), {
    status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

function projectionResponse(
  value: unknown,
  read: ProjectionRead<unknown>,
): Response {
  const response = jsonResponse(200, value);
  if (read.freshness !== null) {
    for (const [name, headerValue] of Object.entries(
      projectionFreshnessResponseHeaders(read.freshness),
    )) {
      response.headers.set(name, headerValue);
    }
  }
  return response;
}

function invalidRequest(cause?: TypeError): Response {
  return errorResponse(
    400,
    PublicApiErrorCode.InvalidRequest,
    cause instanceof CallerIdentifierTooLongError || cause instanceof FindTextError ? cause.message : "The incident request is invalid.",
  );
}

function methodNotAllowed(allow: "GET" | "PUT"): Response {
  const response = errorResponse(
    405,
    PublicApiErrorCode.MethodNotAllowed,
    "The HTTP method is not allowed for this incident route.",
  );
  response.headers.set("allow", allow);
  return response;
}

function forbidden(): Response {
  return errorResponse(
    403,
    PublicApiErrorCode.Forbidden,
    "The requested incident operation is forbidden.",
  );
}

function notFound(): Response {
  return errorResponse(
    404,
    PublicApiErrorCode.NotFound,
    "The current incident was not found.",
  );
}

function conflict(): Response {
  return errorResponse(
    409,
    PublicApiErrorCode.Conflict,
    "The incident action conflicts with current state.",
  );
}

function snapshotUnavailable(message: string): Response {
  return errorResponse(
    503,
    PublicApiErrorCode.IncidentSnapshotUnavailable,
    message,
  );
}

function internalFailure(): Response {
  return errorResponse(
    500,
    PublicApiErrorCode.InternalFailure,
    "The incident request could not be completed.",
  );
}

function errorResponse(
  status: number,
  code: PublicApiErrorCatalogCode,
  message: string,
): Response {
  const body = { error: { code, message } } as const satisfies PublicApiErrorResponse<
    PublicApiErrorCatalogCode
  >;
  return jsonResponse(status, body);
}

class IncidentHttpRequestError extends Error {
  constructor(
    readonly status: number,
    readonly code: PublicApiErrorCatalogCode,
    message: string,
  ) {
    super(message);
    this.name = "IncidentHttpRequestError";
  }
}

function invalidTransport(): IncidentHttpRequestError {
  return new IncidentHttpRequestError(
    400,
    PublicApiErrorCode.InvalidRequest,
    "The incident request is invalid.",
  );
}

function unsupportedMediaType(): IncidentHttpRequestError {
  return new IncidentHttpRequestError(
    415,
    PublicApiErrorCode.UnsupportedMediaType,
    "Incident actions require application/json.",
  );
}

function payloadTooLarge(): IncidentHttpRequestError {
  return new IncidentHttpRequestError(
    413,
    PublicApiErrorCode.PayloadTooLarge,
    "The incident action body exceeds 4096 bytes.",
  );
}
