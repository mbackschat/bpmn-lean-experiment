import {
  AuditDeliveryStandsStillMessage,
  CallerIdentifierTooLongError,
  FindTextError,
  InstanceDeletedError,
  InvalidAuditCursorError,
  ListPlaceError,
  PublicApiErrorCode,
  LegacyWorkCompletionRequestBodyByteLimit,
  StructuredWorkCompletionRequestBodyByteLimit,
  WorkMutationBodyByteLimit,
  decodePublicTaskDetail,
  decodeWorkApiErrorResponse,
  decodeWorkClaimRequest,
  decodeWorkClaimResult,
  decodeWorkCompletionRequest,
  decodeWorkCompletionResult,
  decodeWorkFreeRequest,
  decodeWorkReleaseResult,
  decodeWorkTaskSnapshot,
  deletedInstanceWords,
  historyRefusalMessage,
  isUnreadableAuditEvent,
  matchClaimedTasksPath,
  matchFreedClaimPath,
  matchWorkAuditPath,
  matchWorkTaskClaimPath,
  matchWorkTaskCompletionPath,
  matchWorkTaskPath,
  matchWorkTaskReleasePath,
  matchWorkTasksPath,
  parseWireJson,
  projectionFreshnessResponseHeaders,
  reportInternalFailure,
  workCompletionRequestSignedPositions,
} from "@bpmn-lean/platform-contracts";
import type {
  PublicApiErrorResponse,
  FormValidationIssue,
  InternalFailureReporter,
  ListPageQuery,
  PublicTaskDetail,
  PublicWorkTaskId,
  WorkAuditPage,
  WorkClaimRequest,
  WorkClaimResult,
  WorkCompletionRequest,
  WorkCompletionResult,
  WorkFreeRequest,
  WorkReleaseRequest,
  WorkReleaseResult,
  WorkTaskSnapshot,
  ProjectionRead,
} from "@bpmn-lean/platform-contracts";

import {
  WorkSnapshotUnavailableError,
  WorkTaskNeedsNotKnownError,
  WorkTaskNotFoundError,
  WorkTaskNotRecordedYetError,
  WorkTaskNotKnownError,
} from "./work-service.js";
import { decodeTaskPlace, WorkTaskList } from "./task-order.js";
import type { TaskPlace } from "./task-order.js";
import { WorkAuditForbiddenError } from "./work-audit-service.js";
import { ClaimsForbiddenError } from "./work-task-projection.js";

export { WorkSnapshotUnavailableError } from "./work-service.js";

type ClaimServiceResult =
  | Readonly<{ kind: "claimed" | "idempotent"; result: WorkClaimResult }>
  | Readonly<{ kind: "conflict" | "notFound" }>;

type ReleaseServiceResult =
  | Readonly<{ kind: "released" | "idempotent"; result: WorkReleaseResult }>
  | Readonly<{ kind: "completionUnderway" | "conflict" | "notFound" }>;

type CompletionServiceResult =
  | WorkCompletionResult
  | Readonly<{ kind: "result"; result: WorkCompletionResult }>
  | Readonly<{ kind: "completionUnderway" | "conflict" | "notFound" | "formValueIncompatible" }>
  | Readonly<{
      kind: "formValidationFailed";
      issues: readonly [FormValidationIssue, ...FormValidationIssue[]];
    }>;

/** `isRepeated`: an open page asks for its search again by itself. */
export type WorkTaskPageRequest = Readonly<{ find?: string; isRepeated?: true; after?: TaskPlace }>;

type WorkTaskOperations = Readonly<{
  /** One page of the list: its first one or that behind the place `after`, and with `find` of its tasks that match that. */
  listTasks(page: WorkTaskPageRequest): Promise<ProjectionRead<WorkTaskSnapshot>>;
  /** The same of all tasks that anybody has claimed, for an operator alone. */
  listClaimedTasks(page: WorkTaskPageRequest): Promise<ProjectionRead<WorkTaskSnapshot>>;
  getTaskDetail(taskId: PublicWorkTaskId): Promise<PublicTaskDetail | null>;
  claimTask(taskId: PublicWorkTaskId, request: WorkClaimRequest): Promise<ClaimServiceResult>;
  releaseTask(taskId: PublicWorkTaskId, request: WorkReleaseRequest): Promise<ReleaseServiceResult>;
  freeTask(actionId: string, request: WorkFreeRequest): Promise<ReleaseServiceResult>;
  completeTask(actionId: string, request: WorkCompletionRequest): Promise<CompletionServiceResult>;
}>;

type WorkAuditOperations = Readonly<{
  search(request: ReturnType<typeof matchWorkAuditPath> & object, signal?: AbortSignal): Promise<WorkAuditPage>;
}>;

type WorkHttpRoutesOptions = Readonly<{
  tasks: WorkTaskOperations;
  audit: WorkAuditOperations;
  /** Whether the platform found instances in the engine that it has not taken up, so that the list lacks their tasks. */
  hasUnrecordedInstances(): Promise<boolean>;
  reportInternalFailure: InternalFailureReporter;
}>;

const RouteKind = {
  Audit: "audit",
  Claim: "claim",
  Claimed: "claimed",
  Completion: "completion",
  Detail: "detail",
  Free: "free",
  Release: "release",
  Tasks: "tasks",
} as const;

type MatchedRoute =
  | Readonly<{ kind: typeof RouteKind.Tasks; page: WorkTaskPageRequest }>
  | Readonly<{ kind: typeof RouteKind.Claimed; page: WorkTaskPageRequest }>
  | Readonly<{ kind: typeof RouteKind.Free; actionId: string }>
  | Readonly<{ kind: typeof RouteKind.Detail; taskId: PublicWorkTaskId }>
  | Readonly<{ kind: typeof RouteKind.Claim; taskId: PublicWorkTaskId }>
  | Readonly<{
      kind: typeof RouteKind.Release;
      taskId: PublicWorkTaskId;
      request: WorkReleaseRequest;
    }>
  | Readonly<{ kind: typeof RouteKind.Completion; actionId: string }>
  | Readonly<{
      kind: typeof RouteKind.Audit;
      request: NonNullable<ReturnType<typeof matchWorkAuditPath>>;
    }>;

/**
 * Strict Fetch-compatible boundary for current Work, mutations, and self-audit.
 *
 * Only matching the route and reading the request blame the caller, and reading says so with a `WorkHttpRequestError`,
 * or with an `InvalidAuditCursorError` for a cursor only the audit search can judge.
 * Whatever else the work throws is the platform's own failure, a `TypeError` too: the gateway and the stored-value
 * decoders throw one for a fact they cannot present.
 */
export class WorkHttpRoutes {
  constructor(private readonly options: WorkHttpRoutesOptions) {}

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
    try {
      return await this.#dispatch(route, request);
    } catch (error: unknown) {
      if (error instanceof WorkHttpRequestError) {
        return errorResponse(error.status, error.code, error.message);
      }
      if (error instanceof WorkSnapshotUnavailableError) {
        if (error.cause !== undefined) this.#report(request, error);
        return snapshotUnavailable(unavailableMessage(error));
      }
      if (error instanceof WorkAuditForbiddenError) return forbidden("The requested Work audit actor is forbidden.");
      if (error instanceof ClaimsForbiddenError) return forbidden("Only operators see which tasks others have claimed, and may free one.");
      if (error instanceof InvalidAuditCursorError) return invalidRequest();
      if (error instanceof InstanceDeletedError) return errorResponse(410, PublicApiErrorCode.InstanceDeleted, deletedInstanceWords("The Process instance of this task", error));
      const historyRefusal = historyRefusalMessage(error);
      if (historyRefusal !== null) {
        this.#report(request, error);
        return operatorNeeded(historyRefusal);
      }
      // Who delivers tells of the event, so it is no internal failure of this request.
      if (isUnreadableAuditEvent(error)) return operatorNeeded(AuditDeliveryStandsStillMessage);
      return this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return internalFailure();
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(
      this.options.reportInternalFailure,
      "WorkHttpRoutes",
      request,
      error,
    );
  }

  async #dispatch(route: MatchedRoute, request: Request): Promise<Response> {
    switch (route.kind) {
      case RouteKind.Tasks:
        if (request.method !== "GET") return methodNotAllowed("GET");
        await requireEmptyBody(request);
        return await this.#tasks(async () => await this.options.tasks.listTasks(route.page));
      case RouteKind.Claimed:
        if (request.method !== "GET") return methodNotAllowed("GET");
        await requireEmptyBody(request);
        return await this.#tasks(async () => await this.options.tasks.listClaimedTasks(route.page));
      case RouteKind.Detail:
        if (request.method !== "GET") return methodNotAllowed("GET");
        await requireEmptyBody(request);
        return this.#detail(route.taskId);
      case RouteKind.Claim:
        if (request.method !== "PUT") return methodNotAllowed("PUT");
        return this.#claim(route.taskId, await readJson(request, decodeWorkClaimRequest));
      case RouteKind.Release:
        if (request.method !== "DELETE") return methodNotAllowed("DELETE");
        await requireEmptyBody(request);
        return releaseResponse(await this.options.tasks.releaseTask(route.taskId, route.request));
      case RouteKind.Free:
        if (request.method !== "PUT") return methodNotAllowed("PUT");
        return releaseResponse(await this.options.tasks.freeTask(route.actionId, await readJson(request, decodeWorkFreeRequest)));
      case RouteKind.Completion:
        if (request.method !== "PUT") return methodNotAllowed("PUT");
        return this.#complete(
          route.actionId,
          await readCompletionJson(request),
        );
      case RouteKind.Audit:
        if (request.method !== "GET") return methodNotAllowed("GET");
        await requireEmptyBody(request);
        return jsonResponse(200, await this.options.audit.search(route.request, request.signal));
    }
  }

  async #tasks(list: () => Promise<ProjectionRead<WorkTaskSnapshot>>): Promise<Response> {
    // Asked first: an instance taken up between the two reads is then told once too often, and never left out unnoticed.
    const unrecorded = await this.options.hasUnrecordedInstances();
    const { value, freshness } = await list();
    return taskSnapshotResponse({ value: unrecorded ? { ...value, unrecordedInstances: true } : value, freshness });
  }

  async #detail(taskId: PublicWorkTaskId): Promise<Response> {
    const detail = await this.options.tasks.getTaskDetail(taskId);
    return detail === null
      ? notFound()
      : jsonResponse(200, decodePublicTaskDetail(detail));
  }

  async #claim(taskId: PublicWorkTaskId, request: WorkClaimRequest): Promise<Response> {
    const result = await this.options.tasks.claimTask(taskId, request);
    switch (result.kind) {
      case "claimed":
        return jsonResponse(201, decodeWorkClaimResult(result.result));
      case "idempotent":
        return jsonResponse(200, decodeWorkClaimResult(result.result));
      case "conflict":
        return conflict();
      case "notFound":
        return notFound();
    }
  }

  async #complete(actionId: string, request: WorkCompletionRequest): Promise<Response> {
    const serviceResult = await this.options.tasks.completeTask(actionId, request);
    if ("state" in serviceResult) return completionResponse(serviceResult);
    switch (serviceResult.kind) {
      case "result":
        return completionResponse(serviceResult.result);
      case "completionUnderway":
        return errorResponse(409, PublicApiErrorCode.CompletionUnderway,
          "An earlier completion of this task is on its way, and it is not known yet whether the engine took it. This one was not stored, and nothing of it was sent. The earlier one goes on by itself, at the latest after the platform's next start; sent again under its own action ID, it tells how it ended.");
      case "conflict":
        return conflict();
      case "notFound":
        return notFound();
      case "formValueIncompatible":
        return formValueIncompatible();
      case "formValidationFailed":
        return formValidationFailed(serviceResult.issues);
    }
  }
}

function matchRoute(requestUrl: string): MatchedRoute | null {
  const url = new URL(requestUrl);
  const target = `${url.pathname}${url.search}${url.hash}`;
  const completion = matchWorkTaskCompletionPath(target);
  if (completion !== null) return { kind: RouteKind.Completion, actionId: completion };
  const freed = matchFreedClaimPath(target);
  if (freed !== null) return { kind: RouteKind.Free, actionId: freed };
  const claimed = matchClaimedTasksPath(target);
  if (claimed !== null) return { kind: RouteKind.Claimed, page: pageRequest(claimed, WorkTaskList.Claimed) };
  const audit = matchWorkAuditPath(target);
  if (audit !== null) return { kind: RouteKind.Audit, request: audit };
  if (url.search.length > 0) {
    const release = matchWorkTaskReleasePath(target);
    if (release !== null) return { kind: RouteKind.Release, ...release };
  } else {
    const claim = matchWorkTaskClaimPath(target);
    if (claim !== null) return { kind: RouteKind.Claim, taskId: claim };
  }
  const detail = matchWorkTaskPath(target);
  if (detail !== null) return { kind: RouteKind.Detail, taskId: detail };
  const tasks = matchWorkTasksPath(target);
  return tasks === null ? null : { kind: RouteKind.Tasks, page: pageRequest(tasks, WorkTaskList.Inbox) };
}

/** A place that cannot be read is refused before anything is asked. */
function pageRequest({ after, ...search }: ListPageQuery, list: WorkTaskList): WorkTaskPageRequest {
  return { ...search, ...(after === undefined ? {} : { after: decodeTaskPlace(after, list) }) };
}

async function readJson<Result>(
  request: Request,
  decoder: (value: unknown) => Result,
): Promise<Result> {
  const mediaType = request.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase();
  if (mediaType !== "application/json") throw unsupportedMediaType();
  const bytes = await readBody(request, WorkMutationBodyByteLimit);
  if (bytes.byteLength === 0) throw invalidTransport();
  try {
    return decoder(parseWireJson(bytes));
  } catch (error: unknown) {
    if (error instanceof CallerIdentifierTooLongError) throw new WorkHttpRequestError(400, PublicApiErrorCode.InvalidRequest, error.message);
    throw invalidTransport();
  }
}

async function readCompletionJson(request: Request): Promise<WorkCompletionRequest> {
  const mediaType = request.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase();
  if (mediaType !== "application/json") throw unsupportedMediaType();
  const bytes = await readBody(request, StructuredWorkCompletionRequestBodyByteLimit);
  if (bytes.byteLength === 0) throw invalidTransport();
  let decoded: WorkCompletionRequest;
  try {
    decoded = decodeWorkCompletionRequest(parseWireJson(bytes, workCompletionRequestSignedPositions));
  } catch {
    throw invalidTransport();
  }
  if (!("schemaVersion" in decoded) && bytes.byteLength > LegacyWorkCompletionRequestBodyByteLimit) {
    throw payloadTooLarge(LegacyWorkCompletionRequestBodyByteLimit);
  }
  return decoded;
}

async function requireEmptyBody(request: Request): Promise<void> {
  if (request.headers.get("content-type") !== null) throw invalidTransport();
  if ((await readBody(request, WorkMutationBodyByteLimit)).byteLength !== 0) throw invalidTransport();
}

async function readBody(request: Request, limit: number): Promise<Uint8Array> {
  const claimed = request.headers.get("content-length");
  if (claimed !== null) {
    if (!/^[0-9]+$/u.test(claimed)) throw invalidTransport();
    const length = Number(claimed);
    if (!Number.isSafeInteger(length)) throw invalidTransport();
    if (length > limit) throw payloadTooLarge(limit);
  }
  if (request.body === null) return new Uint8Array();
  const reader = request.body.getReader();
  const chunks: Uint8Array[] = [];
  let length = 0;
  while (true) {
    const next = await reader.read().catch((error: unknown) => {
      throw error instanceof TypeError ? invalidTransport() : error;
    });
    if (next.done) break;
    if (next.value.byteLength > limit - length) {
      await reader.cancel().catch(() => undefined);
      throw payloadTooLarge(limit);
    }
    chunks.push(next.value);
    length += next.value.byteLength;
  }
  const bytes = new Uint8Array(length);
  let offset = 0;
  for (const chunk of chunks) {
    bytes.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return bytes;
}

function releaseResponse(result: ReleaseServiceResult): Response {
  switch (result.kind) {
    case "released":
    case "idempotent":
      return jsonResponse(200, decodeWorkReleaseResult(result.result));
    case "completionUnderway":
      return errorResponse(409, PublicApiErrorCode.CompletionUnderway,
        "A completion of this task is on its way, and it is not known yet whether the engine took it. Until that is decided, the task stays with whoever claimed it. Nothing was changed.");
    case "conflict":
      return conflict();
    case "notFound":
      return notFound();
  }
}

function completionResponse(result: WorkCompletionResult): Response {
  const exact = decodeWorkCompletionResult(result);
  return jsonResponse(exact.state === "indeterminate" ? 202 : 200, exact);
}

function taskSnapshotResponse(read: ProjectionRead<WorkTaskSnapshot>): Response {
  const response = jsonResponse(200, decodeWorkTaskSnapshot(read.value));
  if (read.freshness !== null) {
    for (const [name, value] of Object.entries(
      projectionFreshnessResponseHeaders(read.freshness),
    )) {
      response.headers.set(name, value);
    }
  }
  return response;
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), {
    status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

function invalidRequest(cause?: TypeError): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest,
    cause instanceof CallerIdentifierTooLongError || cause instanceof FindTextError || cause instanceof ListPlaceError ? cause.message : "The Work request is invalid.");
}

/** One text for every reason, since a task that is hidden from this person must not read differently from one that is gone. */
function notFound(): Response {
  return errorResponse(404, PublicApiErrorCode.NotFound, "This task is not open for you. It may be completed or in other hands, or its Process instance may have gone on, ended or been stopped. If you expected to find it here, ask an operator.");
}

function conflict(): Response {
  return errorResponse(409, PublicApiErrorCode.Conflict, "The Work action conflicts with current state.");
}

function formValueIncompatible(): Response {
  return errorResponse(422, PublicApiErrorCode.FormValueIncompatible, "What was submitted does not fit what the task asks for now.");
}

function formValidationFailed(
  issues: readonly [FormValidationIssue, ...FormValidationIssue[]],
): Response {
  return jsonResponse(422, decodeWorkApiErrorResponse({
    error: {
      code: PublicApiErrorCode.FormValidationFailed,
      message: "The structured Work form submission is invalid.",
      issues,
    },
  }));
}

function forbidden(message: string): Response {
  return errorResponse(403, PublicApiErrorCode.Forbidden, message);
}

function snapshotUnavailable(message: string): Response {
  return errorResponse(503, PublicApiErrorCode.WorkSnapshotUnavailable, message);
}

function operatorNeeded(message: string): Response {
  return errorResponse(503, PublicApiErrorCode.OperatorNeeded, message);
}

function unavailableMessage(error: WorkSnapshotUnavailableError): string {
  if (error instanceof WorkTaskNotFoundError) {
    return error.isTooEarly
      ? "This task was not found, and the engine knows no such Process instance. Check the address. The platform found its engine less than an hour ago, so it cannot say for certain yet that there is none: once the hour is over, it can."
      : "This task was not found. It may be done already, or its Process instance ended or was stopped. The platform could not ask every Process instance that may have it, so none of that is certain: try again later, or ask an operator. A claim on it stays as it is.";
  }
  if (error instanceof WorkTaskNotRecordedYetError) {
    return "The Process instance of this task runs, but the platform has not taken it up yet. Try again in a few minutes. If that does not help, ask an operator.";
  }
  if (error instanceof WorkTaskNeedsNotKnownError) {
    return "What this task asks for cannot be read at the moment. Open it again in a moment; if that does not help, tell whoever runs the platform.";
  }
  return error instanceof WorkTaskNotKnownError
    ? "This task cannot be read at the moment. Nothing was changed, and a claim on it stays as it is. Try again in a moment."
    : "The current Work snapshot is unavailable.";
}

function internalFailure(): Response {
  return errorResponse(500, PublicApiErrorCode.InternalFailure, "The Work request could not be completed.");
}

function methodNotAllowed(allow: string): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for this Work route.");
  response.headers.set("allow", allow);
  return response;
}

function errorResponse(status: number, code: string, message: string): Response {
  const body = { error: { code, message } } as PublicApiErrorResponse<string>;
  return jsonResponse(status, body);
}

class WorkHttpRequestError extends Error {
  readonly status: number;
  readonly code: string;

  constructor(
    status: number,
    code: string,
    message: string,
  ) {
    super(message);
    this.name = "WorkHttpRequestError";
    this.status = status;
    this.code = code;
  }
}

function invalidTransport(): WorkHttpRequestError {
  return new WorkHttpRequestError(400, PublicApiErrorCode.InvalidRequest, "The Work request is invalid.");
}

function unsupportedMediaType(): WorkHttpRequestError {
  return new WorkHttpRequestError(415, PublicApiErrorCode.UnsupportedMediaType, "Work mutations require application/json.");
}

function payloadTooLarge(limit: number): WorkHttpRequestError {
  return new WorkHttpRequestError(
    413,
    PublicApiErrorCode.PayloadTooLarge,
    `The Work mutation body exceeds ${limit} bytes.`,
  );
}
