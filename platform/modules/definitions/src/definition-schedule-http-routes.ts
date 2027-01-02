import {
  decodeCanonicalUtcInstant,
  definitionScheduleOccurrenceLimit,
  matchDefinitionScheduleOccurrencesPath,
  matchDefinitionSchedulePath,
  matchDefinitionSchedulesPath,
  PublicApiErrorCode,
  reportInternalFailure,
  unansweredRetrySeconds,
  undecidedStartRetrySeconds,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionSchedule as PublicDefinitionSchedule,
  DefinitionScheduleListResponse,
  DefinitionScheduleOccurrenceListResponse,
  InternalFailureReporter,
} from "@bpmn-lean/platform-contracts";
import { engineRefusalReason } from "@bpmn-lean/platform-engine-gateway";

import { StartKeptBackError } from "./contracts.js";
import { keptBackWords, withPopulationWords } from "./engine-population-words.js";
import {
  DefinitionScheduleConflict,
  DefinitionScheduleConflictError,
  DefinitionScheduleNotInForceError,
  DefinitionScheduleState,
  DefinitionScheduleUnansweredError,
  DefinitionScheduleValidationError,
  definitionScheduleIdTaken,
  definitionScheduleOutcomeUnknown,
  definitionScheduleUnconfirmed,
  definitionScheduleUnserved,
} from "./definition-schedule-contracts.js";
import type {
  DefinitionSchedule,
  DefinitionScheduleReference,
} from "./definition-schedule-contracts.js";
import type {
  DefinitionDeploymentService,
} from "./definition-deployment-service.js";
import {
  errorResponse,
  jsonResponse,
  methodNotAllowed,
  requireNoQuery,
} from "./definition-http-responses.js";
import {
  toPublicDefinition,
} from "./definition-public-values.js";
import {
  readDefinitionScheduleRequest,
} from "./definition-schedule-http-request.js";
import type {
  DefinitionScheduleService,
} from "./definition-schedule-service.js";
import {
  HttpRequestFailure,
  requireEmptyRequestBody,
} from "./http-request.js";
import type { RequestOperator } from "./http-request.js";

const DefinitionScheduleRouteKind = {
  Collection: "collection",
  Occurrences: "occurrences",
  Item: "item",
} as const;

type DefinitionScheduleRoute =
  | Readonly<{
      kind: typeof DefinitionScheduleRouteKind.Collection | typeof DefinitionScheduleRouteKind.Occurrences;
      processId: string;
      version: number;
    }>
  | Readonly<{
      kind: typeof DefinitionScheduleRouteKind.Item;
      processId: string;
      version: number;
      scheduleId: string;
    }>;

type ScheduleOperations = Pick<
  DefinitionScheduleService,
  "put" | "get" | "list" | "delete" | "occurrences"
>;
type DefinitionReader = Pick<
  DefinitionDeploymentService,
  "getDefinitionMetadata"
>;

/** What is so with the planned start of `error`, and who can end it. A schedule that the engine had once may have fired before it was gone. */
function takenIdWords({ record: { reference: { scheduleId }, state, cancellationOrigin } }: DefinitionScheduleNotInForceError): string {
  const isCancelled = state === DefinitionScheduleState.Cancelling;
  const wasSent = (isCancelled ? cancellationOrigin : state) === DefinitionScheduleState.Scheduled;
  const other = "a start with this ID is already planned there for the same process and version number, by another installation on the same engine " +
    "or by an earlier one of your own, as from before an update. It can stay there even after its date, so ask whoever runs the platform to end it.";
  const name = `the planned start "${scheduleId}"`;
  const found = wasSent ? `The engine does not have it any more: ${other} The list of process instances tells whether it began one.` : `The engine has not taken it, so it starts nothing: ${other}`;
  if (isCancelled) return `The cancellation of ${name} is stored, so it is not planned later either. It is complete only once the ID is free. ${found}`;
  return `T${name.slice(1)} is stored here, but does not stand in the engine. ${found} Do not count on its date: start the process by hand then, or plan another date with another ID.`;
}

/** Likewise, where the engine does not have it for another reason. */
function notInForceWords({ record: { reference: { scheduleId }, state }, status }: DefinitionScheduleNotInForceError): string {
  const isCancelled = state === DefinitionScheduleState.Cancelling;
  const ask = "Tell whoever runs the platform, whose log says more.";
  if (status === definitionScheduleUnserved) {
    return `The ${isCancelled ? "cancellation of the " : ""}planned start "${scheduleId}" is stored here, but the engine has not taken the start, because it lacks something that this version of the process needs. So it starts nothing. ${ask} Do not count on its date until the platform tells it as scheduled.`;
  }
  const doubt = "what the engine has does not fit what is stored here, so nobody can say whether it starts an instance at its date.";
  return isCancelled
    ? `The cancellation of the planned start "${scheduleId}" is stored, but not confirmed: ${doubt} ${ask}`
    : `The planned start "${scheduleId}" is stored here, but not confirmed: ${doubt} ${ask} Before you start the process by hand, look in the list of process instances whether it began one.`;
}

/**
 * Why a planned start that is stored is in the way, and what to do instead. Advice that can begin an instance comes with what to look at first, so
 * that nobody gets two.
 */
function conflictWords({ conflict, scheduleId }: DefinitionScheduleConflictError): string {
  const named = scheduleId === null ? "another planned start, which the list of this version does not show," : `the planned start "${scheduleId}"`;
  const start = `${named[0]!.toUpperCase()}${named.slice(1)}`;
  switch (conflict) {
    case DefinitionScheduleConflict.DateHeld:
      return `${start} has this date already, and a date of a version takes only one at a time. Read how it stands. To plan a further one, choose another date and another ID.`;
    case DefinitionScheduleConflict.DateNotFreed:
      return `${start} still has this date: its cancellation is stored, but not confirmed, so it may still start its instance. Read it again: that confirms the cancellation as soon as the engine answers. When it is told as cancelled, the date can be planned again with another ID.`;
    case DefinitionScheduleConflict.IdUsed:
      return `${start} has another date. An ID keeps its date for good, also after a cancellation, so nothing was planned now. Choose another ID for this date.`;
    case DefinitionScheduleConflict.PastCancelling:
      return `${start} cannot be cancelled any more, since its date has come. Read it again: it tells whether it started an instance, and that instance can be cancelled by itself. While it is still told as scheduled, the engine has not answered yet, so ask again after a moment.`;
    case DefinitionScheduleConflict.NotRemovableYet:
      return `${start} cannot be removed yet, because a late request for it may still reach the engine. Remove it again in a few minutes.`;
    case DefinitionScheduleConflict.Removed:
      return `${start} was removed by another request in the meantime. Read the planned starts of this version again before you plan anew.`;
    default:
      return assertNever(conflict);
  }
}

/**
 * What whoever sent a request is told that the engine did not answer: of a wish that is stored, that its end is open, and of one that is not, that nothing
 * was planned. A reading of planned starts says nothing of changes, since it takes up what is open of them.
 */
function unansweredResponse(method: string, isOfDates: boolean, { record }: DefinitionScheduleUnansweredError): Response {
  if (record !== null && method !== "GET") {
    const open = record.state === DefinitionScheduleState.Cancelling
      ? `The cancellation of the planned start "${record.reference.scheduleId}" is stored, but the engine has not answered yet, so the start may still begin its instance at its date. Cancel it again in a moment: that tells how it stands, and does nothing twice.`
      : `The planned start "${record.reference.scheduleId}" is stored, but the engine has not answered yet, so nobody can say whether the engine has it. Do not count on its date until it is told as scheduled. Send the same request again in a moment, with the same ID and date: it tells how it stands, and plans nothing twice.`;
    return errorResponse(503, PublicApiErrorCode.StartUndecided, open, { "retry-after": String(undecidedStartRetrySeconds) });
  }
  const what = method !== "GET" ? "nobody can say whether it has this date. Nothing was planned by this request. Try again in a moment, with the same ID."
    : isOfDates ? "the dates cannot be told. Nothing was changed. Try again in a moment." : "nobody can say how what is planned stands. Try again in a moment.";
  return errorResponse(503, PublicApiErrorCode.EngineUnanswered, `The engine does not answer at the moment, so ${what}`, { "retry-after": String(unansweredRetrySeconds) });
}

/** Fetch-compatible definition scheduling boundary with no Temporal representation. */
export class DefinitionScheduleHttpRoutes {
  readonly #schedules: ScheduleOperations;
  readonly #definitions: DefinitionReader;
  readonly #reportInternalFailure: InternalFailureReporter;
  readonly #operator: RequestOperator;

  /** `operator` tells who plans and cancels, `null` for somebody who may not. Reading is for everybody signed in. */
  constructor(
    schedules: ScheduleOperations,
    definitions: DefinitionReader,
    reportInternalFailure: InternalFailureReporter,
    operator: RequestOperator,
  ) {
    this.#operator = operator;
    this.#schedules = schedules;
    this.#definitions = definitions;
    this.#reportInternalFailure = reportInternalFailure;
  }

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let route: DefinitionScheduleRoute | null;
    try {
      route = matchRoute(url.pathname);
    } catch (error: unknown) {
      if (error instanceof TypeError) {
        return errorResponse(
          400,
          PublicApiErrorCode.InvalidRequest,
          "The definition schedule route identity is malformed.",
        );
      }
      throw error;
    }
    if (route === null) {
      return null;
    }
    try {
      return await this.#handleRoute(route, request, url);
    } catch (error: unknown) {
      return this.#errorResponse(request, route, error);
    }
  }

  #errorResponse(request: Request, route: DefinitionScheduleRoute, error: unknown): Response {
    if (error instanceof HttpRequestFailure) {
      return errorResponse(error.status, error.code, error.message);
    }
    if (error instanceof DefinitionScheduleConflictError) {
      return errorResponse(
        409,
        PublicApiErrorCode.Conflict,
        conflictWords(error),
      );
    }
    if (error instanceof DefinitionScheduleNotInForceError) {
      return error.status === definitionScheduleIdTaken
        ? errorResponse(409, PublicApiErrorCode.ScheduleIdTaken, takenIdWords(error))
        : errorResponse(409, PublicApiErrorCode.ScheduleNotInForce, notInForceWords(error));
    }
    if (error instanceof DefinitionScheduleValidationError) {
      return errorResponse(422, PublicApiErrorCode.InvalidRequest, error.message);
    }
    const report = (failure: unknown): void => { reportInternalFailure(this.#reportInternalFailure, "DefinitionScheduleHttpRoutes", request, failure); };
    if (error instanceof DefinitionScheduleUnansweredError) {
      if (error.cause !== undefined) report(error.cause);
      return unansweredResponse(request.method, route.kind === DefinitionScheduleRouteKind.Occurrences, error);
    }
    report(error instanceof StartKeptBackError ? error.cause : error);
    return error instanceof StartKeptBackError
      ? errorResponse(503, PublicApiErrorCode.OperatorNeeded, keptBackWords(error))
      : internalFailure(error);
  }

  async #handleRoute(
    route: DefinitionScheduleRoute,
    request: Request,
    url: URL,
  ): Promise<Response> {
    switch (route.kind) {
      case DefinitionScheduleRouteKind.Collection:
        return request.method === "GET"
          ? await this.#list(route, request, url)
          : methodNotAllowed("GET");
      case DefinitionScheduleRouteKind.Occurrences:
        return request.method === "GET"
          ? await this.#occurrences(route, request, url)
          : methodNotAllowed("GET");
      case DefinitionScheduleRouteKind.Item:
        switch (request.method) {
          case "PUT":
            return this.#operator() === null ? forbidden() : await this.#put(route, request, url);
          case "GET":
            return await this.#get(route, request, url);
          case "DELETE":
            return this.#operator() === null ? forbidden() : await this.#delete(route, request, url);
          default:
            return methodNotAllowed("DELETE, GET, PUT");
        }
      default:
        return assertNever(route);
    }
  }

  async #put(
    route: Extract<DefinitionScheduleRoute, { kind: "item" }>,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    const input = await readDefinitionScheduleRequest(request);
    const reference = scheduleReference(route);
    if (await this.#definitions.getDefinitionMetadata(reference) === null) {
      return notFound("The definition version was not found.");
    }
    const result = await this.#schedules.put({
      ...reference,
      dueAt: input.dueAt,
    });
    return jsonResponse(
      result.created ? 201 : 200,
      toPublicSchedule(result.schedule),
    );
  }

  async #get(
    route: Extract<DefinitionScheduleRoute, { kind: "item" }>,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    await requireEmptyRequestBody(request, "Definition schedule GET");
    const reference = scheduleReference(route);
    const schedule = await this.#schedules.get(reference);
    return schedule === null
      ? notFound("The definition schedule was not found.")
      : jsonResponse(200, toPublicSchedule(schedule));
  }

  async #list(
    route: Readonly<{ processId: string; version: number }>,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    await requireEmptyRequestBody(request, "Definition schedule list");
    const reference = definitionReference(route);
    const definition = await this.#definitions.getDefinitionMetadata(reference);
    if (definition === null) {
      return notFound("The definition version was not found.");
    }
    const { schedules, unnamed } = await this.#schedules.list(reference);
    const result = {
      definition: toPublicDefinition(definition),
      schedules: schedules.map(toPublicSchedule),
      ...unnamed === 0 ? {} : { unnamed },
    } as const satisfies DefinitionScheduleListResponse;
    return jsonResponse(200, result);
  }

  async #occurrences(
    route: Readonly<{ processId: string; version: number }>,
    request: Request,
    url: URL,
  ): Promise<Response> {
    const query = occurrenceQuery(url);
    await requireEmptyRequestBody(request, "Definition schedule occurrences");
    const reference = definitionReference(route);
    if (await this.#definitions.getDefinitionMetadata(reference) === null) {
      return notFound("The definition version was not found.");
    }
    const listed = await this.#schedules.occurrences(reference, query.from, query.limit);
    const result = {
      definition: toPublicDefinition(listed.definition),
      timerStart: { ...listed.timerStart },
      occurrences: listed.occurrences.map((occurrence) => ({ dueAt: occurrence.dueAt })),
    } as const satisfies DefinitionScheduleOccurrenceListResponse;
    return jsonResponse(200, result);
  }

  async #delete(
    route: Extract<DefinitionScheduleRoute, { kind: "item" }>,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    await requireEmptyRequestBody(request, "Definition schedule DELETE");
    const reference = scheduleReference(route);
    const schedule = await this.#schedules.delete(reference);
    return schedule === null
      ? notFound("The definition schedule was not found. A request to plan it may still be under way: ask again before you rely on it.")
      : jsonResponse(200, toPublicSchedule(schedule));
  }
}

function forbidden(): Response {
  return errorResponse(403, PublicApiErrorCode.Forbidden, "Only members of the operations group can plan a start for a date or cancel one. This request changed nothing.");
}

function matchRoute(pathname: string): DefinitionScheduleRoute | null {
  const item = matchDefinitionSchedulePath(pathname);
  if (item !== null) {
    return { kind: DefinitionScheduleRouteKind.Item, ...item };
  }
  const occurrences = matchDefinitionScheduleOccurrencesPath(pathname);
  if (occurrences !== null) {
    return { kind: DefinitionScheduleRouteKind.Occurrences, ...occurrences };
  }
  const collection = matchDefinitionSchedulesPath(pathname);
  return collection === null
    ? null
    : { kind: DefinitionScheduleRouteKind.Collection, ...collection };
}

const canonicalLimit = /^[1-9][0-9]*$/u;

/** The optional `from` (a canonical UTC instant) and `limit` (1 to the maximum) query fields, each at most once. */
function occurrenceQuery(url: URL): Readonly<{ from: string | null; limit: number }> {
  const malformed = (message: string) => new HttpRequestFailure(400, PublicApiErrorCode.InvalidRequest, message);
  const keys = [...url.searchParams.keys()];
  if (keys.some((key) => key !== "from" && key !== "limit") || new Set(keys).size !== keys.length) {
    throw malformed("The occurrence query accepts only one from and one limit.");
  }
  const from = url.searchParams.get("from");
  const rawLimit = url.searchParams.get("limit");
  if (from !== null) {
    try {
      decodeCanonicalUtcInstant(from, "from");
    } catch {
      throw malformed("from must be a canonical UTC instant.");
    }
  }
  if (rawLimit === null) return { from, limit: definitionScheduleOccurrenceLimit.default };
  const limit = Number(rawLimit);
  if (!canonicalLimit.test(rawLimit) || limit > definitionScheduleOccurrenceLimit.maximum) {
    throw malformed(`limit must be an integer from 1 to ${String(definitionScheduleOccurrenceLimit.maximum)}.`);
  }
  return { from, limit };
}

function definitionReference(
  route: Readonly<{ processId: string; version: number }>,
): Readonly<{ processId: string; version: number }> {
  return { processId: route.processId, version: route.version };
}

function scheduleReference(
  route: Readonly<{
    processId: string;
    version: number;
    scheduleId: string;
  }>,
): DefinitionScheduleReference {
  return { ...definitionReference(route), scheduleId: route.scheduleId };
}

function toPublicSchedule(
  schedule: DefinitionSchedule,
): PublicDefinitionSchedule {
  const base = {
    scheduleId: schedule.scheduleId,
    definition: toPublicDefinition(schedule.definition),
    timerStart: { ...schedule.timerStart },
    dueAt: schedule.dueAt,
  };
  switch (schedule.status) {
    case DefinitionScheduleState.Scheduled:
    case DefinitionScheduleState.Missed:
    case DefinitionScheduleState.Cancelled:
    case definitionScheduleOutcomeUnknown:
      return { ...base, status: schedule.status, instance: null };
    case definitionScheduleIdTaken:
    case definitionScheduleUnserved:
    case definitionScheduleUnconfirmed:
      return { ...base, status: schedule.status, instance: null, cancelling: schedule.cancelling };
    case DefinitionScheduleState.Refused: {
      const refusalReason = engineRefusalReason(schedule.refusal);
      return { ...base, status: schedule.status, instance: null, refusal: schedule.refusal, ...(refusalReason === null ? {} : { refusalReason }) };
    }
    case DefinitionScheduleState.Started:
      return {
        ...base,
        status: schedule.status,
        instance: {
          processInstanceId: schedule.instance.processInstanceId,
          definition: toPublicDefinition(schedule.instance.definition),
        },
      };
    default:
      return assertNever(schedule);
  }
}

function notFound(message: string): Response {
  return errorResponse(404, PublicApiErrorCode.NotFound, message);
}

function internalFailure(error: unknown): Response {
  return errorResponse(
    500,
    PublicApiErrorCode.InternalFailure,
    withPopulationWords("The definition schedule request could not be completed.", error),
  );
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported definition schedule route: ${String(value)}`);
}
