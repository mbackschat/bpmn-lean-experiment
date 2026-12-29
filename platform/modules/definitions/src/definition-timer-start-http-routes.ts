import {
  PublicApiErrorCode, decodePutTimerStartRequest, decodeTimerStartChangeResponse, decodeTimerStartListResponse, matchDefinitionTimerStartPath,
  matchTimerStartsPath, parseWireJson, reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PublicApiErrorResponse, PutTimerStartRequest, TimerStartApiErrorCodes } from "@bpmn-lean/platform-contracts";

import type { DefinitionReference } from "./contracts.js";
import { jsonResponse } from "./definition-http-responses.js";
import type { DefinitionTimerStartService } from "./definition-timer-start-service.js";
import { HttpRequestFailure, readBoundedBody, requireEmptyRequestBody } from "./http-request.js";

type DefinitionTimerStartHttpRoutesOptions = Readonly<{
  timers: Pick<DefinitionTimerStartService, "change" | "list">;
  /** The operator who asks, `null` for somebody outside the operations group. */
  operator: () => Readonly<{ actorId: string }> | null;
  reportInternalFailure: InternalFailureReporter;
}>;

type Route = Readonly<{ kind: "list" }> | Readonly<{ kind: "timer"; reference: DefinitionReference }>;

const requestBodyLimit = 1_024;

/** Tells the operations group which timers start instances by themselves, and holds and releases them. */
export class DefinitionTimerStartHttpRoutes {
  constructor(private readonly options: DefinitionTimerStartHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let route: Route | null;
    try {
      route = routeOf(url);
    } catch {
      return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The timer request is invalid.");
    }
    if (route === null) return null;
    const method = route.kind === "list" ? "GET" : "PUT";
    if (request.method !== method) {
      const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for this timer route.");
      response.headers.set("allow", method);
      return response;
    }
    try {
      const operator = this.options.operator();
      if (operator === null) return errorResponse(403, PublicApiErrorCode.Forbidden, "The timers are for the operations group only.");
      if (route.kind === "timer") return await this.#change(route.reference, await readChange(request), operator.actorId);
      await requireEmptyRequestBody(request, "The list of timers");
      return jsonResponse(200, decodeTimerStartListResponse(await this.options.timers.list()));
    } catch (error: unknown) {
      if (error instanceof HttpRequestFailure) return errorResponse(error.status, error.code, error.message);
      reportInternalFailure(this.options.reportInternalFailure, "DefinitionTimerStartHttpRoutes", request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, "The timer request could not be completed.");
    }
  }

  async #change(reference: DefinitionReference, { state, revision }: PutTimerStartRequest, actorId: string): Promise<Response> {
    const changed = await this.options.timers.change({ reference, state, revision, actorId });
    switch (changed.kind) {
      case "changed":
        return jsonResponse(200, decodeTimerStartChangeResponse({ timerStart: changed.timer, alsoHeld: changed.alsoHeld }));
      case "notFound":
        return errorResponse(404, PublicApiErrorCode.NotFound, "There is no such definition version with a Timer start.");
      case "superseded":
        return conflict(`Version ${reference.version} is no longer the current one. The timer to change is that of version ${changed.version}.`);
      case "otherRevision":
        return conflict("Somebody changed this timer meanwhile. Nothing was changed now.");
      case "ended":
        return conflict("This timer has ended and starts nothing more. Nothing was changed.");
      case "unconfirmed":
        return conflict(changed.isRegistered
          ? "The engine has not confirmed yet that this timer is held, so it cannot be released. It is asked again until it answers; release the timer then."
          : "The engine has not registered this version yet, so its timer cannot be released. Release it once the version is registered.");
    }
  }
}

function routeOf(url: URL): Route | null {
  if (matchTimerStartsPath(`${url.pathname}${url.search}`)) return { kind: "list" };
  const reference = matchDefinitionTimerStartPath(url.pathname);
  if (reference === null) return null;
  if (url.search !== "") throw new TypeError("the timer of a version takes no query");
  return { kind: "timer", reference };
}

async function readChange(request: Request): Promise<PutTimerStartRequest> {
  if (request.headers.get("content-type") !== "application/json") {
    throw new HttpRequestFailure(415, PublicApiErrorCode.UnsupportedMediaType, "A change of a timer requires application/json.");
  }
  const bytes = await readBoundedBody(request, requestBodyLimit, {
    empty: "The change of a timer must not be empty.", tooLarge: `The change of a timer exceeds ${requestBodyLimit} bytes.`,
  });
  try {
    return decodePutTimerStartRequest(parseWireJson(bytes));
  } catch {
    throw new HttpRequestFailure(400, PublicApiErrorCode.InvalidRequest, "A change of a timer names its state, active or held, and the revision it was made on.");
  }
}

function conflict(message: string): Response {
  return errorResponse(409, PublicApiErrorCode.Conflict, message);
}

function errorResponse(status: number, code: typeof TimerStartApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } } satisfies PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]>);
}
