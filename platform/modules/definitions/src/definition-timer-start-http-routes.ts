import {
  PublicApiErrorCode, decodePostTimerStartDoneRequest, decodePutTimerStartRequest, decodeTimerStartChangeResponse, decodeTimerStartResponse,
  decodeTimerStartListResponse, matchDefinitionTimerStartDonePath, definitionTimerStartPath, matchDefinitionTimerStartPath, matchTimerStartsPath, parseWireJson, reportInternalFailure,
  unansweredRetrySeconds,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PostTimerStartDoneRequest, PublicApiErrorResponse, PutTimerStartRequest, TimerStartApiErrorCodes } from "@bpmn-lean/platform-contracts";

import type { DefinitionReference } from "./contracts.js";
import { jsonResponse } from "./definition-http-responses.js";
import type { DefinitionTimerStartService } from "./definition-timer-start-service.js";
import { HttpRequestFailure, readBoundedBody, requireEmptyRequestBody } from "./http-request.js";
import type { RequestOperator } from "./http-request.js";

type DefinitionTimerStartHttpRoutesOptions = Readonly<{
  timers: Pick<DefinitionTimerStartService, "change" | "get" | "list" | "markDone">;
  /** The operator who asks, `null` for somebody outside the operations group. */
  operator: RequestOperator;
  reportInternalFailure: InternalFailureReporter;
}>;

type Route = Readonly<{ kind: "list" }> | Readonly<{ kind: "timer" | "done"; reference: DefinitionReference }>;

const methods = { list: ["GET"], timer: ["GET", "PUT"], done: ["POST"] } as const satisfies Record<Route["kind"], readonly string[]>;

const requestBodyLimit = 1_024;

/** Tells the operations group which timers start instances by themselves, holds and releases them, and marks what they did not start as done. */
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
    const allowed: readonly string[] = methods[route.kind];
    if (!allowed.includes(request.method)) {
      const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for this timer route.");
      for (const method of allowed) response.headers.append("allow", method);
      return response;
    }
    try {
      const operator = this.options.operator();
      if (operator === null) return errorResponse(403, PublicApiErrorCode.Forbidden, "The timers are for the operations group only.");
      if (route.kind === "timer" && request.method === "GET") return await this.#timer(route.reference, request);
      if (route.kind === "timer") return await this.#change(route.reference, await readChange(request), operator.actorId);
      if (route.kind === "done") return await this.#done(route.reference, await readDone(request), operator.actorId);
      await requireEmptyRequestBody(request, "The list of timers");
      return jsonResponse(200, decodeTimerStartListResponse(await this.options.timers.list()));
    } catch (error: unknown) {
      if (error instanceof HttpRequestFailure) return errorResponse(error.status, error.code, error.message);
      reportInternalFailure(this.options.reportInternalFailure, "DefinitionTimerStartHttpRoutes", request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, "The timer request could not be completed.");
    }
  }

  async #timer(reference: DefinitionReference, request: Request): Promise<Response> {
    await requireEmptyRequestBody(request, "The timer of a version");
    const timerStart = await this.options.timers.get(reference);
    return timerStart === null ? noTimer() : jsonResponse(200, decodeTimerStartResponse({ timerStart }));
  }

  async #done(reference: DefinitionReference, done: PostTimerStartDoneRequest, actorId: string): Promise<Response> {
    const marked = await this.options.timers.markDone(reference, { ...done, actorId });
    switch (marked.kind) {
      case "marked":
        return jsonResponse(200, decodeTimerStartResponse({ timerStart: marked.timer }));
      case "notFound":
        return noTimer();
      case "otherCount":
        return conflict("The counts of this timer began anew meanwhile. Nothing was marked as done.");
    }
  }

  async #change(reference: DefinitionReference, { state, revision }: PutTimerStartRequest, actorId: string): Promise<Response> {
    const changed = await this.options.timers.change({ reference, state, revision, actorId });
    switch (changed.kind) {
      case "changed":
        return jsonResponse(200, decodeTimerStartChangeResponse({ timerStart: changed.timer, alsoHeld: changed.alsoHeld }));
      case "notFound":
        return noTimer();
      case "superseded":
        return conflict(`Version ${reference.version} is no longer the current one. The timer to change is that of version ${changed.version}.`);
      case "otherRevision": {
        const response = conflict("Somebody changed this timer meanwhile. Nothing was changed now.");
        response.headers.set("location", definitionTimerStartPath(reference.processId, reference.version));
        return response;
      }
      case "lost":
        return conflict(changed.isLater
          ? "The engine has lost the later version of this process. Nothing starts by itself until the process is deployed again. Nothing was changed."
          : "The engine has lost this version of the process, so its timer cannot be released. Nothing starts by itself until the process is deployed again.");
      case "ended":
        return conflict("This timer has ended and starts nothing more. Nothing was changed.");
      case "endUnconfirmed": {
        // No conflict: the same request can succeed as soon as the engine answers, so a program is to send it again.
        const response = errorResponse(503, PublicApiErrorCode.EngineUnanswered,
          "This timer had ended when the engine last told of it, and the engine does not answer now, so nobody can say whether it runs again. Nothing was changed. Try again in a moment.");
        response.headers.set("retry-after", String(unansweredRetrySeconds));
        return response;
      }
      case "unconfirmed":
        return conflict(changed.isRegistered
          ? "The engine has not confirmed yet that this timer is held, so it cannot be released. It is asked again until it answers; release the timer then."
          : "The engine has not registered this version yet, so its timer cannot be released. Release it once the version is registered.");
    }
  }
}

function routeOf(url: URL): Route | null {
  if (matchTimerStartsPath(`${url.pathname}${url.search}`)) return { kind: "list" };
  const timer = matchDefinitionTimerStartPath(url.pathname);
  const reference = timer ?? matchDefinitionTimerStartDonePath(url.pathname);
  if (reference === null) return null;
  if (url.search !== "") throw new TypeError("the timer of a version takes no query");
  return { kind: timer === null ? "done" : "timer", reference };
}

async function readChange(request: Request): Promise<PutTimerStartRequest> {
  return await readBody(request, decodePutTimerStartRequest, "A change of a timer names its state, active or held, and the revision it was made on.");
}

async function readDone(request: Request): Promise<PostTimerStartDoneRequest> {
  return await readBody(request, decodePostTimerStartDoneRequest, "Done names the reason of the dates, the code of a refusal and how many of them were seen.");
}

async function readBody<Body>(request: Request, decode: (value: unknown) => Body, invalid: string): Promise<Body> {
  if (request.headers.get("content-type") !== "application/json") {
    throw new HttpRequestFailure(415, PublicApiErrorCode.UnsupportedMediaType, "A change of a timer requires application/json.");
  }
  const bytes = await readBoundedBody(request, requestBodyLimit, {
    empty: "The change of a timer must not be empty.", tooLarge: `The change of a timer exceeds ${requestBodyLimit} bytes.`,
  });
  try {
    return decode(parseWireJson(bytes));
  } catch {
    throw new HttpRequestFailure(400, PublicApiErrorCode.InvalidRequest, invalid);
  }
}

function noTimer(): Response {
  return errorResponse(404, PublicApiErrorCode.NotFound, "There is no such definition version with a Timer start.");
}

function conflict(message: string): Response {
  return errorResponse(409, PublicApiErrorCode.Conflict, message);
}

function errorResponse(status: number, code: typeof TimerStartApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } } satisfies PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]>);
}
