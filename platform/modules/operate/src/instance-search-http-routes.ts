import {
  PublicApiErrorCode,
  decodePublicInstanceSearch,
  matchInstanceSearchPath,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PublicApiErrorResponse } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";
import type { InstanceSearchService } from "./instance-search.js";

type InstanceSearchHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  search: Pick<InstanceSearchService, "tell">;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Tells the operations group how far the search for instances without a record is and what it found. It asks the engine nothing. */
export class InstanceSearchHttpRoutes {
  constructor(private readonly options: InstanceSearchHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    try {
      if (!matchInstanceSearchPath(`${url.pathname}${url.search}`)) return null;
    } catch {
      return invalidRequest();
    }
    if (request.method !== "GET") return methodNotAllowed();
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, OperationsAuthorizationSurface.IncidentList) !== OperationsAuthorizationDecision.Permitted) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "The instance search is forbidden.");
      }
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
    try {
      await requireBodylessGet(request, (_method, length) => {
        if (length !== 0) throw new TypeError("the request has no body");
      });
    } catch {
      return invalidRequest();
    }
    try {
      return jsonResponse(200, decodePublicInstanceSearch(await this.options.search.tell()));
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    reportInternalFailure(this.options.reportInternalFailure, "InstanceSearchHttpRoutes", request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The instance search could not be read.");
  }
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The instance search request is invalid.");
}

function methodNotAllowed(): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the instance search.");
  response.headers.set("allow", "GET");
  return response;
}

function errorResponse(
  status: number,
  code: PublicApiErrorResponse["error"]["code"] | typeof PublicApiErrorCode.Forbidden,
  message: string,
): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
