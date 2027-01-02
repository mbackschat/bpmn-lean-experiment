import {
  decodeProcessInstanceSearchPage,
  matchProcessInstancesPath,
  PublicApiErrorCode,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type {
  InternalFailureReporter,
  ProcessInstanceSearchRequest,
  PublicApiErrorResponse,
} from "@bpmn-lean/platform-contracts";

import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import type {
  ProcessInstanceSearchService,
} from "./process-instance-search-service.js";

const canonicalNonnegativeInteger = /^[0-9]+$/u;

export type ProcessInstanceHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  search: Pick<ProcessInstanceSearchService, "searchProcessInstances">;
  reportInternalFailure: InternalFailureReporter;
}>;

/**
 * Fetch-compatible search boundary over confirmed starts. Everybody may search the identities, only the operations group their business
 * keys and who started them: another person gets no member for them, and a filter for a key is refused before anything is read.
 */
export class ProcessInstanceHttpRoutes {
  constructor(private readonly options: ProcessInstanceHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    let searchRequest: ProcessInstanceSearchRequest | null;
    try {
      const url = new URL(request.url);
      searchRequest = matchProcessInstancesPath(
        `${url.pathname}${url.search}${url.hash}`,
      );
    } catch (error: unknown) {
      if (error instanceof TypeError) {
        return invalidRequest();
      }
      throw error;
    }
    if (searchRequest === null) {
      return null;
    }
    if (request.method !== "GET") {
      return methodNotAllowed();
    }
    try {
      await requireEmptyBody(request);
    } catch (error: unknown) {
      if (error instanceof InvalidSearchRequestError) {
        return invalidRequest();
      }
      return this.#internalFailure(request, error);
    }

    try {
      const actor = this.options.actors.resolveActor();
      const sees = (surface: OperationsAuthorizationSurface): boolean => this.options.authorization.decide(actor, surface) === OperationsAuthorizationDecision.Permitted;
      const seesKeys = sees(OperationsAuthorizationSurface.BusinessKeys);
      if (!seesKeys && searchRequest.businessKey !== undefined) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "Only the operations group can see business keys and search by them.");
      }
      const shown = { reportUnread: (failure: unknown) => { this.#report(request, failure); } };
      const page = decodeProcessInstanceSearchPage(await this.options.search.searchProcessInstances(
        searchRequest, seesKeys ? shown : undefined, sees(OperationsAuthorizationSurface.InstanceStarters) ? shown : undefined,
      ));
      return jsonResponse(200, page);
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return internalFailure();
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "ProcessInstanceHttpRoutes", request, error);
  }
}

async function requireEmptyBody(request: Request): Promise<void> {
  if (request.headers.get("content-type") !== null) {
    throw new InvalidSearchRequestError();
  }
  const claimedLength = request.headers.get("content-length");
  if (claimedLength !== null) {
    if (!canonicalNonnegativeInteger.test(claimedLength)) {
      throw new InvalidSearchRequestError();
    }
    const length = Number(claimedLength);
    if (!Number.isSafeInteger(length) || length !== 0) {
      throw new InvalidSearchRequestError();
    }
  }
  if (request.body === null) {
    return;
  }
  const reader = request.body.getReader();
  while (true) {
    const result = await reader.read();
    if (result.done) {
      return;
    }
    if (result.value.byteLength > 0) {
      await reader.cancel().catch(() => undefined);
      throw new InvalidSearchRequestError();
    }
  }
}

function invalidRequest(): Response {
  return errorResponse(
    400,
    PublicApiErrorCode.InvalidRequest,
    "The Process-instance search request is invalid.",
  );
}

function methodNotAllowed(): Response {
  return errorResponse(
    405,
    PublicApiErrorCode.MethodNotAllowed,
    "The HTTP method is not allowed for this Process-instance route.",
    { allow: "GET" },
  );
}

function internalFailure(): Response {
  return errorResponse(
    500,
    PublicApiErrorCode.InternalFailure,
    "The Process-instance search request could not be completed.",
  );
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), {
    status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

function errorResponse(
  status: number,
  code: PublicApiErrorResponse["error"]["code"] | typeof PublicApiErrorCode.Forbidden,
  message: string,
  headers: Readonly<Record<string, string>> = {},
): Response {
  return new Response(JSON.stringify({ error: { code, message } }), {
    status,
    headers: {
      "content-type": "application/json; charset=utf-8",
      ...Object.fromEntries(new Headers(headers)),
    },
  });
}

class InvalidSearchRequestError extends Error {}
