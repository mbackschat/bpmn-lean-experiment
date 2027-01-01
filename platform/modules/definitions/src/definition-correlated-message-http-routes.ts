import {
  CallerIdentifierTooLongError,
  CorrelatedMessageApiErrorCodes,
  correlatedMessagePublicationAnswer,
  correlatedMessageRetrySeconds,
  decodePutDefinitionCorrelatedMessagePublicationRequest,
  matchDefinitionCorrelatedMessagePublicationPath,
  matchDefinitionCorrelatedMessagesPath,
  parseWireJson,
  PublicApiErrorCode,
  reportInternalFailure,
  singleTextBodyByteLimit,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionCorrelatedMessagePublication,
  InternalFailureReporter,
  PublicApiErrorResponse,
  PutDefinitionCorrelatedMessagePublicationRequest,
} from "@bpmn-lean/platform-contracts";

import {
  DefinitionCorrelatedMessagePublishStatus,
  DefinitionCorrelatedMessageUnavailableError,
} from "./definition-correlated-message-contracts.js";
import type {
  DefinitionCorrelatedMessageOperations,
} from "./definition-correlated-message-contracts.js";
import { populationWords } from "./engine-population-words.js";
import {
  errorResponse,
  jsonResponse,
  methodNotAllowed,
  requireNoQuery,
} from "./definition-http-responses.js";
import {
  HttpRequestFailure,
  readBoundedBody,
  requireEmptyRequestBody,
} from "./http-request.js";
import type { RequestOperator } from "./http-request.js";

/** Fetch-compatible boundary for definition-scoped target-free Message publication. */
export class DefinitionCorrelatedMessageHttpRoutes {
  readonly #operations: DefinitionCorrelatedMessageOperations;
  readonly #reportInternalFailure: InternalFailureReporter;
  readonly #operator: RequestOperator;

  constructor(
    operations: DefinitionCorrelatedMessageOperations,
    reportInternalFailure: InternalFailureReporter,
    operator: RequestOperator,
  ) {
    this.#operations = operations;
    this.#reportInternalFailure = reportInternalFailure;
    this.#operator = operator;
  }

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let capabilitiesMatch;
    let publicationMatch;
    try {
      capabilitiesMatch = matchDefinitionCorrelatedMessagesPath(url.pathname);
      publicationMatch = matchDefinitionCorrelatedMessagePublicationPath(url.pathname);
    } catch (error: unknown) {
      if (error instanceof TypeError) {
        return errorResponse(
          400,
          PublicApiErrorCode.InvalidRequest,
          error instanceof CallerIdentifierTooLongError ? error.message : "The correlated Message route identity is malformed.",
        );
      }
      throw error;
    }
    if (capabilitiesMatch !== null) {
      if (request.method !== "GET") return methodNotAllowed("GET");
      try {
        requireNoQuery(request, url);
        await requireEmptyRequestBody(request, "correlated Message capability GET");
        const result = await this.#operations.describe(capabilitiesMatch);
        return result === null
          ? notFound("The definition version was not found.")
          : jsonResponse(200, result);
      } catch (error: unknown) {
        return this.#errorResponse(request, error);
      }
    }
    if (publicationMatch === null) return null;
    if (request.method !== "PUT") return methodNotAllowed("PUT");
    if (this.#operator() === null) {
      return errorResponse(403, PublicApiErrorCode.Forbidden, "Only members of the operations group can send a Message to a waiting instance. This request sent nothing.");
    }
    try {
      requireNoQuery(request, url);
      const input = await readPublicationRequest(request);
      const result = await this.#operations.publish({
        definition: {
          processId: publicationMatch.processId,
          version: publicationMatch.version,
        },
        commandId: publicationMatch.commandId,
        ...input,
      });
      switch (result.status) {
        case DefinitionCorrelatedMessagePublishStatus.Resolved:
          if ("cause" in result) this.#report(request, result.cause);
          return publicationResponse(result.publication);
        case DefinitionCorrelatedMessagePublishStatus.DefinitionNotFound:
          return notFound("The definition version was not found.");
        case DefinitionCorrelatedMessagePublishStatus.CapabilityNotFound:
          return notFound("The correlated Message capability was not found.");
        case DefinitionCorrelatedMessagePublishStatus.IdentityConflict:
          return errorResponse(
            409,
            PublicApiErrorCode.Conflict,
            "The command identity conflicts with another correlated Message publication.",
          );
        default:
          return assertNever(result);
      }
    } catch (error: unknown) {
      return this.#errorResponse(request, error);
    }
  }

  #errorResponse(request: Request, error: unknown): Response {
    if (error instanceof HttpRequestFailure) {
      return errorResponse(error.status, error.code, error.message);
    }
    // The engine's refusal code stays server-side: the public code names the condition, not the engine's vocabulary.
    if (error instanceof DefinitionCorrelatedMessageUnavailableError) {
      return correlationUnavailable("The deployment does not serve correlated Messages.");
    }
    this.#report(request, error);
    // Only the engine tells which Messages the called processes of other files wait for.
    const words = populationWords(error);
    return words === null ? internalFailure() : correlationUnavailable(`The Messages of this version cannot be told now, and nothing was sent by this request. ${words}`);
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.#reportInternalFailure, "DefinitionCorrelatedMessageHttpRoutes", request, error);
  }
}

/**
 * What a publication is told whose request got no answer in time, `null` for any other request. The Message may be on its way still,
 * as where the engine told that it does not know, so the status is the same.
 */
export function unansweredCorrelatedMessage(request: Request): Response | null {
  if (request.method !== "PUT") return null;
  try {
    if (matchDefinitionCorrelatedMessagePublicationPath(new URL(request.url).pathname) === null) return null;
  } catch {
    return null;
  }
  const body = {
    error: {
      code: PublicApiErrorCode.EngineUnanswered,
      message: "The request got no answer in time, and the Message may still be delivered. Send exactly the same request again: the answer then tells what became of it, and it is not delivered twice.",
    },
  } as const satisfies PublicApiErrorResponse<typeof CorrelatedMessageApiErrorCodes[number]>;
  return jsonResponse(503, body, { "retry-after": String(correlatedMessageRetrySeconds) });
}

function publicationResponse(publication: DefinitionCorrelatedMessagePublication): Response {
  const { status, retryAfterSeconds } = correlatedMessagePublicationAnswer(publication.resolution);
  return jsonResponse(status, publication, retryAfterSeconds === undefined ? {} : { "retry-after": String(retryAfterSeconds) });
}

async function readPublicationRequest(
  request: Request,
): Promise<PutDefinitionCorrelatedMessagePublicationRequest> {
  if (request.headers.get("content-type") !== "application/json") {
    throw new HttpRequestFailure(
      415,
      PublicApiErrorCode.UnsupportedMediaType,
      "Correlated Message publication requires application/json.",
    );
  }
  const bytes = await readBoundedBody(request, singleTextBodyByteLimit, {
    empty: "The correlated Message publication body must not be empty.",
    tooLarge: `The correlated Message publication exceeds ${singleTextBodyByteLimit} bytes.`,
  });
  let value: unknown;
  try {
    value = parseWireJson(bytes);
  } catch {
    throw invalidRequest(
      "The correlated Message publication must be valid UTF-8 JSON whose numbers are canonical safe integers, negative only as an Integer value.",
    );
  }
  try {
    return decodePutDefinitionCorrelatedMessagePublicationRequest(value);
  } catch (error: unknown) {
    if (error instanceof TypeError) {
      throw invalidRequest("The correlated Message publication shape is invalid.");
    }
    throw error;
  }
}

function correlationUnavailable(message: string): Response {
  const body = {
    error: {
      code: PublicApiErrorCode.CorrelationUnavailable,
      message,
    },
  } as const satisfies PublicApiErrorResponse<typeof CorrelatedMessageApiErrorCodes[number]>;
  return jsonResponse(503, body);
}

function invalidRequest(message: string): HttpRequestFailure {
  return new HttpRequestFailure(400, PublicApiErrorCode.InvalidRequest, message);
}

function notFound(message: string): Response {
  return errorResponse(404, PublicApiErrorCode.NotFound, message);
}

function internalFailure(): Response {
  return errorResponse(
    500,
    PublicApiErrorCode.InternalFailure,
    "The correlated Message request could not be completed.",
  );
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported correlated Message result: ${String(value)}`);
}
