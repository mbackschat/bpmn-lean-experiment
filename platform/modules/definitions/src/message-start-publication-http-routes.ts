import {
  decodePutMessageStartPublicationRequest,
  deletedInstanceWords,
  InstanceDeletedError,
  InvalidBusinessKeyError,
  matchMessageStartPublicationPath,
  MessageStartPublicationStatus,
  parseWireJson,
  PublicApiErrorCode,
  reportInternalFailure,
  undecidedStartRetrySeconds,
} from "@bpmn-lean/platform-contracts";
import type {
  InternalFailureReporter,
  MessageStartPublication,
  PutMessageStartPublicationRequest,
} from "@bpmn-lean/platform-contracts";

import { definitionProgramChangedCode } from "@bpmn-lean/platform-engine-gateway";

import { StartKeptBackError } from "./contracts.js";
import { keptBackWords, withPopulationWords } from "./engine-population-words.js";
import { heldStartMessage } from "./held-start-message.js";
import {
  MessageStartPublicationConflictError,
  MessageStartPublicationDeliveryUnavailableError,
  MessageStartPublicationNotFoundError,
  MessageStartPublicationProgramChangedError,
  MessageStartPublicationUnderWayError,
  MessageStartPublicationUnregisteredError,
  MessageStartPublicationValidationError,
} from "./message-start-publication-contracts.js";
import {
  errorResponse,
  jsonResponse,
  methodNotAllowed,
  requireNoQuery,
} from "./definition-http-responses.js";
import {
  HttpRequestFailure,
  readBoundedBody,
  requireCallerIdentifier,
  requireEmptyRequestBody,
} from "./http-request.js";
import type {
  MessageStartPublicationService,
} from "./message-start-publication-service.js";

/** 4,096 for the target and 3,072 for a business key of 255 characters, each written as an escape of twelve bytes. */
const publicationRequestBodyLimit = 7_168;

type PublicationOperations = Pick<
  MessageStartPublicationService,
  "put" | "get"
>;

/** What a publication, or a look at one, is told whose request got no answer in time, `null` for any other request. */
export function unansweredMessageStart(request: Request): Response | null {
  if (request.method !== "PUT" && request.method !== "GET") return null;
  try {
    return matchMessageStartPublicationPath(new URL(request.url).pathname) === null ? null : undecidedPublication();
  } catch {
    return null;
  }
}

function undecidedPublication(): Response {
  return errorResponse(
    503,
    PublicApiErrorCode.StartUndecided,
    "It cannot be confirmed yet whether this publication started an instance; one may already exist. Wait, then send exactly the same PUT again: that cannot start a second instance. Another publication ID can.",
    { "retry-after": String(undecidedStartRetrySeconds) },
  );
}

/** Global Fetch-compatible boundary for one immutable Message Start publication. */
export class MessageStartPublicationHttpRoutes {
  readonly #publications: PublicationOperations;
  readonly #reportInternalFailure: InternalFailureReporter;
  readonly #actorId: () => string;

  /** `actorId` tells who sends the request at hand. */
  constructor(
    publications: PublicationOperations,
    reportInternalFailure: InternalFailureReporter,
    actorId: () => string,
  ) {
    this.#actorId = actorId;
    this.#publications = publications;
    this.#reportInternalFailure = reportInternalFailure;
  }

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let match: Readonly<{ publicationId: string }> | null;
    try {
      match = matchMessageStartPublicationPath(url.pathname);
    } catch (error: unknown) {
      if (error instanceof TypeError) {
        return errorResponse(
          400,
          PublicApiErrorCode.InvalidRequest,
          "The Message Start publication identity is malformed.",
        );
      }
      throw error;
    }
    if (match === null) {
      return null;
    }
    try {
      switch (request.method) {
        case "PUT":
          return await this.#put(match.publicationId, request, url);
        case "GET":
          return await this.#get(match.publicationId, request, url);
        default:
          return methodNotAllowed("GET, PUT");
      }
    } catch (error: unknown) {
      return this.#errorResponse(request, error);
    }
  }

  #errorResponse(request: Request, error: unknown): Response {
    if (error instanceof MessageStartPublicationUnderWayError) return undecidedPublication();
    if (error instanceof HttpRequestFailure) {
      return errorResponse(error.status, error.code, error.message);
    }
    if (error instanceof MessageStartPublicationConflictError) {
      return errorResponse(
        409,
        PublicApiErrorCode.Conflict,
        heldStartMessage(error.held, "publication ID"),
      );
    }
    if (error instanceof InstanceDeletedError) {
      return errorResponse(410, PublicApiErrorCode.InstanceDeleted,
        `${deletedInstanceWords("The instance of this publication", error)} No other one was started. To start another instance, use a new publication ID.`);
    }
    if (error instanceof MessageStartPublicationNotFoundError) {
      return notFound("The exact definition version was not found.");
    }
    if (error instanceof MessageStartPublicationUnregisteredError) {
      return errorResponse(
        422,
        PublicApiErrorCode.InvalidRequest,
        "The engine has not registered this definition version, so nothing was published. Publish again once its deployment has completed.",
      );
    }
    if (error instanceof MessageStartPublicationProgramChangedError) {
      return errorResponse(
        422,
        PublicApiErrorCode.InvalidRequest,
        `Nothing was published (${definitionProgramChangedCode}). ${error.message}`,
      );
    }
    if (error instanceof MessageStartPublicationValidationError) {
      return errorResponse(
        422,
        PublicApiErrorCode.InvalidRequest,
        "The exact Message Start target is not admitted.",
      );
    }
    reportInternalFailure(
      this.#reportInternalFailure,
      "MessageStartPublicationHttpRoutes",
      request,
      error instanceof StartKeptBackError ? error.cause : error,
    );
    if (error instanceof StartKeptBackError) return errorResponse(503, PublicApiErrorCode.OperatorNeeded, keptBackWords(error));
    // The engine told nothing of a start that may have been sent, as of a direct start.
    if (error instanceof MessageStartPublicationDeliveryUnavailableError) return undecidedPublication();
    return internalFailure(error);
  }

  async #put(
    publicationId: string,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    requireCallerIdentifier(publicationId, "publicationId");
    const input = await readPublicationRequest(request);
    const result = await this.#publications.put(publicationId, input, this.#actorId());
    return jsonResponse(
      putStatus(result.created, result.publication),
      result.publication,
    );
  }

  async #get(
    publicationId: string,
    request: Request,
    url: URL,
  ): Promise<Response> {
    requireNoQuery(request, url);
    await requireEmptyRequestBody(request, "Message Start publication GET");
    const publication = await this.#publications.get(publicationId);
    // Another server may have the request under way, which this one cannot know.
    return publication === null
      ? notFound("The Message Start publication was not found. If its request was sent, it may still be under way, also at another server. Send the same PUT again, with the same publication ID: that tells what became of it, whereas another ID can start a second instance.")
      : jsonResponse(200, publication);
  }
}

async function readPublicationRequest(
  request: Request,
): Promise<PutMessageStartPublicationRequest> {
  if (request.headers.get("content-type") !== "application/json") {
    throw new HttpRequestFailure(
      415,
      PublicApiErrorCode.UnsupportedMediaType,
      "Message Start publication requires application/json.",
    );
  }
  const bytes = await readBoundedBody(request, publicationRequestBodyLimit, {
    empty: "The Message Start publication request body must not be empty.",
    tooLarge: "The Message Start publication request exceeds 7168 bytes.",
  });
  let value: unknown;
  try {
    value = parseWireJson(bytes);
  } catch {
    throw invalidRequest(
      "The Message Start publication request must be valid UTF-8 JSON whose numbers are canonical safe integers, negative only as an Integer value.",
    );
  }
  try {
    return decodePutMessageStartPublicationRequest(value);
  } catch (error: unknown) {
    if (error instanceof InvalidBusinessKeyError) throw new HttpRequestFailure(422, PublicApiErrorCode.InvalidRequest, error.message);
    if (error instanceof TypeError) {
      throw invalidRequest(
        "The Message Start publication request shape is invalid.",
      );
    }
    throw error;
  }
}

function putStatus(
  created: boolean,
  publication: MessageStartPublication,
): number {
  switch (publication.status) {
    case MessageStartPublicationStatus.Accepted:
      return created ? 201 : 200;
    case MessageStartPublicationStatus.Pending:
    case MessageStartPublicationStatus.Indeterminate:
      return 202;
    case MessageStartPublicationStatus.Refused:
      return 422;
    default:
      return assertNever(publication);
  }
}

function invalidRequest(message: string): HttpRequestFailure {
  return new HttpRequestFailure(
    400,
    PublicApiErrorCode.InvalidRequest,
    message,
  );
}

function notFound(message: string): Response {
  return errorResponse(404, PublicApiErrorCode.NotFound, message);
}

function internalFailure(error: unknown): Response {
  return errorResponse(
    500,
    PublicApiErrorCode.InternalFailure,
    withPopulationWords("The Message Start publication request could not be completed.", error),
  );
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported Message Start publication: ${String(value)}`);
}
