import {
  PublicApiErrorCode, decodeHistoryDeletionWish, decodePublicHistoryDeletion, decodePublicHistoryDeletionChange, historyDeletionBodyByteLimit,
  matchHistoryDeletionChangePath, matchHistoryDeletionPath, parseWireJson, reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { HistoryDeletionChangeApiErrorCodes, HistoryDeletionWish, InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";
import { readBoundedBody } from "./bounded-body.js";
import type { HistoryDeletionChange, HistoryDeletionService } from "./history-deletion.js";

type HistoryDeletionHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  /** `null` in local mode, which never deletes an instance. */
  deletion: Pick<HistoryDeletionService, "read" | "change"> | null;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Tells the operations group whether ended instances are deleted and how many would go, and takes its changes of that. */
export class HistoryDeletionHttpRoutes {
  constructor(private readonly options: HistoryDeletionHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    const target = `${url.pathname}${url.search}`;
    let revision: number | null;
    try {
      revision = matchHistoryDeletionChangePath(target);
      if (revision === null && !matchHistoryDeletionPath(target)) return null;
    } catch {
      return invalidRequest();
    }
    const [method, surface] = revision === null
      ? ["GET", OperationsAuthorizationSurface.HistoryDeletion] as const : ["PUT", OperationsAuthorizationSurface.HistoryDeletionChange] as const;
    if (request.method !== method) return methodNotAllowed(method);
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, surface) !== OperationsAuthorizationDecision.Permitted) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "The deletion of ended instances is forbidden.");
      }
      return revision === null ? await this.#read(request) : await this.#change(request, actor.id, revision);
    } catch (error: unknown) {
      reportInternalFailure(this.options.reportInternalFailure, "HistoryDeletionHttpRoutes", request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, "The deletion of ended instances could not be read or changed.");
    }
  }

  async #read(request: Request): Promise<Response> {
    try {
      await requireBodylessGet(request, (_method, length) => {
        if (length !== 0) throw new TypeError("the request has no body");
      });
    } catch {
      return invalidRequest();
    }
    const { deletion } = this.options;
    if (deletion === null) return jsonResponse(200, decodePublicHistoryDeletion({ deletion }));
    const { canBeTurnedOn, changes, counted } = await deletion.read();
    return jsonResponse(200, decodePublicHistoryDeletion({
      deletion: { canBeTurnedOn, changes: changes.map(publicChange), counted: counted === null ? null : publicCount(counted) },
    }));
  }

  async #change(request: Request, actorId: string, revision: number): Promise<Response> {
    if (request.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase() !== "application/json") {
      return errorResponse(415, PublicApiErrorCode.UnsupportedMediaType, "The change must be JSON.");
    }
    let wish: HistoryDeletionWish;
    try {
      wish = decodeHistoryDeletionWish(parseWireJson(await readBoundedBody(request, historyDeletionBodyByteLimit, {
        invalid: () => new TypeError("the length of the change is invalid"), tooLarge: () => new BodyTooLarge(),
      })));
    } catch (error: unknown) {
      return error instanceof BodyTooLarge ? errorResponse(413, PublicApiErrorCode.PayloadTooLarge, "The change is too large.") : invalidRequest();
    }
    const answer = await this.options.deletion?.change(actorId, revision, wish) ?? { kind: "notAvailable" as const };
    switch (answer.kind) {
      case "changed":
        return jsonResponse(200, decodePublicHistoryDeletionChange(publicChange(answer.change)));
      case "conflict":
        return errorResponse(409, PublicApiErrorCode.Conflict, "Somebody else changed the deletion of ended instances meanwhile. Nothing was changed by this request.");
      case "notAvailable":
        return errorResponse(409, PublicApiErrorCode.DeletionNotAvailable, "This installation cannot delete ended instances. Nothing was changed.");
    }
  }
}

class BodyTooLarge extends Error {}

function publicChange({ changedAtEpochMs, deletesFromEpochMs, ...change }: HistoryDeletionChange) {
  return { ...change, changedAt: new Date(changedAtEpochMs).toISOString(), deletesFrom: deletesFromEpochMs === null ? null : new Date(deletesFromEpochMs).toISOString() };
}

function publicCount({ countedAtEpochMs, ...counted }: NonNullable<Awaited<ReturnType<HistoryDeletionService["read"]>>["counted"]>) {
  return { ...counted, countedAt: new Date(countedAtEpochMs).toISOString() };
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The request for the deletion of ended instances is invalid.");
}

function methodNotAllowed(allowed: string): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the deletion of ended instances.");
  response.headers.set("allow", allowed);
  return response;
}

function errorResponse(status: number, code: typeof HistoryDeletionChangeApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
