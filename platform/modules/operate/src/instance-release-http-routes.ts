import {
  EnginePopulationLook,
  PublicApiErrorCode,
  decodeInstanceReleaseRefusal,
  decodeInstanceReleaseRequest,
  decodeInstanceReleaseResult,
  decodePublicUnknownInstances,
  instanceReleaseBodyByteLimit,
  matchInstanceReleasePath,
  matchUnknownInstancesPath,
  parseWireJson,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, InstanceReleaseApiErrorCodes, InstanceReleaseRequest, InternalFailureReporter, PublicUnknownInstances } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";
import { readBoundedBody } from "./bounded-body.js";
import { publicHistoryInstances } from "./history-instances.js";
import { releasableFromEpochMs, unknownInstanceCause } from "./instance-release.js";
import type { InstanceReleaseService } from "./instance-release.js";

type InstanceReleaseHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  releases: Pick<InstanceReleaseService, "list" | "release">;
  /** Told at every reading of each past release, and of each released instance that runs again, that is only counted, since its record cannot be read. */
  reportDamaged(failure: DiagnosedFailure): void;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Tells the operations group which instances the engine does not know, and takes its releases of them. */
export class InstanceReleaseHttpRoutes {
  constructor(private readonly options: InstanceReleaseHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    const target = `${url.pathname}${url.search}`;
    let releaseId: string | null;
    try {
      releaseId = matchInstanceReleasePath(target);
      if (releaseId === null && !matchUnknownInstancesPath(target)) return null;
    } catch {
      return invalidRequest();
    }
    const [method, surface] = releaseId === null
      ? ["GET", OperationsAuthorizationSurface.UnknownInstanceList] as const : ["PUT", OperationsAuthorizationSurface.UnknownInstanceRelease] as const;
    if (request.method !== method) return methodNotAllowed(method);
    let actorId: string;
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, surface) !== OperationsAuthorizationDecision.Permitted) return forbidden();
      actorId = actor.id;
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
    if (releaseId !== null) return await this.#release(request, actorId, releaseId);
    try {
      await requireBodylessGet(request, (_method, length) => {
        if (length !== 0) throw new TypeError("the request has no body");
      });
    } catch {
      return invalidRequest();
    }
    try {
      return jsonResponse(200, await this.#list(request));
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  async #list(request: Request): Promise<PublicUnknownInstances> {
    const { finding: { look, known }, reading, retentionMs, failures } = await this.options.releases.list();
    for (const error of failures) this.#report(request, error);
    const sameSinceEpochMs = look === EnginePopulationLook.Same ? known?.sameSinceEpochMs ?? null : null;
    if (look === EnginePopulationLook.Same && sameSinceEpochMs === null) throw new Error("the engine is found and nobody knows since when");
    for (const failure of reading.unreadableReleases) this.options.reportDamaged(failure);
    return decodePublicUnknownInstances({
      ...reading,
      runningAgain: publicHistoryInstances(reading.runningAgain, this.options.reportDamaged),
      unreadableReleases: reading.unreadableReleases.length,
      population: look,
      olderSince: look === EnginePopulationLook.Same ? instant(known?.olderSinceEpochMs ?? null) : null,
      unreadable: sameSinceEpochMs === null ? 0 : reading.unreadable.length,
      instances: sameSinceEpochMs === null ? [] : reading.instances.map(({ instance, unknownSinceEpochMs, lastReadAtEpochMs }) => ({
        instance, cause: unknownInstanceCause(unknownSinceEpochMs, lastReadAtEpochMs, retentionMs),
        unknownSince: instant(unknownSinceEpochMs), lastReadAt: instant(lastReadAtEpochMs), releasableFrom: instant(releasableFromEpochMs(unknownSinceEpochMs, sameSinceEpochMs)),
      })),
    });
  }

  async #release(request: Request, actorId: string, releaseId: string): Promise<Response> {
    if (request.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase() !== "application/json") {
      return errorResponse(415, PublicApiErrorCode.UnsupportedMediaType, "The release must be JSON.");
    }
    let wanted: InstanceReleaseRequest;
    try {
      wanted = decodeInstanceReleaseRequest(parseWireJson(await readBoundedBody(request, instanceReleaseBodyByteLimit, {
        invalid: () => new TypeError("the length of the release is invalid"), tooLarge: () => new BodyTooLarge(),
      })));
    } catch (error: unknown) {
      return error instanceof BodyTooLarge ? errorResponse(413, PublicApiErrorCode.PayloadTooLarge, "The release is too large.") : invalidRequest();
    }
    try {
      const answer = await this.options.releases.release(actorId, releaseId, wanted);
      switch (answer.kind) {
        case "released":
          for (const failure of answer.damagedCounts ?? []) this.#report(request, failure);
          return jsonResponse(200, decodeInstanceReleaseResult({ releaseId, recordedAt: instant(answer.recordedAtEpochMs), released: wanted.processInstanceIds.length }));
        case "refused":
          return jsonResponse(409, decodeInstanceReleaseRefusal({ refused: answer.refused }));
        case "conflict":
          return errorResponse(409, PublicApiErrorCode.Conflict, "The release ID was used for another release.");
        case "forbidden":
          return forbidden();
        case "unanswered":
          if (answer.cause !== undefined) this.#report(request, answer.cause);
          return errorResponse(503, PublicApiErrorCode.EngineUnanswered, "Temporal did not answer for every instance, so nothing was released.");
      }
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The unknown instances could not be read or released.");
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "InstanceReleaseHttpRoutes", request, error);
  }
}

class BodyTooLarge extends Error {}

function instant(epochMs: number | null): string | null {
  return epochMs === null ? null : new Date(epochMs).toISOString();
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The request for unknown instances is invalid.");
}

function forbidden(): Response {
  return errorResponse(403, PublicApiErrorCode.Forbidden, "The unknown instances are forbidden.");
}

function methodNotAllowed(allowed: string): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the unknown instances.");
  response.headers.set("allow", allowed);
  return response;
}

function errorResponse(status: number, code: typeof InstanceReleaseApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
