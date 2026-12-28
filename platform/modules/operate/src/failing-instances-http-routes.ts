import {
  PublicApiErrorCode,
  compareFailingInstances,
  decodePublicFailingInstances,
  matchFailingInstancesPath,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type {
  FailingInstanceReason,
  InternalFailureReporter,
  PublicApiErrorResponse,
  PublicFailingInstance,
  PublicFailingInstances,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";

/** What the engine tells: the instances whose step it fails to carry out again and again, and whether there are more. */
export type FailingInstancesReading = Readonly<{
  instances: readonly Readonly<{ processInstanceId: string; reason: FailingInstanceReason; sinceEpochMs: number | null }>[];
  more: boolean;
}>;

type FailingInstancesHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  engine: Readonly<{ failingInstances(): Promise<FailingInstancesReading> }>;
  /** The platform's record of an instance, whose start may not be confirmed yet; `null` where it has none. */
  find(processInstanceId: string): Promise<Readonly<{ instance: PublicProcessInstanceIdentity; confirmed: boolean }> | null>;
  reportInternalFailure: InternalFailureReporter;
}>;

/**
 * Tells the operations group the instances the engine fails to carry on. The engine is asked with every request, and nothing
 * is stored. Such an instance may be in no other list: one whose start failed so was never confirmed.
 */
export class FailingInstancesHttpRoutes {
  constructor(private readonly options: FailingInstancesHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    try {
      if (!matchFailingInstancesPath(`${url.pathname}${url.search}`)) return null;
    } catch {
      return invalidRequest();
    }
    if (request.method !== "GET") return methodNotAllowed();
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, OperationsAuthorizationSurface.IncidentList) !== OperationsAuthorizationDecision.Permitted) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "The failing instances are forbidden.");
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
      return jsonResponse(200, await this.#list(request));
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  async #list(request: Request): Promise<PublicFailingInstances> {
    const { instances: told, more } = await this.options.engine.failingInstances();
    const instances: PublicFailingInstance[] = [];
    let unnamed = 0;
    for (const { processInstanceId, reason, sinceEpochMs } of told) {
      const record = await this.#find(request, processInstanceId);
      if (record === null) unnamed += 1;
      else instances.push({
        instance: record.instance, start: !record.confirmed, reason, since: sinceEpochMs === null ? null : new Date(sinceEpochMs).toISOString(),
      });
    }
    return decodePublicFailingInstances({ instances: instances.sort(compareFailingInstances), unnamed, more });
  }

  /** A record that cannot be read hides its own instance's name alone. */
  async #find(request: Request, processInstanceId: string): ReturnType<FailingInstancesHttpRoutesOptions["find"]> {
    try {
      return await this.options.find(processInstanceId);
    } catch (error: unknown) {
      this.#report(request, error);
      return null;
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The failing instances could not be read.");
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "FailingInstancesHttpRoutes", request, error);
  }
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The failing instances request is invalid.");
}

function methodNotAllowed(): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the failing instances.");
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
