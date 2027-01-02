import {
  InstanceDeletedError,
  PublicApiErrorCode,
  deletedInstanceWords,
  decodePublicInstanceWaitingSteps,
  matchInstanceWaitingStepsPath,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { InstanceWaitingStepsApiErrorCodes, InternalFailureReporter, PublicInstanceWaitingSteps } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";

type InstanceWaitingStepsHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  /** `null` where no instance of that ID is registered. */
  read(processInstanceId: string): Promise<PublicInstanceWaitingSteps | null>;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Tells whoever may see the diagram of one instance why its due steps wait. */
export class InstanceWaitingStepsHttpRoutes {
  constructor(private readonly options: InstanceWaitingStepsHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let processInstanceId: string | null;
    try {
      processInstanceId = matchInstanceWaitingStepsPath(`${url.pathname}${url.search}`);
    } catch {
      return invalidRequest();
    }
    if (processInstanceId === null) return null;
    if (request.method !== "GET") {
      const refused = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the waiting steps.");
      refused.headers.set("allow", "GET");
      return refused;
    }
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, OperationsAuthorizationSurface.ExecutionDiagram) !== OperationsAuthorizationDecision.Permitted) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "The waiting steps are forbidden.");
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
      const told = await this.options.read(processInstanceId);
      return told === null
        ? errorResponse(404, PublicApiErrorCode.NotFound, "The Process instance is not known.")
        : jsonResponse(200, decodePublicInstanceWaitingSteps(told));
    } catch (error: unknown) {
      if (error instanceof InstanceDeletedError) return errorResponse(410, PublicApiErrorCode.InstanceDeleted, deletedInstanceWords("This Process instance", error));
      return this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    reportInternalFailure(this.options.reportInternalFailure, "InstanceWaitingStepsHttpRoutes", request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The waiting steps could not be read.");
  }
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The request for waiting steps is invalid.");
}

function errorResponse(status: number, code: typeof InstanceWaitingStepsApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
