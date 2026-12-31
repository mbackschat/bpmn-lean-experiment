import { PublicApiErrorCode, decodePublicStoppedInstances, matchStoppedInstancesPath, reportInternalFailure } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, InternalFailureReporter, PublicApiErrorResponse, PublicStoppedInstances } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";
import { stoppedInstancesPosition } from "./stopped-instance-row.js";
import type { StoppedInstancesPosition } from "./stopped-instance-row.js";

/** What the platform's store tells of the instances that stopped without a BPMN end; `damaged` says why some of them cannot be named, and is absent without any. */
export type StoppedInstancesReading = Omit<PublicStoppedInstances, "everyInstance" | "unnamed"> & Readonly<{ damaged?: readonly DiagnosedFailure[] }>;

type StoppedInstancesHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  /** The ones noticed last, or those before `after`. */
  read(after: StoppedInstancesPosition | null): Promise<StoppedInstancesReading>;
  /** Whether recovery Workers follow each instance, so that no stop waits for somebody to look. */
  everyInstance: boolean;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Tells the operations group which instances go on no more, since such an instance leaves every other list. */
export class StoppedInstancesHttpRoutes {
  /** The damaged ones that were reported, as the page asks again and again. */
  readonly #reported = new Set<string | undefined>();

  constructor(private readonly options: StoppedInstancesHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let after: StoppedInstancesPosition | null;
    try {
      const matched = matchStoppedInstancesPath(`${url.pathname}${url.search}`);
      if (matched === null) return null;
      after = matched.cursor === null ? null : stoppedInstancesPosition(matched.cursor);
    } catch {
      return invalidRequest();
    }
    if (request.method !== "GET") return methodNotAllowed();
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, OperationsAuthorizationSurface.IncidentList) !== OperationsAuthorizationDecision.Permitted) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "The stopped instances are forbidden.");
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
      const { damaged = [], ...reading } = await this.options.read(after);
      for (const failure of damaged) {
        if (this.#reported.has(failure.processInstanceId)) continue;
        this.#reported.add(failure.processInstanceId);
        reportInternalFailure(this.options.reportInternalFailure, "StoppedInstancesHttpRoutes", request, failure);
      }
      return jsonResponse(200, decodePublicStoppedInstances({
        ...reading, ...damaged.length === 0 ? {} : { unnamed: damaged.length }, everyInstance: this.options.everyInstance,
      }));
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    reportInternalFailure(this.options.reportInternalFailure, "StoppedInstancesHttpRoutes", request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The stopped instances could not be read.");
  }
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The stopped instances request is invalid.");
}

function methodNotAllowed(): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the stopped instances.");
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
