import {
  PublicApiErrorCode,
  assumedRetentionMs,
  decodePublicHistoryLosses,
  matchHistoryLossesPath,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PublicApiErrorResponse, PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";

/** What the platform's store tells: `atRisk` is `null` where it does not hold when a history was read. */
export type HistoryLossesReading = Readonly<{
  withGap: number;
  atRisk: Readonly<{ instances: number; oldestReadAtEpochMs: number | null }> | null;
}>;

type HistoryLossesHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  engine: Readonly<{ historyRetentionMs(): Promise<number | null> }>;
  /** At risk is a history that was last read whole more than `atRiskAfterMs` ago. */
  read(atRiskAfterMs: number): Promise<HistoryLossesReading>;
  reportInternalFailure: InternalFailureReporter;
}>;

/**
 * Tells the operations group how many histories lack steps and how many may come to, from half the retention period on: then
 * there is as much time left as has passed. An engine that does not tell the period hides nothing; the shortest one is taken.
 */
export class HistoryLossesHttpRoutes {
  constructor(private readonly options: HistoryLossesHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    try {
      if (!matchHistoryLossesPath(`${url.pathname}${url.search}`)) return null;
    } catch {
      return invalidRequest();
    }
    if (request.method !== "GET") return methodNotAllowed();
    try {
      const actor = this.options.actors.resolveActor();
      if (this.options.authorization.decide(actor, OperationsAuthorizationSurface.IncidentList) !== OperationsAuthorizationDecision.Permitted) {
        return errorResponse(403, PublicApiErrorCode.Forbidden, "The history losses are forbidden.");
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
      return jsonResponse(200, await this.#losses(request));
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  async #losses(request: Request): Promise<PublicHistoryLosses> {
    const retentionMs = await this.#retentionMs(request);
    const { withGap, atRisk } = await this.options.read(Math.floor((retentionMs ?? assumedRetentionMs) / 2));
    const oldest = atRisk?.oldestReadAtEpochMs ?? null;
    return decodePublicHistoryLosses({
      withGap, retentionMs, atRisk: atRisk === null ? null : { instances: atRisk.instances, oldestReadAt: oldest === null ? null : new Date(oldest).toISOString() },
    });
  }

  async #retentionMs(request: Request): Promise<number | null> {
    try {
      return await this.options.engine.historyRetentionMs();
    } catch (error: unknown) {
      this.#report(request, error);
      return null;
    }
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The history losses could not be read.");
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "HistoryLossesHttpRoutes", request, error);
  }
}

function invalidRequest(): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The history losses request is invalid.");
}

function methodNotAllowed(): Response {
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the history losses.");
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
