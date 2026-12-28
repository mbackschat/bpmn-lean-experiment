import {
  PublicApiErrorCode,
  assumedRetentionMs,
  decodePublicHistoryLosses,
  matchHistoryLossesPath,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PublicApiErrorResponse, PublicHistoryLosses, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { silenceLimitMs } from "@bpmn-lean/platform-recovery-runtime";

import { requireBodylessGet } from "./bodyless-get.js";

/** How many instances the store counted, and the ones it names of them. */
export type HistoryInstancesReading = Readonly<{ count: number; first: readonly PublicProcessInstanceIdentity[] }>;

/** What the platform's store tells: `recovery` is `null` where no recovery Worker reads the histories. */
export type HistoryLossesReading = Readonly<{
  withGap: HistoryInstancesReading;
  recovery: Readonly<{
    atRisk: Readonly<{ instances: number; oldestReadAtEpochMs: number | null }>;
    unknown: HistoryInstancesReading & Readonly<{ sinceEpochMs: number | null }>;
    givenUp: HistoryInstancesReading;
  }> | null;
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
 * there is as much time left as has passed. An engine that does not tell the period within `silenceLimitMs` hides nothing: the
 * period it told last is taken, and the shortest one where it told none since this process began.
 */
export class HistoryLossesHttpRoutes {
  #lastRetentionMs: number | null = null;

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
    const { withGap, recovery } = await this.options.read(Math.floor((retentionMs ?? assumedRetentionMs) / 2));
    return decodePublicHistoryLosses({
      withGap,
      retentionMs,
      recovery: recovery === null
        ? null
        : {
            atRisk: { instances: recovery.atRisk.instances, oldestReadAt: instant(recovery.atRisk.oldestReadAtEpochMs) },
            unknown: { count: recovery.unknown.count, first: recovery.unknown.first, since: instant(recovery.unknown.sinceEpochMs) },
            givenUp: recovery.givenUp,
          },
    });
  }

  async #retentionMs(request: Request): Promise<number | null> {
    // The client sets no deadline of its own, and the numbers of the store wait for this answer.
    let timer: ReturnType<typeof setTimeout> | undefined;
    const silence = new Promise<never>((_resolve, reject) => {
      timer = setTimeout(() => { reject(new Error("the engine did not tell in time for how long Temporal keeps an ended Run")); }, silenceLimitMs);
    });
    try {
      const asked = this.options.engine.historyRetentionMs().then((retentionMs) => { this.#lastRetentionMs = retentionMs ?? this.#lastRetentionMs; });
      await Promise.race([asked, silence]);
    } catch (error: unknown) {
      this.#report(request, error);
    } finally {
      clearTimeout(timer);
    }
    return this.#lastRetentionMs;
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The history losses could not be read.");
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "HistoryLossesHttpRoutes", request, error);
  }
}

function instant(epochMs: number | null): string | null {
  return epochMs === null ? null : new Date(epochMs).toISOString();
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
