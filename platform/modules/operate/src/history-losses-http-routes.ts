import {
  PublicApiErrorCode,
  assumedRetentionMs,
  decodePublicHistoryLosses,
  matchHistoryLossesPath,
  reportInternalFailure,
} from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, InternalFailureReporter, PublicActionHistoryCheck, PublicApiErrorResponse, PublicHistoryLosses } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { requireBodylessGet } from "./bodyless-get.js";
import { EngineRetention } from "./engine-retention.js";
import { publicHistoryInstances } from "./history-instances.js";
import type { HistoryInstancesReading } from "./history-instances.js";

type FoundByCheck = Extract<PublicActionHistoryCheck, Readonly<{ checkedAt: string }>>;

/** What the platform's store tells: `recovery` is `null` where no recovery Worker reads the histories. */
export type HistoryLossesReading = Readonly<{
  withGap: HistoryInstancesReading;
  recovery: Readonly<{
    atRisk: Readonly<{ instances: number; oldestReadAtEpochMs: number | null }>;
    givenUp: HistoryInstancesReading;
    actionHistory: Omit<FoundByCheck, "checkedAt"> & Readonly<{ checkedAtEpochMs: number }> | Readonly<{ checkedAtEpochMs: null; isLate: boolean }>;
  }> | null;
}>;

type HistoryLossesHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  engine: Readonly<{ historyRetentionMs(): Promise<number | null> }>;
  /** At risk is a history that was last read whole more than `atRiskAfterMs` ago. */
  read(atRiskAfterMs: number): Promise<HistoryLossesReading>;
  /** Told at every reading of each instance that the answer only counts, since its record cannot be read. */
  reportDamaged(failure: DiagnosedFailure): void;
  reportInternalFailure: InternalFailureReporter;
}>;

/**
 * Tells the operations group how many histories lack steps and how many may come to, from half the retention period on: then
 * there is as much time left as has passed. An engine that does not tell the period hides nothing: the shortest one is taken
 * where `EngineRetention` has none.
 */
export class HistoryLossesHttpRoutes {
  readonly #retention: EngineRetention;

  constructor(private readonly options: HistoryLossesHttpRoutesOptions) {
    this.#retention = new EngineRetention(options.engine);
  }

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
    const { retentionMs, failure } = await this.#retention.read();
    if (failure !== null) this.#report(request, failure.error);
    const { withGap, recovery } = await this.options.read(Math.floor((retentionMs ?? assumedRetentionMs) / 2));
    return decodePublicHistoryLosses({
      withGap: publicHistoryInstances(withGap, this.options.reportDamaged),
      retentionMs,
      recovery: recovery === null
        ? null
        : {
            atRisk: { instances: recovery.atRisk.instances, oldestReadAt: instant(recovery.atRisk.oldestReadAtEpochMs) },
            givenUp: publicHistoryInstances(recovery.givenUp, this.options.reportDamaged),
            actionHistory: publicCheck(recovery.actionHistory),
          },
    });
  }

  #internalFailure(request: Request, error: unknown): Response {
    this.#report(request, error);
    return errorResponse(500, PublicApiErrorCode.InternalFailure, "The history losses could not be read.");
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "HistoryLossesHttpRoutes", request, error);
  }
}

function publicCheck(check: NonNullable<HistoryLossesReading["recovery"]>["actionHistory"]): PublicActionHistoryCheck {
  if (check.checkedAtEpochMs === null) return { checkedAt: null, isLate: check.isLate };
  const { checkedAtEpochMs, ...found } = check;
  return { ...found, checkedAt: new Date(checkedAtEpochMs).toISOString() };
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
