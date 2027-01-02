import {
  DiagnosedFailure,
  EngineStandCause,
  FailureDiagnosis,
  PublicApiErrorCode,
  compareFailingInstances,
  compareStandingEngineParts,
  decodePublicFailingInstances,
  matchFailingInstancesPath,
  reportInternalFailure,
  unansweredMessagesShown,
  unansweredRetrySeconds,
} from "@bpmn-lean/platform-contracts";
import type {
  EnginePart,
  FailingInstanceReason,
  FailingInstancesApiErrorCodes,
  InstanceAsk,
  InternalFailureReporter,
  PublicEngineIngress,
  PublicEngineStand,
  PublicFailedSignal,
  PublicFailingInstance,
  PublicFailingInstances,
  PublicProcessInstanceIdentity,
  PublicStandingEnginePart,
  PublicWaitingRoom,
  SignalFailureReason,
} from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";

import { requireBodylessGet } from "./bodyless-get.js";

type ToldMessageReading = Readonly<{ deploymentId: number | null; messageId: string | null }>;

/** What the engine tells: the instances whose step it fails to carry out again and again, and its own parts that stand so. */
export type FailingInstancesReading = Readonly<{
  instances: readonly Readonly<{ processInstanceId: string; reason: FailingInstanceReason; sinceEpochMs: number | null }>[];
  more: boolean;
  engine: Readonly<{ parts: readonly Readonly<{ part: EnginePart; reason: FailingInstanceReason; sinceEpochMs: number | null }>[]; more: boolean;
    ingress: Readonly<{
      known: boolean;
      stands: readonly (
        | Readonly<{ cause: Exclude<EngineStandCause, typeof EngineStandCause.InstanceSilent>; sinceEpochMs: number | null }>
        | Readonly<{ cause: typeof EngineStandCause.InstanceSilent; sinceEpochMs: number; asked: InstanceAsk; processInstanceId: string | null; others: number; message: ToldMessageReading | null }>
      )[];
      waiting: PublicWaitingRoom | null;
      cutSignals: readonly Readonly<{ atEpochMs: number; processInstanceId: string | null; reached: number }>[];
      failedSignals: readonly Readonly<{
        deploymentId: number | null;
        elementId: string | null;
        reason: SignalFailureReason;
        count: number;
        firstEpochMs: number;
        lastEpochMs: number;
        receiver: Readonly<{ kind: "waits" | "mayWait"; processInstanceId: string | null }> | Readonly<{ kind: "start"; processId: string | null }> | Readonly<{ kind: "mayStart" }>;
        senderId: string | null;
      }>[];
      unansweredMessages: readonly (ToldMessageReading & Readonly<{ processInstanceId: string | null; refused: number; firstEpochMs: number; lastEpochMs: number; answeredEpochMs: number | null }>)[];
      unansweredSinceEpochMs: number | null;
    }> }>;
}>;

/** For how long the engine is asked which versions the lines are about. */
const versionsAskedMs = 5_000;

type FailingInstancesHttpRoutesOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  engine: Readonly<{
    /** Throws `EngineQuestionUnanswered` where Temporal does not tell them. */
    failingInstances(): Promise<FailingInstancesReading>;
    /** The version that the engine registered under a number, `null` where nobody can tell it. */
    deployedVersion(deploymentId: number, sendBeforeEpochMs: number): Promise<Readonly<{ processId: string; version: number }> | null>;
  }>;
  /** The platform's record of an instance, whose start may not be confirmed yet; `null` where it has none. */
  find(processInstanceId: string): Promise<Readonly<{ instance: PublicProcessInstanceIdentity; confirmed: boolean }> | null>;
  reportInternalFailure: InternalFailureReporter;
  /** For how long after it ended one answer of the engine serves everybody who asks. Without it the engine is asked for each. */
  sharedForMs?: number;
}>;

/**
 * Tells the operations group the instances the engine fails to carry on, and which parts of the engine itself stand so. The
 * engine is asked, and nothing is stored; pages that ask soon after one another can share its answer. Such an instance may be in no other list: one whose start failed so was never confirmed.
 */
export class FailingInstancesHttpRoutes {
  readonly #read: () => Promise<FailingInstancesReading>;

  constructor(private readonly options: FailingInstancesHttpRoutesOptions) {
    const read = async () => await options.engine.failingInstances();
    const shared = options.sharedForMs === undefined ? null : new SharedReading(read, options.sharedForMs);
    this.#read = shared === null ? read : async () => (await shared.look()).value;
  }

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
    let reading: FailingInstancesReading;
    try {
      reading = await this.#read();
    } catch (error: unknown) {
      if (!(error instanceof DiagnosedFailure && error.diagnosis === FailureDiagnosis.EngineQuestionUnanswered)) return this.#internalFailure(request, error);
      this.#report(request, error);
      const response = errorResponse(503, PublicApiErrorCode.EngineUnanswered,
        "The engine does not tell at the moment which steps it fails to carry out, so nobody can say whether there are any. Nothing was changed. Try again in a moment.");
      response.headers.set("retry-after", String(unansweredRetrySeconds));
      return response;
    }
    try {
      return jsonResponse(200, await this.#list(request, reading));
    } catch (error: unknown) {
      return this.#internalFailure(request, error);
    }
  }

  async #list(request: Request, { instances: told, more, engine }: FailingInstancesReading): Promise<PublicFailingInstances> {
    const instances: PublicFailingInstance[] = [];
    let unnamed = 0;
    for (const { processInstanceId, reason, sinceEpochMs } of told) {
      const record = await this.#find(request, processInstanceId);
      if (record === null) unnamed += 1;
      else instances.push({
        instance: record.instance, start: !record.confirmed, reason, since: instant(sinceEpochMs),
      });
    }
    return decodePublicFailingInstances({
      instances: instances.sort(compareFailingInstances), unnamed, more,
      engine: { parts: standingParts(engine.parts), more: engine.more,
        ingress: await this.#ingress(request, engine.ingress) },
    });
  }

  async #ingress(request: Request, { known, stands, waiting, cutSignals, failedSignals, unansweredMessages, unansweredSinceEpochMs }: FailingInstancesReading["engine"]["ingress"]): Promise<PublicEngineIngress> {
    const named = async (processInstanceId: string | null) => processInstanceId === null ? null : (await this.#find(request, processInstanceId))?.instance ?? null;
    const cuts = await Promise.all(newestFirst(cutSignals, ({ atEpochMs }) => atEpochMs).map(async ({ atEpochMs, processInstanceId, reached }) =>
      ({ at: new Date(atEpochMs).toISOString(), instance: await named(processInstanceId), reached })));
    const askedUntil = Date.now() + versionsAskedMs;
    const versions = new Map<number, Promise<PublicFailedSignal["process"]>>();
    const versionOf = async (deploymentId: number | null): Promise<PublicFailedSignal["process"]> => {
      if (deploymentId === null) return null;
      const asked = versions.get(deploymentId) ?? this.#version(request, deploymentId, askedUntil);
      versions.set(deploymentId, asked);
      return await asked;
    };
    // The two times come from the engine's clocks, of which one can lag: that costs a line its later time, never the answer.
    const timely = failedSignals.map((line) => ({ ...line, lastEpochMs: Math.max(line.firstEpochMs, line.lastEpochMs) }));
    const failures = await Promise.all(newestFirst(timely, ({ lastEpochMs }) => lastEpochMs).map(async ({ deploymentId, elementId, reason, count, firstEpochMs, lastEpochMs, receiver, senderId }) => ({
      elementId, reason, count, first: new Date(firstEpochMs).toISOString(), last: new Date(lastEpochMs).toISOString(),
      // A lost version can no longer be asked for its number.
      process: receiver.kind === "mayStart" ? null : await versionOf(deploymentId),
      receiver: "processInstanceId" in receiver ? { kind: receiver.kind, instance: await named(receiver.processInstanceId) } : receiver,
      sender: await named(senderId),
    })));
    const refusals = unansweredMessages.map((line) => ({ ...line, lastEpochMs: Math.max(line.firstEpochMs, line.lastEpochMs) }));
    const refused = await Promise.all(newestFirst(refusals, ({ lastEpochMs }) => lastEpochMs).slice(0, unansweredMessagesShown).map(async ({ processInstanceId, deploymentId, messageId, refused: times, firstEpochMs, lastEpochMs, answeredEpochMs }) => ({
      instance: await named(processInstanceId), process: await versionOf(deploymentId), messageId, refused: times, first: new Date(firstEpochMs).toISOString(), last: new Date(lastEpochMs).toISOString(),
      answered: answeredEpochMs === null ? null : new Date(Math.max(lastEpochMs, answeredEpochMs)).toISOString(),
    })));
    const standing = await Promise.all(stands.map(async (stand): Promise<PublicEngineStand> => stand.cause === EngineStandCause.InstanceSilent
      ? { cause: stand.cause, since: new Date(stand.sinceEpochMs).toISOString(), asked: stand.asked, instance: await named(stand.processInstanceId), others: stand.others,
        message: stand.message === null ? null : { process: await versionOf(stand.message.deploymentId), messageId: stand.message.messageId } }
      : { cause: stand.cause, since: instant(stand.sinceEpochMs) }));
    return { known, waiting, stands: standing,
      cutSignals: cuts, failedSignals: failures, unansweredMessages: refused, unansweredSince: instant(unansweredSinceEpochMs) };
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

  /** A version that the engine does not tell leaves its own line without it. */
  async #version(request: Request, deploymentId: number, sendBeforeEpochMs: number): Promise<PublicFailedSignal["process"]> {
    try {
      const told = await this.options.engine.deployedVersion(deploymentId, sendBeforeEpochMs);
      return told === null ? null : { processId: told.processId, version: told.version };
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

/** The engine tells the last one last. Two of the same instant keep that order. */
function newestFirst<Told>(told: readonly Told[], at: (one: Told) => number): readonly Told[] {
  return [...told].reverse().sort((left, right) => at(right) - at(left));
}

/** One line for all parts of a kind that stand for one reason: a release that breaks one shard breaks hundreds, which nobody can tell apart. */
function standingParts(told: FailingInstancesReading["engine"]["parts"]): readonly PublicStandingEnginePart[] {
  const lines: { part: EnginePart; reason: FailingInstanceReason; count: number; sinceEpochMs: number | null }[] = [];
  for (const { part, reason, sinceEpochMs } of told) {
    const line = lines.find((known) => known.part === part && known.reason === reason);
    if (line === undefined) lines.push({ part, reason, count: 1, sinceEpochMs });
    else {
      line.count += 1;
      if (sinceEpochMs !== null) line.sinceEpochMs = Math.min(sinceEpochMs, line.sinceEpochMs ?? sinceEpochMs);
    }
  }
  return lines.sort(compareStandingEngineParts).map(({ sinceEpochMs, ...line }) => ({ ...line, since: instant(sinceEpochMs) }));
}

function instant(epochMs: number | null): string | null {
  return epochMs === null ? null : new Date(epochMs).toISOString();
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
  code: typeof FailingInstancesApiErrorCodes[number],
  message: string,
): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
