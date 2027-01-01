/**
 * Product 2's sending of a Message by its name: to an instance that waits for it, or to a process that begins with it. It reaches the
 * deployments whose models address a Message by its name, which those made for CIB Seven do.
 */
import { createHash } from "node:crypto";
import { setTimeout as pause } from "node:timers/promises";

import {
  EngineMessagePublicationMode,
  EnginePopulationResultStatus,
  engineHostRefusalCodes,
  engineInstanceIdAt,
  engineMessageContentSha256,
  engineOwnStateCodes,
  engineProcessLocatorForCanonicalProcess,
  engineReceiverUnansweredCode,
  observeEnginePopulationResult,
  publishEngineMessage,
  publishedEngineStart,
  type EngineCorrelationMatch,
  type EngineHost,
  type EngineMessagePublicationRequest,
  type EngineProcessLocator,
} from "@bpmn-lean/engine-api";
import type { FinalMessageResult, MessageInstance, MessageReceivers, MessageResult, SendMessageRequest } from "@bpmn-lean/platform-contracts";

import { messageAnswer, publicCode, settledMessage, thrownMessageAnswer, type SettledMessage, type UnsettledMessage } from "./message-answer.js";
import { engineRefusal, engineRefusalReason } from "./refusal-reason.js";

/** What became of a Message, `conflict` where the engine keeps another one under its identifier. */
export type MessageSending = Readonly<{ kind: "answered"; result: MessageResult }> | Readonly<{ kind: "conflict" }>;

export type SettledSending = Readonly<{ kind: "answered"; result: FinalMessageResult }> | Readonly<{ kind: "conflict" }>;

export interface MessageHost {
  /**
   * Sends `request` under the sender's identifier, which reaches a receiver once however often it is sent, and answers once the engine
   * did. A Signal that the receiver's step throws is waited for ten seconds at most. What the engine threw instead of an answer is given to `reportFailure`.
   */
  send(commandId: string, request: SendMessageRequest, reportFailure: (error: unknown) => void): Promise<MessageSending>;
  /** The digest by which the engine tells the content of that sending from another one, which a later version of the platform may form in another way. */
  contentSha256(commandId: string, request: SendMessageRequest): string;
  /**
   * What is settled of the Message that `commandId` names and that was sent with that digest, `null` while nothing is or the engine does not
   * know it, and `conflict` where the identifier belongs to another one, which this one therefore never reached. It sends nothing.
   */
  settled(commandId: string, contentSha256: string): Promise<SettledSending | null>;
}

const commandDomain = "bpmn-platform-message";

/** The identifier under which the engine gets the Message that its sender calls `commandId`, apart from those of every other route. */
export function messageCommandId(commandId: string): string {
  return `bpmn-platform-message-sha256:${createHash("sha256").update(JSON.stringify([commandDomain, commandId]), "utf8").digest("hex")}`;
}

/**
 * How often it is looked whether only Signals are still under way, and how many times for one sending, which is as long as a request
 * waits for its answer. The second look that finds it so answers: five to ten seconds after the Message did its own part, and no look for a
 * Message that is answered sooner.
 */
const signalLookEveryMs = 5_000;
const signalLooks = 6;

/** How long an answer waits for the name of the instance that called the one that was met. */
const hostingAskedMs = 2_000;

const modes: Readonly<Record<MessageReceivers, EngineMessagePublicationMode>> = {
  waitingOrStart: EngineMessagePublicationMode.Any,
  waiting: EngineMessagePublicationMode.ExecutionsOnly,
  start: EngineMessagePublicationMode.StartOnly,
};

export class BpmnMessageGateway implements MessageHost {
  constructor(private readonly host: EngineHost, private readonly lookEveryMs = signalLookEveryMs) {}

  async send(commandId: string, request: SendMessageRequest, reportFailure: (error: unknown) => void): Promise<MessageSending> {
    const publication = publicationOf(commandId, request);
    const answered = new AbortController();
    try {
      return await Promise.race([this.#publish(publication, reportFailure), this.#ownPart(publication, answered.signal)]);
    } finally {
      answered.abort();
    }
  }

  contentSha256(commandId: string, request: SendMessageRequest): string {
    return engineMessageContentSha256(publicationOf(commandId, request));
  }

  async settled(commandId: string, contentSha256: string): Promise<SettledSending | null> {
    const engineId = messageCommandId(commandId);
    const told = await observeEnginePopulationResult({ host: this.host, commandId: engineId, contentSha256 });
    switch (told.status) {
      case EnginePopulationResultStatus.Settled: return { kind: "answered", result: await this.#resultOf(engineId, settledMessage(told.result.resolution)) };
      case EnginePopulationResultStatus.Pending:
        return told.reached === undefined ? null : { kind: "answered", result: withSignalsUnderWay(await this.#resultOf(engineId, settledMessage(told.reached))) };
      case EnginePopulationResultStatus.Unknown: return null;
      case EnginePopulationResultStatus.OtherContent: return { kind: "conflict" };
    }
  }

  async #publish(publication: Publication, reportFailure: (error: unknown) => void): Promise<MessageSending> {
    try {
      const answer = messageAnswer(await publishEngineMessage({ host: this.host, definition: null, ...publication }));
      switch (answer.kind) {
        case "identityConflict": return { kind: "conflict" };
        case "settled": return { kind: "answered", result: await this.#resultOf(publication.commandId, answer.settled) };
        case "notTaken": return { kind: "answered", result: unsettledResult(answer) };
        case "notAccepted": return await this.#notAccepted(publication, answer);
      }
    } catch (error: unknown) {
      reportFailure(error);
      return { kind: "answered", result: unsettledResult(thrownMessageAnswer(error)) };
    }
  }

  /** A content that the engine never takes is refused for good, unless an earlier engine took it. */
  async #notAccepted(publication: Publication, answer: Extract<UnsettledMessage, { kind: "notAccepted" }>): Promise<MessageSending> {
    if (answer.code === engineHostRefusalCodes.messages || engineRefusalReason(answer.code) === null) return { kind: "answered", result: unsettledResult(answer) };
    const { commandId } = publication;
    const earlier = await observeEnginePopulationResult({ host: this.host, commandId, contentSha256: engineMessageContentSha256(publication) });
    switch (earlier.status) {
      case EnginePopulationResultStatus.Settled: return { kind: "answered", result: await this.#resultOf(commandId, settledMessage(earlier.result.resolution)) };
      case EnginePopulationResultStatus.Pending: return { kind: "answered", result: { kind: "undecided" } };
      case EnginePopulationResultStatus.Unknown: return { kind: "answered", result: { kind: "refused", instance: null, refusal: engineRefusal("rejected", answer.code) } };
      case EnginePopulationResultStatus.OtherContent: return { kind: "conflict" };
    }
  }

  /** Answers once the Message did its own part and only its Signals hold up its answer, and never where the publication is answered sooner. */
  async #ownPart(publication: Publication, answered: AbortSignal): Promise<MessageSending> {
    const { commandId } = publication;
    let seen = false;
    for (let look = 0; look < signalLooks; look += 1) {
      await pause(this.lookEveryMs, undefined, { signal: answered }).catch(() => undefined);
      if (answered.aborted) break;
      // The publication tells what fails.
      const told = await observeEnginePopulationResult({ host: this.host, commandId, contentSha256: engineMessageContentSha256(publication) }).catch(() => null);
      const reached = told?.status === EnginePopulationResultStatus.Pending ? told.reached : undefined;
      if (reached !== undefined && seen) return { kind: "answered", result: withSignalsUnderWay(await this.#resultOf(commandId, settledMessage(reached))) };
      seen = reached !== undefined;
    }
    return await new Promise<never>(() => undefined);
  }

  async #resultOf(commandId: string, settled: SettledMessage): Promise<FinalMessageResult> {
    switch (settled.kind) {
      case "delivered":
      case "noLongerWaiting":
      case "instanceFull":
        return { kind: settled.kind, instance: await this.#instance(settled.target.processInstanceId, settled.locator) };
      case "noMatch": return { kind: "noReceiver" };
      case "ambiguous": return { kind: "severalReceivers" };
      case "refused": {
        if (engineOwnStateCodes.includes(settled.code)) return { kind: "engineUnable", code: publicCode(settled) };
        const instance = settled.target !== null ? await this.#instance(settled.target.processInstanceId, settled.locator)
          : settled.locator === null ? null : await this.#chainInstance(settled.locator);
        return settled.code === engineReceiverUnansweredCode ? { kind: "instanceSilent", instance } : { kind: "refused", instance, refusal: settled.refusal };
      }
      case "fanOut": {
        const start = publishedEngineStart(commandId, settled.entries);
        if (start === null) throw new TypeError("a Message that only its own start can answer names none");
        // A process that a Message starts was called by none.
        if (start.kind === "started") return { kind: "started", instance: { processInstanceId: start.processInstanceId, hostingProcessInstanceId: start.processInstanceId } };
        return engineOwnStateCodes.includes(start.code) ? { kind: "engineUnable", code: publicCode(start) }
          : { kind: "refused", instance: null, refusal: engineRefusal(start.outcome, start.code) };
      }
    }
  }

  async #instance(processInstanceId: string, locator: EngineProcessLocator): Promise<MessageInstance> {
    const hostingProcessInstanceId = engineProcessLocatorForCanonicalProcess(this.host.population.population, processInstanceId) === locator ? processInstanceId
      : await engineInstanceIdAt(this.host, locator, hostingAskedMs);
    return { processInstanceId, hostingProcessInstanceId };
  }

  async #chainInstance(locator: EngineProcessLocator): Promise<MessageInstance | null> {
    const processInstanceId = await engineInstanceIdAt(this.host, locator, hostingAskedMs);
    return processInstanceId === null ? null : { processInstanceId, hostingProcessInstanceId: processInstanceId };
  }
}

function withSignalsUnderWay(result: FinalMessageResult): FinalMessageResult {
  return result.kind === "delivered" || result.kind === "started" ? { ...result, signalsUnderWay: true } : result;
}

type Publication = Omit<EngineMessagePublicationRequest, "host" | "definition">;

function publicationOf(commandId: string, request: SendMessageRequest): Publication {
  return {
    commandId: messageCommandId(commandId), message: { kind: "name", name: request.name }, criteria: criteriaOf(request), payload: null,
    variables: request.variables ?? [], businessKey: request.businessKey ?? null, mode: modes[request.receivers],
  };
}

function criteriaOf({ processInstanceId, match = [], matchLocal = [] }: SendMessageRequest): readonly EngineCorrelationMatch[] {
  return [
    ...processInstanceId === undefined ? [] : [{ target: { kind: "processInstance" }, expected: { kind: "string", value: processInstanceId } } as const],
    ...match.map(({ name, value }) => ({ target: { kind: "processVariable", name }, expected: value } as const)),
    ...matchLocal.map(({ name, value }) => ({ target: { kind: "localVariable", name }, expected: value } as const)),
  ];
}

function unsettledResult(answer: UnsettledMessage): MessageResult {
  switch (answer.kind) {
    case "notTaken": return { kind: "notTaken", code: publicCode(answer) };
    case "notAccepted":
    case "held": return { kind: "operatorNeeded", code: publicCode(answer) };
    case "unknown": return { kind: "undecided" };
  }
}
