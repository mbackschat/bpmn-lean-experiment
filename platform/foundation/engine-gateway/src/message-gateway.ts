/**
 * Product 2's sending of a Message by its name: to an instance that waits for it, or to a process that begins with it. It reaches the
 * deployments whose models address a Message by its name, which those made for CIB Seven do.
 */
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
  type EnginePopulationCommandResult,
  type EngineProcessLocator,
} from "@bpmn-lean/engine-api";
import type { FinalMessageResult, MessageInstance, MessageReceivers, MessageResult, SendMessageRequest } from "@bpmn-lean/platform-contracts";

import { publicCode, settledMessage, type SettledMessage } from "./message-answer.js";
import { engineRefusal } from "./refusal-reason.js";
import { hostingAskedMs, sendOnce, sendingCommandId, settledSending, type SendingAnswer } from "./sending.js";

export type MessageSending = SendingAnswer<MessageResult>;
export type SettledSending = SendingAnswer<FinalMessageResult>;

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

/** The identifier under which the engine gets the Message that its sender calls `commandId`, apart from those of every other route. */
export function messageCommandId(commandId: string): string {
  return sendingCommandId("bpmn-platform-message", commandId);
}

/**
 * How often it is looked whether only Signals are still under way, and how many times for one sending, which is as long as a request
 * waits for its answer. The second look that finds it so answers: five to ten seconds after the Message did its own part, and no look for a
 * Message that is answered sooner.
 */
const signalLookEveryMs = 5_000;
const signalLooks = 6;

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
    const told = await settledSending({ host: this.host, commandId: engineId, contentSha256, resultOf: this.#settledOf(engineId) });
    return told.kind === "unsettled" ? told.reached === null ? null : { kind: "answered", result: withSignalsUnderWay(told.reached) } : told;
  }

  async #publish(publication: Publication, reportFailure: (error: unknown) => void): Promise<MessageSending> {
    const { commandId } = publication;
    return await sendOnce({
      host: this.host, commandId, contentSha256: engineMessageContentSha256(publication), notServedCode: engineHostRefusalCodes.messages, reportFailure,
      submit: async () => await publishEngineMessage({ host: this.host, definition: null, ...publication }),
      resultOf: this.#settledOf(commandId),
      refused: (refusal) => ({ kind: "refused", instance: null, refusal }),
    });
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

  #settledOf(commandId: string) {
    return async ({ resolution }: Pick<EnginePopulationCommandResult, "resolution">) => await this.#resultOf(commandId, settledMessage(resolution));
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
