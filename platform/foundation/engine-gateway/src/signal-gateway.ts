/**
 * Product 2's sending of a Signal by its name: to everybody who waits for it and every process whose newest version begins with it, in the
 * deployments whose models address a Signal by its name, which those made for CIB Seven do. One under the BPMN profile is never among them.
 */
import {
  EnginePopulationResolutionKind,
  broadcastEngineSignal,
  engineCallersOf,
  engineFanOutCutCodes,
  engineInstanceIdAt,
  engineOwnStateCodes,
  engineProcessLocatorForCanonicalProcess,
  engineReceiverUnansweredCode,
  engineSignalContentSha256,
  engineTooManyReceiversCode,
  type EngineFanOutEntry,
  type EngineHost,
  type EnginePopulationCommandResult,
  type EngineSignalBroadcastRequest,
} from "@bpmn-lean/engine-api";
import { namedFailedReceivers } from "@bpmn-lean/platform-contracts";
import type { FailedReceiver, FinalSignalResult, MessageInstance, SendSignalRequest, SignalResult } from "@bpmn-lean/platform-contracts";

import { publicCode } from "./message-answer.js";
import { engineRefusal } from "./refusal-reason.js";
import { hostingAskedMs, sendOnce, sendingCommandId, settledSending, type SendingAnswer } from "./sending.js";

/** The identifier under which the engine gets the Signal that its sender calls `commandId`, apart from those of every other route. */
function signalCommandId(commandId: string): string {
  return sendingCommandId("bpmn-platform-signal", commandId);
}

/** As `MessageHost`, but for a Signal nothing is told before all of its receivers are through. */
export class BpmnSignalGateway {
  constructor(private readonly host: EngineHost) {}

  async send(commandId: string, request: SendSignalRequest, reportFailure: (error: unknown) => void): Promise<SendingAnswer<SignalResult>> {
    const broadcast = broadcastOf(commandId, request);
    return await sendOnce({
      host: this.host, commandId: broadcast.commandId, contentSha256: engineSignalContentSha256(broadcast), notServedCode: null, reportFailure,
      submit: async () => await broadcastEngineSignal({ host: this.host, ...broadcast }),
      resultOf: async (result) => await this.#resultOf(result),
      refused: (refusal) => ({ kind: "refused", refusal }),
    });
  }

  contentSha256(commandId: string, request: SendSignalRequest): string {
    return engineSignalContentSha256(broadcastOf(commandId, request));
  }

  async settled(commandId: string, contentSha256: string): Promise<SendingAnswer<FinalSignalResult> | null> {
    const told = await settledSending({ host: this.host, commandId: signalCommandId(commandId), contentSha256, resultOf: async (result) => await this.#resultOf(result) });
    return told.kind === "unsettled" ? null : told;
  }

  async #resultOf({ resolution, lostDeployments }: Pick<EnginePopulationCommandResult, "resolution" | "lostDeployments">): Promise<FinalSignalResult> {
    switch (resolution.kind) {
      case EnginePopulationResolutionKind.FanOut: {
        const { entries } = resolution;
        const failed = entries.filter((entry) => entry.kind === "failed");
        const count = (kind: EngineFanOutEntry["kind"]) => entries.filter((entry) => entry.kind === kind).length;
        return {
          kind: "broadcast", delivered: count("delivered"), started: count("started"), noLongerWaiting: count("skipped"), failed: failed.length,
          firstFailed: await Promise.all(failed.slice(0, namedFailedReceivers).map(async (entry) => await this.#failed(entry))),
          cutShort: failed.some(({ code }) => engineFanOutCutCodes.includes(code)), startsNotAsked: lostDeployments?.count ?? 0,
        };
      }
      case EnginePopulationResolutionKind.Rejected:
      case EnginePopulationResolutionKind.Unsupported: {
        const { kind, code } = resolution;
        if (code === engineTooManyReceiversCode) return { kind: "tooManyReceivers" };
        if (code === engineReceiverUnansweredCode) return { kind: "instanceSilent" };
        return engineOwnStateCodes.includes(code) ? { kind: "engineUnable", code: publicCode({ code }) } : { kind: "refused", refusal: engineRefusal(kind, code) };
      }
      default:
        throw new TypeError(`a broadcast is never ${resolution.kind}`);
    }
  }

  async #failed({ receiver, outcome, code }: Extract<EngineFanOutEntry, { kind: "failed" }>): Promise<FailedReceiver> {
    const refusal = engineRefusal(outcome, code);
    return receiver.kind === "start" ? { instance: null, startEventId: receiver.startEventId, refusal }
      : { instance: await this.#instance(receiver.occurrence.processInstanceId), startEventId: null, refusal };
  }

  /** The identity of a called instance names its callers, and the nearest one that somebody started has the page. */
  async #instance(processInstanceId: string): Promise<MessageInstance> {
    const callers = engineCallersOf(processInstanceId);
    if (callers.length === 0) return { processInstanceId, hostingProcessInstanceId: processInstanceId };
    const held = await Promise.all([processInstanceId, ...callers].map(async (candidate) =>
      await engineInstanceIdAt(this.host, engineProcessLocatorForCanonicalProcess(this.host.population.population, candidate), hostingAskedMs)));
    return { processInstanceId, hostingProcessInstanceId: held.find((candidate) => candidate !== null) ?? null };
  }
}

function broadcastOf(commandId: string, { name, variables = [] }: SendSignalRequest): Omit<EngineSignalBroadcastRequest, "host"> {
  return { commandId: signalCommandId(commandId), signal: { kind: "name", name }, variables };
}
