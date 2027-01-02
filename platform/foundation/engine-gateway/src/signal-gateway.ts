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
import { failedReceiversByteLimit, listedFailedReceivers } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, FailedReceiver, FinalSignalResult, SendSignalRequest, SignalResult } from "@bpmn-lean/platform-contracts";

import { publicCode } from "./message-answer.js";
import { engineRefusal } from "./refusal-reason.js";
import { hostingAskedMs, sendOnce, sendingCommandId, settledSending, type SendingAnswer } from "./sending.js";

/**
 * How many questions for who hosts a called instance are under way at once, and after which time no further one is asked. By then the Signal has
 * reached everybody and its sender waits for the numbers alone, so those left are named without their host.
 */
const hostsAskedAtOnce = 10;
const hostsAskedWithinMs = 5_000;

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
          failedReceivers: await this.#withHosts(namedFailed(failed)),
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

  /** The identity of a called instance names its callers, and the nearest one that somebody started has the page. */
  async #withHosts(named: readonly FailedReceiver[]): Promise<readonly FailedReceiver[]> {
    const called = named.flatMap(({ instance }) => instance !== null && instance.hostingProcessInstanceId === null ? [instance.processInstanceId] : []);
    const asked = new Map<string, Promise<string | null>>();
    const startedAt = (candidate: string): Promise<string | null> => {
      const answer = asked.get(candidate) ?? engineInstanceIdAt(this.host, engineProcessLocatorForCanonicalProcess(this.host.population.population, candidate), hostingAskedMs);
      asked.set(candidate, answer);
      return answer;
    };
    const hosts = new Map<string, string>();
    const lastAskedEpochMs = Date.now() + hostsAskedWithinMs;
    const waiting = new Set(called).values();
    await Promise.all(Array.from({ length: hostsAskedAtOnce }, async () => {
      for (const processInstanceId of waiting) {
        for (const candidate of [processInstanceId, ...engineCallersOf(processInstanceId)]) {
          if (Date.now() >= lastAskedEpochMs) return;
          const host = await startedAt(candidate);
          if (host === null) continue;
          hosts.set(processInstanceId, host);
          break;
        }
      }
    }));
    return named.map((each) => each.instance === null || each.instance.hostingProcessInstanceId !== null ? each
      : { ...each, instance: { ...each.instance, hostingProcessInstanceId: hosts.get(each.instance.processInstanceId) ?? null } });
  }
}

type FailedEntry = Extract<EngineFanOutEntry, { kind: "failed" }>;

/** As many of those that failed as an answer has room for, called ones without their host as yet. */
function namedFailed(failed: readonly FailedEntry[]): readonly FailedReceiver[] {
  const named: FailedReceiver[] = [];
  let bytes = 0;
  for (const { receiver, outcome, code } of failed) {
    const each = failedReceiver(receiver, engineRefusal(outcome, code));
    // The identity of a called instance holds that of its host, so this is more than the host will take.
    const host = each.instance?.hostingProcessInstanceId === null ? each.instance.processInstanceId : "";
    bytes += Buffer.byteLength(`${JSON.stringify(each)},${host}`);
    if (named.length >= listedFailedReceivers && bytes > failedReceiversByteLimit) break;
    named.push(each);
  }
  return named;
}

function failedReceiver(receiver: FailedEntry["receiver"], refusal: EngineRefusal): FailedReceiver {
  if (receiver.kind === "start") return { instance: null, startEventId: receiver.startEventId, refusal };
  const { processInstanceId } = receiver.occurrence;
  return { instance: { processInstanceId, hostingProcessInstanceId: engineCallersOf(processInstanceId).length === 0 ? processInstanceId : null }, startEventId: null, refusal };
}

function broadcastOf(commandId: string, { name, variables = [] }: SendSignalRequest): Omit<EngineSignalBroadcastRequest, "host"> {
  return { commandId: signalCommandId(commandId), signal: { kind: "name", name }, variables };
}
