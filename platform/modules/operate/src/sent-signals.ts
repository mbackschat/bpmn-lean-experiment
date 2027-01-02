import { listedFailedReceivers, serializeSendSignalRequest } from "@bpmn-lean/platform-contracts";
import type { FinalSignalResult, PublicSentSignals, SendSignalRequest, SentPlace, SentSignal, SignalResult } from "@bpmn-lean/platform-contracts";

import { SentCommandRecovery, SentCommandService } from "./sent-commands.js";
import type { CommandSender, SendRefusal, SentCommandKind, SentCommandRepository, SentCommandServiceOptions } from "./sent-commands.js";

export type SentSignalRepository = SentCommandRepository<null, FinalSignalResult>;
/** `BpmnSignalGateway`. */
export type SignalSender = CommandSender<SendSignalRequest, FinalSignalResult>;
export type SentSignalServiceOptions = SentCommandServiceOptions<SendSignalRequest, null, FinalSignalResult>;

export type SendSignalAnswer = Readonly<{ kind: "sent"; signal: SentSignal }> | SendRefusal;

const mayHaveReached: FinalSignalResult = { kind: "mayHaveBeenDelivered" };

const signals: SentCommandKind<SendSignalRequest, null, FinalSignalResult> = {
  serialize: serializeSendSignalRequest,
  kept: ({ name, variables }) => ({
    name, receivers: null, businessKey: null, processInstanceId: null, valueNames: variables === undefined ? {} : { variables: variables.map((binding) => binding.name) },
  }),
  isForOperators: () => true,
  mayHaveReached,
};

/** Sends Signals by their names, each to everybody, so for the operations group alone. */
export class SentSignalService {
  readonly #commands: SentCommandService<SendSignalRequest, null, FinalSignalResult>;

  constructor(private readonly options: SentSignalServiceOptions) {
    this.#commands = new SentCommandService(options, signals);
  }

  async send(commandId: string, request: SendSignalRequest): Promise<SendSignalAnswer> {
    const answer = await this.#commands.send(commandId, request);
    return answer.kind === "sent" ? { kind: "sent", signal: signalOf(answer.sent) } : answer;
  }

  /** Its answer names instances of everybody, so a sender who has left the operations group gets it no more. */
  async find(commandId: string): Promise<SentSignal | "forbidden" | null> {
    if (!this.options.mayOperate(this.options.actors.resolveActor())) return "forbidden";
    const sent = await this.#commands.find(commandId);
    return sent === null ? null : signalOf(sent);
  }

  async list(before: SentPlace | null): Promise<PublicSentSignals | null> {
    const page = await this.#commands.list(before);
    if (page === null) return null;
    const { sent, ...rest } = page;
    return { signals: sent.map((each) => ({ ...signalOf(each), result: listed(each.result), sentBy: each.sentBy })), ...rest };
  }
}

/** Without what only a Message says of its receivers. */
function signalOf({ commandId, sentAt, name, result }: SentSignal): SentSignal {
  return { commandId, sentAt, name, result };
}

/** A page of Signals of which each named all that failed could have 20 million bytes, so the others are read with one Signal. */
function listed(result: SignalResult): SignalResult {
  return result.kind === "broadcast" ? { ...result, failedReceivers: result.failedReceivers.slice(0, listedFailedReceivers) } : result;
}

export class SentSignalRecovery extends SentCommandRecovery<null, FinalSignalResult> {
  constructor(options: Readonly<{ repository: SentSignalRepository; sender: Pick<SignalSender, "settled"> }> & Pick<SentSignalServiceOptions, "retention">) {
    super(options, mayHaveReached);
  }
}
