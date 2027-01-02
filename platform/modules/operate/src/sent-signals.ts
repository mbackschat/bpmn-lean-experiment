import { serializeSendSignalRequest } from "@bpmn-lean/platform-contracts";
import type { FinalSignalResult, PublicSentSignals, SendSignalRequest, SentPlace, SentSignal } from "@bpmn-lean/platform-contracts";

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

  constructor(options: SentSignalServiceOptions) {
    this.#commands = new SentCommandService(options, signals);
  }

  async send(commandId: string, request: SendSignalRequest): Promise<SendSignalAnswer> {
    const answer = await this.#commands.send(commandId, request);
    return answer.kind === "sent" ? { kind: "sent", signal: signalOf(answer.sent) } : answer;
  }

  async find(commandId: string): Promise<SentSignal | null> {
    const sent = await this.#commands.find(commandId);
    return sent === null ? null : signalOf(sent);
  }

  async list(before: SentPlace | null): Promise<PublicSentSignals | null> {
    const page = await this.#commands.list(before);
    if (page === null) return null;
    const { sent, ...rest } = page;
    return { signals: sent.map((each) => ({ ...signalOf(each), sentBy: each.sentBy })), ...rest };
  }
}

/** Without what only a Message says of its receivers. */
function signalOf({ commandId, sentAt, name, result }: SentSignal): SentSignal {
  return { commandId, sentAt, name, result };
}

export class SentSignalRecovery extends SentCommandRecovery<null, FinalSignalResult> {
  constructor(options: Readonly<{ repository: SentSignalRepository; sender: Pick<SignalSender, "settled"> }> & Pick<SentSignalServiceOptions, "retention">) {
    super(options, mayHaveReached);
  }
}
