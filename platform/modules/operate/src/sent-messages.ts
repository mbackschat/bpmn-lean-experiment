import { serializeSendMessageRequest } from "@bpmn-lean/platform-contracts";
import type { FinalMessageResult, MessageReceivers, PublicSentMessages, SendMessageRequest, SentMessage, SentPlace } from "@bpmn-lean/platform-contracts";

import { SentCommandRecovery, SentCommandService } from "./sent-commands.js";
import type {
  CommandSender, OpenSentCommand, SendRefusal, SentCommandKind, SentCommandRepository, SentCommandServiceOptions, SentCommandToStore, StoredSentCommand,
} from "./sent-commands.js";

export type SentMessageToStore = SentCommandToStore<MessageReceivers>;
export type StoredSentMessage = StoredSentCommand<MessageReceivers, FinalMessageResult>;
export type OpenSentMessage = OpenSentCommand;
export type SentMessageRepository = SentCommandRepository<MessageReceivers, FinalMessageResult>;
/** `BpmnMessageGateway`. */
export type MessageSender = CommandSender<SendMessageRequest, FinalMessageResult>;
export type SentMessageServiceOptions = SentCommandServiceOptions<SendMessageRequest, MessageReceivers, FinalMessageResult>;

export type SendMessageAnswer = Readonly<{ kind: "sent"; message: SentMessage }> | SendRefusal;

const mayHaveReached: FinalMessageResult = { kind: "mayHaveBeenDelivered", instance: null };

const messages: SentCommandKind<SendMessageRequest, MessageReceivers, FinalMessageResult> = {
  serialize: serializeSendMessageRequest,
  kept({ name, receivers, businessKey = null, processInstanceId = null, ...given }) {
    const names = (member: "match" | "matchLocal" | "variables") => given[member] === undefined ? {} : { [member]: given[member].map((binding) => binding.name) };
    return { name, receivers, businessKey, processInstanceId, valueNames: { ...names("match"), ...names("matchLocal"), ...names("variables") } };
  },
  // Whoever may begin a process may do so by a Message too.
  isForOperators: ({ receivers }) => receivers !== "start",
  mayHaveReached,
};

/** Sends Messages by their names. */
export class SentMessageService {
  readonly #commands: SentCommandService<SendMessageRequest, MessageReceivers, FinalMessageResult>;

  constructor(options: SentMessageServiceOptions) {
    this.#commands = new SentCommandService(options, messages);
  }

  async send(commandId: string, request: SendMessageRequest): Promise<SendMessageAnswer> {
    const answer = await this.#commands.send(commandId, request);
    return answer.kind === "sent" ? { kind: "sent", message: answer.sent } : answer;
  }

  async find(commandId: string): Promise<SentMessage | null> {
    return await this.#commands.find(commandId);
  }

  async list(before: SentPlace | null): Promise<PublicSentMessages | null> {
    const page = await this.#commands.list(before);
    if (page === null) return null;
    const { sent, ...rest } = page;
    return { messages: sent, ...rest };
  }
}

export class SentMessageRecovery extends SentCommandRecovery<MessageReceivers, FinalMessageResult> {
  constructor(options: Readonly<{ repository: SentMessageRepository; sender: Pick<MessageSender, "settled"> }> & Pick<SentMessageServiceOptions, "retention">) {
    super(options, mayHaveReached);
  }
}
