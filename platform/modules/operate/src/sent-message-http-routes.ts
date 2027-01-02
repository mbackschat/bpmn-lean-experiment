import {
  decodePublicSentMessages, decodeSendMessageRequest, decodeSentMessage, matchSentMessagePath, matchSentMessagesPath, sendMessageRequestByteLimit, sentMessageAnswer,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, PublicSentMessages, SendMessageRequest, SentMessage } from "@bpmn-lean/platform-contracts";

import { SentCommandHttpRoutes } from "./sent-command-http-routes.js";
import type { SentMessageService } from "./sent-messages.js";

export class SentMessageHttpRoutes extends SentCommandHttpRoutes<SendMessageRequest, SentMessage, PublicSentMessages> {
  constructor({ messages, reportInternalFailure }: Readonly<{ messages: Pick<SentMessageService, "send" | "find" | "list">; reportInternalFailure: InternalFailureReporter }>) {
    super({
      noun: "Message",
      matchOne: matchSentMessagePath,
      matchList: matchSentMessagesPath,
      requestByteLimit: sendMessageRequestByteLimit,
      decodeRequest: decodeSendMessageRequest,
      async send(commandId, request) {
        const answer = await messages.send(commandId, request);
        return answer.kind === "sent" ? { kind: "sent", sent: answer.message } : answer;
      },
      find: async (commandId) => await messages.find(commandId),
      list: async (before) => await messages.list(before),
      answer: (message) => ({ ...sentMessageAnswer(message.result), body: decodeSentMessage(message) }),
      page: decodePublicSentMessages,
      forbidden: 'Only the operations group may send a Message to an instance that waits. With "receivers": "start" everybody may begin a process. Nothing was sent.',
      reportedAs: "SentMessageHttpRoutes",
      reportInternalFailure,
    });
  }
}
