import { decodePublicSentMessages, decodeSentMessage, sentMessageAnswer, sentMessagePath, sentMessagesPath } from "@bpmn-lean/platform-contracts";
import type { PublicSentMessages, SendMessageRequest, SentMessage } from "@bpmn-lean/platform-contracts";

import { SentCommandsApiClient } from "./sent-commands-api.ts";
import type { SentCommandsApi } from "./sent-commands-api.ts";

export { SendUnansweredError as MessageUnansweredError } from "./sent-commands-api.ts";

export type SentMessagesApi = SentCommandsApi<SendMessageRequest, SentMessage, PublicSentMessages>;

/** Same-origin client of the Messages that are sent by their names. */
export class SentMessagesApiClient extends SentCommandsApiClient<SendMessageRequest, SentMessage, PublicSentMessages> {
  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    super({
      noun: "Message", path: sentMessagePath, listPath: sentMessagesPath, decode: decodeSentMessage, decodePage: decodePublicSentMessages,
      statusOf: (result) => sentMessageAnswer(result).status,
      isOf: (sent, { name, receivers }) => sent.name === name && sent.receivers === receivers,
    }, baseUrl, fetcher);
  }
}
