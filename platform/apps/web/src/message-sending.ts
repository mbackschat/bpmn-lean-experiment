import { isFinalMessageResult } from "@bpmn-lean/platform-contracts";
import type { SendMessageRequest, SentMessage } from "@bpmn-lean/platform-contracts";

import { OpenRequestKind } from "./open-requests.ts";
import type { SendKind } from "./send-kind.ts";
import { sendOnce } from "./sending.ts";

export { NotSentError as MessageNotSentError, openSendRepeats as openMessageRepeats } from "./sending.ts";

const acting: readonly SentMessage["result"]["kind"][] = ["delivered", "started", "mayHaveBeenDelivered", "instanceFull", "instanceSilent"];

export const messageKind: SendKind<SentMessage> = {
  noun: "Message",
  openRequest: OpenRequestKind.SentMessage,
  isFinal: isFinalMessageResult,
  hasActed: ({ kind }) => kind === "delivered" || kind === "started",
  mayHaveActed: ({ kind }) => acting.includes(kind),
  onlyOperators: "Only members of the operations group can send a Message to an instance that waits. Ask one of them to send it.",
  openWithoutRight: "Only members of the operations group can send a Message to an instance that waits. What became of the earlier sending of this Message is still open: choose “Ask what became of it” before anybody sends it anew, since from another person it is a second Message.",
};

/** Sends a Message as `sendOnce` does. */
export const sendMessage = (sending: Omit<Parameters<typeof sendOnce<SendMessageRequest, SentMessage>>[0], "kind">): Promise<SentMessage> => sendOnce({ kind: messageKind, ...sending });
