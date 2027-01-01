import { PublicApiErrorCode, isFinalMessageResult, sentMessageRetrySeconds } from "@bpmn-lean/platform-contracts";
import type { SendMessageRequest, SentMessage } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import { OpenRequestKind, isTaken, noVersion, nothingDone } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import { NotAdmittedError } from "./page-person.ts";
import type { SentMessagesApi } from "./sent-messages-api.ts";

/** How often the page sends a Message again by itself whose outcome nobody knows yet, or that the engine had no room for. */
export const openMessageRepeats = 3;

/** A sending that failed, with what the person can do now. */
export class MessageNotSentError extends Error {
  override readonly name = "MessageNotSentError";
}

/**
 * Sends a Message under an identifier of its own, and the same one again under the same identifier until an answer stands, also after a
 * reload of the page: the platform acts on an identifier once. While the outcome is open it repeats a few times by itself, which it tells
 * `onOpen` before each time. Its answer is then the open one.
 */
export async function sendMessage({ api, requests, request, onOpen, createId = () => globalThis.crypto.randomUUID(), wait = pause }: Readonly<{
  api: Pick<SentMessagesApi, "send">;
  requests: OpenRequests;
  request: SendMessageRequest;
  onOpen: () => void;
  createId?: () => string;
  wait?: (seconds: number) => Promise<void>;
}>): Promise<SentMessage> {
  const sending = await requests.send({ kind: OpenRequestKind.SentMessage, definition: noVersion, values: JSON.stringify(request) }, createId);
  let repeats = 0;
  try {
    for (; ; repeats += 1) {
      const message = await api.send(sending.id, request);
      const { result } = message;
      if (isFinalMessageResult(result)) {
        sending.decided();
        return message;
      }
      if (result.kind === "operatorNeeded" || repeats === openMessageRepeats) {
        sending.unanswered();
        return message;
      }
      onOpen();
      await wait(sentMessageRetrySeconds);
    }
  } catch (cause: unknown) {
    const sentBefore = sending.sentBefore || repeats > 0;
    if (nothingDone(cause, sentBefore)) sending.unused();
    else if (isTaken(cause)) sending.taken();
    else sending.unanswered();
    throw new MessageNotSentError(failureText(cause, sending.id, sentBefore), { cause });
  }
}

const sameAgain = "Send the same entries again here, or choose “Ask what became of it”: neither delivers the Message twice.";

/** What is told of a sending that failed. Only the answer to a first one says that nothing was sent at all. */
function failureText(cause: unknown, commandId: string, sentBefore: boolean): string {
  if (isTaken(cause)) {
    if (!sentBefore) return "This try sent nothing, because its identifier belongs to another Message already. Send the same again: it gets another identifier.";
    return `This try sent nothing. Its identifier ${commandId} belongs to a Message with other content or from another person. Before you send it anew, look among the Messages sent last, or ask the operations group, whether that one was yours.`;
  }
  const earlier = sentBefore ? ` What became of the earlier sending of this Message is still open. ${sameAgain}` : "";
  if (cause instanceof NotAdmittedError) return `${cause.message}${earlier}`;
  if (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Forbidden) {
    return `This try sent nothing. Only members of the operations group can send a Message to an instance that waits. Ask one of them to send it.${earlier}`;
  }
  if (cause instanceof DefinitionApiError && cause.status < 500) return `This try sent nothing. ${cause.message}${earlier}`;
  return `It is not known whether the platform took the Message${cause instanceof DefinitionApiError ? `: ${cause.message}` : ", since no answer came back."} ${sameAgain}`;
}

function pause(seconds: number): Promise<void> {
  return new Promise((resolve) => { setTimeout(resolve, seconds * 1_000); });
}
