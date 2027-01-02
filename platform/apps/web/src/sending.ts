import { PublicApiErrorCode, sentMessageRetrySeconds } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import { isTaken, noVersion, nothingDone } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import { NotAdmittedError } from "./page-person.ts";
import type { SendKind, SentAnswer } from "./send-kind.ts";

/** How often the page sends by itself again what nobody knows the outcome of yet, or what the engine had no room for. */
export const openSendRepeats = 3;

/** A sending that failed, with what the person can do now. */
export class NotSentError extends Error {
  override readonly name = "NotSentError";
}

/**
 * Sends `request` under an identifier of its own, and the same one again under the same identifier until an answer stands, also after a
 * reload of the page: the platform acts on an identifier once. While the outcome is open it repeats a few times by itself, which it tells
 * `onOpen` before each time. Its answer is then the open one.
 */
export async function sendOnce<Request, Sent extends SentAnswer>({ kind, api, requests, request, onOpen, createId = () => globalThis.crypto.randomUUID(), wait = pause }: Readonly<{
  kind: SendKind<Sent>;
  api: Readonly<{ send: (commandId: string, request: Request) => Promise<Sent> }>;
  requests: OpenRequests;
  request: Request;
  onOpen: () => void;
  createId?: () => string;
  wait?: (seconds: number) => Promise<void>;
}>): Promise<Sent> {
  const sending = await requests.send({ kind: kind.openRequest, definition: noVersion, values: JSON.stringify(request) }, createId);
  let repeats = 0;
  try {
    for (; ; repeats += 1) {
      const sent = await api.send(sending.id, request);
      if (kind.isFinal(sent.result)) {
        sending.decided();
        return sent;
      }
      if (sent.result.kind === "operatorNeeded" || repeats === openSendRepeats) {
        sending.unanswered();
        return sent;
      }
      onOpen();
      await wait(sentMessageRetrySeconds);
    }
  } catch (cause: unknown) {
    const sentBefore = sending.sentBefore || repeats > 0;
    if (nothingDone(cause, sentBefore)) sending.unused();
    else if (isTaken(cause)) sending.taken();
    else sending.unanswered();
    throw new NotSentError(failureText(cause, sending.id, sentBefore, kind), { cause });
  }
}

/** What is told of a sending that failed. Only the answer to a first one says that nothing was sent at all. */
function failureText(cause: unknown, commandId: string, sentBefore: boolean, { noun, onlyOperators, openWithoutRight }: Pick<SendKind<SentAnswer>, "noun" | "onlyOperators" | "openWithoutRight">): string {
  const sameAgain = `Send the same entries again here, or choose “Ask what became of it”: neither delivers the ${noun} twice.`;
  if (isTaken(cause)) {
    if (!sentBefore) return `This try sent nothing, because its identifier belongs to another ${noun} already. Send the same again: it gets another identifier.`;
    return `This try sent nothing. Its identifier ${commandId} belongs to a ${noun} with other content or from another person. Before you send it anew, look among the ${noun}s sent last, or ask the operations group, whether that one was yours.`;
  }
  const earlier = sentBefore ? ` What became of the earlier sending of this ${noun} is still open. ${sameAgain}` : "";
  if (cause instanceof NotAdmittedError) return `${cause.message}${earlier}`;
  if (cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Forbidden) return `This try sent nothing. ${sentBefore ? openWithoutRight : onlyOperators}`;
  if (cause instanceof DefinitionApiError && cause.status < 500) return `This try sent nothing. ${cause.message}${earlier}`;
  return `It is not known whether the platform took the ${noun}${cause instanceof DefinitionApiError ? `: ${cause.message}` : ", since no answer came back."} ${sameAgain}`;
}

function pause(seconds: number): Promise<void> {
  return new Promise((resolve) => { setTimeout(resolve, seconds * 1_000); });
}
