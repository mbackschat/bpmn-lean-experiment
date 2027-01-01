import {
  InvalidSendMessageRequestError,
  PublicApiErrorCode,
  decodePublicSentMessages,
  decodeSendMessageRequest,
  decodeSentMessage,
  matchSentMessagePath,
  matchSentMessagesPath,
  parseWireJson,
  reportInternalFailure,
  sendMessageRequestByteLimit,
  sentMessageAnswer,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, SendMessageRequest, SentMessage, SentMessageApiErrorCodes, SentMessagePlace } from "@bpmn-lean/platform-contracts";

import { requireBodylessGet } from "./bodyless-get.js";
import { readBoundedBody } from "./bounded-body.js";
import type { SentMessageService } from "./sent-messages.js";

type SentMessageHttpRoutesOptions = Readonly<{
  messages: Pick<SentMessageService, "send" | "find" | "list">;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Sends a Message by its name, and tells what became of one and which were sent last. */
export class SentMessageHttpRoutes {
  constructor(private readonly options: SentMessageHttpRoutesOptions) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    let path: ReturnType<typeof matchSentMessagePath>;
    try {
      const list = matchSentMessagesPath(url.pathname, url.search);
      if (list !== null) return await this.#list(request, list.before);
      path = matchSentMessagePath(url.pathname);
    } catch (error: unknown) {
      if (error instanceof InvalidSendMessageRequestError) return invalidRequest(error.message);
      throw error;
    }
    if (path === null) return null;
    const { commandId } = path;
    if (url.search !== "") return invalidRequest("The address of a Message takes no query.");
    switch (request.method) {
      case "PUT": return await this.#send(request, commandId);
      case "GET": return await this.#find(request, commandId);
      default: {
        const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "A Message is sent with PUT, and asked for with GET.");
        response.headers.set("allow", "GET, PUT");
        return response;
      }
    }
  }

  async #send(request: Request, commandId: string): Promise<Response> {
    if (request.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase() !== "application/json") {
      return errorResponse(415, PublicApiErrorCode.UnsupportedMediaType, "The Message must be JSON.");
    }
    let wanted: SendMessageRequest;
    try {
      wanted = decodeSendMessageRequest(parseWireJson(await readBoundedBody(request, sendMessageRequestByteLimit, {
        invalid: () => new TypeError("the length of the Message is invalid"), tooLarge: () => new BodyTooLarge(),
      })));
    } catch (error: unknown) {
      if (error instanceof BodyTooLarge) {
        return errorResponse(413, PublicApiErrorCode.PayloadTooLarge, `The Message has more than ${String(sendMessageRequestByteLimit)} bytes. Nothing was sent.`);
      }
      return invalidRequest(error instanceof InvalidSendMessageRequestError ? error.message : "The body must be one JSON object.");
    }
    try {
      const answer = await this.options.messages.send(commandId, wanted);
      switch (answer.kind) {
        case "sent": return messageResponse(answer.message);
        case "conflict":
          return errorResponse(409, PublicApiErrorCode.Conflict, "This identifier belongs to another Message, which has another content or another sender. Nothing was sent. Give each Message an identifier of its own.");
        case "forbidden":
          return errorResponse(403, PublicApiErrorCode.Forbidden, 'Only the operations group may send a Message to an instance that waits. With "receivers": "start" everybody may begin a process. Nothing was sent.');
      }
    } catch (error: unknown) {
      this.#report(request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, "The Message could not be stored, and this request did not send it. Send it again under the same identifier.");
    }
  }

  async #list(request: Request, before: SentMessagePlace | null): Promise<Response> {
    if (request.method !== "GET") {
      const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The Messages sent last are read with GET. Send one with PUT, under an identifier of its own.");
      response.headers.set("allow", "GET");
      return response;
    }
    if (await hasBody(request)) return invalidRequest("The question for the Messages has no body.");
    try {
      const page = await this.options.messages.list(before);
      return page === null ? errorResponse(403, PublicApiErrorCode.Forbidden, "Only the operations group sees which Messages were sent.") : jsonResponse(200, decodePublicSentMessages(page));
    } catch (error: unknown) {
      this.#report(request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, "The Messages sent last could not be read.");
    }
  }

  async #find(request: Request, commandId: string): Promise<Response> {
    if (await hasBody(request)) return invalidRequest("The question for a Message has no body.");
    try {
      const message = await this.options.messages.find(commandId);
      return message === null ? errorResponse(404, PublicApiErrorCode.NotFound, "No Message that you may see has this identifier.") : messageResponse(message);
    } catch (error: unknown) {
      this.#report(request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, "What became of the Message could not be read.");
    }
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, "SentMessageHttpRoutes", request, error);
  }
}

async function hasBody(request: Request): Promise<boolean> {
  try {
    await requireBodylessGet(request, (_method, length) => {
      if (length !== 0) throw new TypeError("the request has no body");
    });
    return false;
  } catch {
    return true;
  }
}

class BodyTooLarge extends Error {}

function messageResponse(message: SentMessage): Response {
  const { status, retryAfterSeconds } = sentMessageAnswer(message.result);
  const response = jsonResponse(status, decodeSentMessage(message));
  if (retryAfterSeconds !== undefined) response.headers.set("retry-after", String(retryAfterSeconds));
  return response;
}

function invalidRequest(message: string): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, message);
}

function errorResponse(status: number, code: typeof SentMessageApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
