import {
  SentMessageApiErrorCodes, decodePublicApiErrorResponse, decodePublicSentMessages, decodeSentMessage, parseWireJson, sentMessageAnswer, sentMessagePath, sentMessagesPath,
} from "@bpmn-lean/platform-contracts";
import type { PublicSentMessages, SendMessageRequest, SentMessage, SentMessagePlace } from "@bpmn-lean/platform-contracts";

import { browserFetch } from "./browser-fetch.ts";
import { DefinitionApiError, DefinitionProtocolError } from "./definitions-api.ts";
import { NotAdmittedError } from "./page-person.ts";

export type SentMessagesApi = Readonly<{
  send(commandId: string, request: SendMessageRequest): Promise<SentMessage>;
  /** `null` for one that the platform does not know, or that the person may not see. */
  find(commandId: string): Promise<SentMessage | null>;
  list(before?: SentMessagePlace): Promise<PublicSentMessages>;
}>;

/** No answer to a sending came back, so nobody here knows whether the platform has the Message. */
export class MessageUnansweredError extends Error {
  override readonly name = "MessageUnansweredError";
}

/** Same-origin client of the Messages that are sent by their names. */
export class SentMessagesApiClient implements SentMessagesApi {
  readonly #origin: string;
  readonly #fetch: typeof fetch;

  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    this.#origin = new URL(baseUrl).origin;
    this.#fetch = fetcher ?? browserFetch;
  }

  async send(commandId: string, request: SendMessageRequest): Promise<SentMessage> {
    const response = await this.#fetch(new URL(sentMessagePath(commandId), this.#origin), {
      method: "PUT", headers: { accept: "application/json", "content-type": "application/json" }, body: JSON.stringify(request),
    }).catch((cause: unknown): never => {
      throw cause instanceof NotAdmittedError ? cause : new MessageUnansweredError("No answer came back.", { cause });
    });
    const message = await readMessage(response, commandId);
    if (message.name !== request.name || message.receivers !== request.receivers) throw new DefinitionProtocolError("The answer to the Message is that to another one.");
    return message;
  }

  async find(commandId: string): Promise<SentMessage | null> {
    const response = await this.#fetch(new URL(sentMessagePath(commandId), this.#origin), { method: "GET", headers: { accept: "application/json" } });
    return response.status === 404 ? null : await readMessage(response, commandId);
  }

  async list(before?: SentMessagePlace): Promise<PublicSentMessages> {
    const response = await this.#fetch(new URL(sentMessagesPath(before), this.#origin), { method: "GET", headers: { accept: "application/json" } });
    return decodePublicSentMessages(await bodyOf(response));
  }
}

async function readMessage(response: Response, commandId: string): Promise<SentMessage> {
  const message = decodeSentMessage(await bodyOf(response));
  if (message.commandId !== commandId || sentMessageAnswer(message.result).status !== response.status) {
    throw new DefinitionProtocolError("The answer about the Message does not fit what was asked.");
  }
  return message;
}

/** What an answer holds, where it is no error. */
async function bodyOf(response: Response): Promise<unknown> {
  const body = parseWireJson(new Uint8Array(await response.arrayBuffer()));
  if (typeof body !== "object" || body === null || !Object.hasOwn(body, "error")) return body;
  const { error } = decodePublicApiErrorResponse(body, SentMessageApiErrorCodes);
  throw new DefinitionApiError(response.status, error.code, error.message);
}
