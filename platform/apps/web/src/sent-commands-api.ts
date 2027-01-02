import { SentMessageApiErrorCodes, decodePublicApiErrorResponse, parseWireJson } from "@bpmn-lean/platform-contracts";
import type { SentMessagePlace } from "@bpmn-lean/platform-contracts";

import { browserFetch } from "./browser-fetch.ts";
import { DefinitionApiError, DefinitionProtocolError } from "./definitions-api.ts";
import { unlessNotAdmitted } from "./page-person.ts";
import type { SentAnswer } from "./send-kind.ts";

/** No answer to a sending came back, so nobody here knows whether the platform has it. */
export class SendUnansweredError extends Error {
  override readonly name = "SendUnansweredError";
}

export type SentCommandsApi<Request, Sent, Page> = Readonly<{
  send(commandId: string, request: Request): Promise<Sent>;
  /** `null` for one that the platform does not know, or that the person may not see. */
  find(commandId: string): Promise<Sent | null>;
  list(before?: SentMessagePlace): Promise<Page>;
}>;

/** What tells the addresses and answers of one kind that is sent by its name from those of another. */
export type SentCommandsContract<Request, Sent extends SentAnswer, Page> = Readonly<{
  noun: string;
  path: (commandId: string) => string;
  listPath: (before?: SentMessagePlace) => string;
  decode: (body: unknown) => Sent;
  decodePage: (body: unknown) => Page;
  statusOf: (result: Sent["result"]) => number;
  /** Whether `sent` is about what `request` sends. */
  isOf: (sent: Sent, request: Request) => boolean;
}>;

/** Same-origin client of one kind that is sent by its name. */
export class SentCommandsApiClient<Request, Sent extends SentAnswer, Page> implements SentCommandsApi<Request, Sent, Page> {
  readonly #contract: SentCommandsContract<Request, Sent, Page>;
  readonly #origin: string;
  readonly #fetch: typeof fetch;

  constructor(contract: SentCommandsContract<Request, Sent, Page>, baseUrl: string | URL, fetcher?: typeof fetch) {
    this.#contract = contract;
    this.#origin = new URL(baseUrl).origin;
    this.#fetch = fetcher ?? browserFetch;
  }

  async send(commandId: string, request: Request): Promise<Sent> {
    const { path, isOf, noun } = this.#contract;
    const response = await this.#fetch(new URL(path(commandId), this.#origin), {
      method: "PUT", headers: { accept: "application/json", "content-type": "application/json" }, body: JSON.stringify(request),
    }).catch(unlessNotAdmitted((cause) => new SendUnansweredError("No answer came back.", { cause })));
    const sent = await this.#read(response, commandId);
    if (!isOf(sent, request)) throw new DefinitionProtocolError(`The answer to the ${noun} is that to another one.`);
    return sent;
  }

  async find(commandId: string): Promise<Sent | null> {
    const response = await this.#get(this.#contract.path(commandId));
    return response.status === 404 ? null : await this.#read(response, commandId);
  }

  async list(before?: SentMessagePlace): Promise<Page> {
    return this.#contract.decodePage(await bodyOf(await this.#get(this.#contract.listPath(before))));
  }

  async #get(path: string): Promise<Response> {
    return await this.#fetch(new URL(path, this.#origin), { method: "GET", headers: { accept: "application/json" } });
  }

  async #read(response: Response, commandId: string): Promise<Sent> {
    const sent = this.#contract.decode(await bodyOf(response));
    if (sent.commandId !== commandId || this.#contract.statusOf(sent.result) !== response.status) {
      throw new DefinitionProtocolError(`The answer about the ${this.#contract.noun} does not fit what was asked.`);
    }
    return sent;
  }
}

/** What an answer holds, where it is no error. */
async function bodyOf(response: Response): Promise<unknown> {
  const body = parseWireJson(new Uint8Array(await response.arrayBuffer()));
  if (typeof body !== "object" || body === null || !Object.hasOwn(body, "error")) return body;
  const { error } = decodePublicApiErrorResponse(body, SentMessageApiErrorCodes);
  throw new DefinitionApiError(response.status, error.code, error.message);
}
