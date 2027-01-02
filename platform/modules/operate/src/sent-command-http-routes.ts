import { InvalidSendRequestError, PublicApiErrorCode, parseWireJson, reportInternalFailure } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter, SendApiErrorCodes, SentPlace } from "@bpmn-lean/platform-contracts";

import { requireBodylessGet } from "./bodyless-get.js";
import { readBoundedBody } from "./bounded-body.js";
import type { SendRefusal } from "./sent-commands.js";

/** One kind of command as its routes need it. `Sent` is what a sender is told, and `Page` the list. */
export type SentCommandRoutesOptions<Wanted, Sent, Page> = Readonly<{
  noun: string;
  /** Which command the address names, `null` for another address, and whether it is that of the list. */
  matchOne(pathname: string): Readonly<{ commandId: string }> | null;
  matchList(pathname: string, search: string): Readonly<{ before: SentPlace | null }> | null;
  requestByteLimit: number;
  decodeRequest(value: unknown): Wanted;
  send(commandId: string, request: Wanted): Promise<Readonly<{ kind: "sent"; sent: Sent }> | SendRefusal>;
  /** `"forbidden"` where this person may see none of the kind. */
  find(commandId: string): Promise<Sent | "forbidden" | null>;
  list(before: SentPlace | null): Promise<Page | null>;
  /** The status of the answer, and its body as it is public. */
  answer(sent: Sent): Readonly<{ status: number; retryAfterSeconds?: number; body: unknown }>;
  page(page: Page): unknown;
  /** Why this person may not send it. */
  forbidden: string;
  /** Under which name a failure is reported. */
  reportedAs: string;
  reportInternalFailure: InternalFailureReporter;
}>;

/** Sends a command of one kind by its name, and tells what became of one and which were sent last. */
export class SentCommandHttpRoutes<Wanted, Sent, Page> {
  constructor(private readonly options: SentCommandRoutesOptions<Wanted, Sent, Page>) {}

  async handle(request: Request): Promise<Response | null> {
    const url = new URL(request.url);
    const { noun, matchList, matchOne } = this.options;
    let path: ReturnType<typeof matchOne>;
    try {
      const list = matchList(url.pathname, url.search);
      if (list !== null) return await this.#list(request, list.before);
      path = matchOne(url.pathname);
    } catch (error: unknown) {
      if (error instanceof InvalidSendRequestError) return invalidRequest(error.message);
      throw error;
    }
    if (path === null) return null;
    const { commandId } = path;
    if (url.search !== "") return invalidRequest(`The address of a ${noun} takes no query.`);
    switch (request.method) {
      case "PUT": return await this.#send(request, commandId);
      case "GET": return await this.#find(request, commandId);
      default: {
        const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, `A ${noun} is sent with PUT, and asked for with GET.`);
        response.headers.set("allow", "GET, PUT");
        return response;
      }
    }
  }

  async #send(request: Request, commandId: string): Promise<Response> {
    const { noun, requestByteLimit } = this.options;
    if (request.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase() !== "application/json") {
      return errorResponse(415, PublicApiErrorCode.UnsupportedMediaType, `The ${noun} must be JSON.`);
    }
    let wanted: Wanted;
    try {
      wanted = this.options.decodeRequest(parseWireJson(await readBoundedBody(request, requestByteLimit, {
        invalid: () => new TypeError(`the length of the ${noun} is invalid`), tooLarge: () => new BodyTooLarge(),
      })));
    } catch (error: unknown) {
      if (error instanceof BodyTooLarge) {
        return errorResponse(413, PublicApiErrorCode.PayloadTooLarge, `The ${noun} has more than ${String(requestByteLimit)} bytes. Nothing was sent.`);
      }
      return invalidRequest(error instanceof InvalidSendRequestError ? error.message : "The body must be one JSON object.");
    }
    try {
      const answer = await this.options.send(commandId, wanted);
      switch (answer.kind) {
        case "sent": return this.#told(answer.sent);
        case "conflict":
          return errorResponse(409, PublicApiErrorCode.Conflict, `This identifier belongs to another ${noun}, which has another content or another sender. Nothing was sent. Give each ${noun} an identifier of its own.`);
        case "forbidden":
          return errorResponse(403, PublicApiErrorCode.Forbidden, this.options.forbidden);
      }
    } catch (error: unknown) {
      this.#report(request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, `The ${noun} could not be stored, and this request did not send it. Send it again under the same identifier.`);
    }
  }

  async #list(request: Request, before: SentPlace | null): Promise<Response> {
    const { noun } = this.options;
    if (request.method !== "GET") {
      const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, `The ${noun}s sent last are read with GET. Send one with PUT, under an identifier of its own.`);
      response.headers.set("allow", "GET");
      return response;
    }
    if (await hasBody(request)) return invalidRequest(`The question for the ${noun}s has no body.`);
    try {
      const page = await this.options.list(before);
      return page === null ? errorResponse(403, PublicApiErrorCode.Forbidden, `Only the operations group sees which ${noun}s were sent.`) : jsonResponse(200, this.options.page(page));
    } catch (error: unknown) {
      this.#report(request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, `The ${noun}s sent last could not be read.`);
    }
  }

  async #find(request: Request, commandId: string): Promise<Response> {
    const { noun } = this.options;
    if (await hasBody(request)) return invalidRequest(`The question for a ${noun} has no body.`);
    try {
      const sent = await this.options.find(commandId);
      if (sent === "forbidden") return errorResponse(403, PublicApiErrorCode.Forbidden, `Only the operations group sees what became of a ${noun}.`);
      return sent === null ? errorResponse(404, PublicApiErrorCode.NotFound, `No ${noun} that you may see has this identifier.`) : this.#told(sent);
    } catch (error: unknown) {
      this.#report(request, error);
      return errorResponse(500, PublicApiErrorCode.InternalFailure, `What became of the ${noun} could not be read.`);
    }
  }

  #told(sent: Sent): Response {
    const { status, retryAfterSeconds, body } = this.options.answer(sent);
    const response = jsonResponse(status, body);
    if (retryAfterSeconds !== undefined) response.headers.set("retry-after", String(retryAfterSeconds));
    return response;
  }

  #report(request: Request, error: unknown): void {
    reportInternalFailure(this.options.reportInternalFailure, this.options.reportedAs, request, error);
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

function invalidRequest(message: string): Response {
  return errorResponse(400, PublicApiErrorCode.InvalidRequest, message);
}

function errorResponse(status: number, code: typeof SendApiErrorCodes[number], message: string): Response {
  return jsonResponse(status, { error: { code, message } });
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
