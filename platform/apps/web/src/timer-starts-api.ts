import {
  TimerStartApiErrorCodes, decodeTimerStartChangeApiResponse, decodeTimerStartApiResponse, decodeTimerStartListApiResponse, definitionTimerStartDonePath,
  definitionTimerStartPath, parseWireJson, timerStartsPath,
} from "@bpmn-lean/platform-contracts";
import type {
  PostTimerStartDoneRequest, PublicApiErrorResponse, PublicTimerStart, PutTimerStartRequest, TimerStartChangeResponse, TimerStartResponse, TimerStartListResponse,
} from "@bpmn-lean/platform-contracts";

import { browserFetch } from "./browser-fetch.ts";
import { NotAdmittedError } from "./page-person.ts";

export type TimerStartsApi = Readonly<{
  list(): Promise<TimerStartListResponse>;
  change(timer: Pick<PublicTimerStart, "processId" | "version">, request: PutTimerStartRequest): Promise<TimerStartChangeResponse>;
  done(timer: Pick<PublicTimerStart, "processId" | "version">, request: PostTimerStartDoneRequest): Promise<TimerStartResponse>;
}>;

/** An answer that says that nothing was changed, and why; after any other failure the change may stand. */
export class TimerStartsApiError extends Error {
  readonly status: number;
  readonly code: typeof TimerStartApiErrorCodes[number];

  constructor(status: number, code: typeof TimerStartApiErrorCodes[number], message: string) {
    super(message);
    this.name = "TimerStartsApiError";
    this.status = status;
    this.code = code;
  }
}

/** What is told of a change that failed. After an answer without a reason of the platform's own the change may stand, so nothing is promised of it. */
export function failedChangeText(cause: unknown): string {
  return cause instanceof NotAdmittedError || (cause instanceof TimerStartsApiError && cause.status < 500)
    ? cause.message
    : `It is not known whether this was done: ${failureSentence(cause)} Look at the timer below before you try again.`;
}

export function failureSentence(cause: unknown): string {
  const message = cause instanceof Error ? cause.message : "Unknown platform failure";
  return /[.!?]$/u.test(message) ? message : `${message}.`;
}

/** Same-origin client of the operations group's requests about timers. */
export class TimerStartsApiClient implements TimerStartsApi {
  readonly #origin: string;
  readonly #fetch: typeof fetch;

  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    this.#origin = new URL(baseUrl).origin;
    this.#fetch = fetcher ?? browserFetch;
  }

  async list(): Promise<TimerStartListResponse> {
    return await this.#ask("GET", timerStartsPath(), undefined, decodeTimerStartListApiResponse);
  }

  async change({ processId, version }: Pick<PublicTimerStart, "processId" | "version">, request: PutTimerStartRequest): Promise<TimerStartChangeResponse> {
    return await this.#ask("PUT", definitionTimerStartPath(processId, version), request, decodeTimerStartChangeApiResponse);
  }

  async done({ processId, version }: Pick<PublicTimerStart, "processId" | "version">, request: PostTimerStartDoneRequest): Promise<TimerStartResponse> {
    return await this.#ask("POST", definitionTimerStartDonePath(processId, version), request, decodeTimerStartApiResponse);
  }

  async #ask<Answer extends object>(
    method: string, path: string, body: object | undefined, decode: (value: unknown) => Answer | PublicApiErrorResponse<typeof TimerStartApiErrorCodes[number]>,
  ): Promise<Answer> {
    const response = await this.#fetch(new URL(path, this.#origin), {
      method, headers: { accept: "application/json", ...(body === undefined ? {} : { "content-type": "application/json" }) },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }),
    });
    const decoded = decode(parseWireJson(new Uint8Array(await response.arrayBuffer())));
    if ("error" in decoded) throw new TimerStartsApiError(response.status, decoded.error.code, decoded.error.message);
    if (response.status !== 200) throw new TypeError("The answer about the timers has another status than its content.");
    return decoded;
  }
}
