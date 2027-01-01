import { Server } from "node:http";
import type {
  IncomingHttpHeaders,
  IncomingMessage,
  ServerResponse,
} from "node:http";
import { Readable } from "node:stream";
import { pipeline } from "node:stream/promises";

import { DiagnosedFailure, FailureDiagnosis, PublicApiErrorCode, RequestBrokenOffError, isReadGivenUp, isRequestBrokenOff, webBuildHeaderName } from "@bpmn-lean/platform-contracts";
import type {
  InternalFailureReporter,
  PublicApiErrorCode as PublicApiErrorCodeValue,
  PublicApiErrorResponse,
} from "@bpmn-lean/platform-contracts";

import {
  validatePublicOrigin,
} from "./public-origin.js";
import type { ValidatedPublicOrigin } from "./public-origin.js";

/**
 * One family of entries, `null` for a request of another. A request has its answer limit whether its route reads the body or
 * not; what a route has under way when the limit passes goes on, so it must record what comes of it by itself.
 */
export type PlatformHttpRoute = (
  request: Request,
) => Promise<Response | null>;

/**
 * How long a request may wait for its answer, from the last of it that the server took. An engine without a Worker never
 * answers a command or a start, so neither would the request, and a server that closes would wait for it. A judgement: a
 * Message publication among 8,192 instances took 19.9 s (2026-12-27), and proxies commonly wait 60 s.
 */
export const defaultAnswerLimitMs = 30_000;

/** What a request is told that got no answer in time, `null` for one of an entry that has no words of its own for that. */
export type UnansweredReply = (request: Request) => Response | null;

export type PlatformHttpServerOptions = Readonly<{
  publicOrigin: string;
  routes: ReadonlyArray<PlatformHttpRoute>;
  reportInternalFailure: InternalFailureReporter;
  answerLimitMs?: number;
  unanswered?: UnansweredReply;
  /** What names the web build the server serves, which every answer under `/api` then carries. */
  webBuild?: string | null;
}>;

type StreamingRequestInit = RequestInit & Readonly<{
  duplex: "half";
}>;

/** Adapts Node HTTP transport to ordered Fetch routes without assigning request authority to Host. */
export function createPlatformHttpServer(
  options: PlatformHttpServerOptions,
): Server {
  return createPlatformHttpServerFromValidatedOrigin({
    publicOrigin: validatePublicOrigin(options.publicOrigin),
    routes: options.routes,
    reportInternalFailure: options.reportInternalFailure,
    answerLimitMs: options.answerLimitMs ?? defaultAnswerLimitMs,
    ...(options.unanswered === undefined ? {} : { unanswered: options.unanswered }),
    webBuild: options.webBuild ?? null,
  });
}

export function createPlatformHttpServerFromValidatedOrigin(
  options: Readonly<{
    publicOrigin: ValidatedPublicOrigin;
    routes: ReadonlyArray<PlatformHttpRoute>;
    reportInternalFailure: InternalFailureReporter;
    answerLimitMs: number;
    unanswered?: UnansweredReply;
    webBuild: string | null;
  }>,
): Server {
  const publicOrigin = options.publicOrigin;
  const routes = snapshotRoutes(options.routes);
  const reportInternalFailure = options.reportInternalFailure;
  const { answerLimitMs, unanswered = () => null, webBuild } = options;
  const server = new PlatformHttpServer();
  server.on("request", (incoming, outgoing) => {
    // Set before anything is answered, so that every answer has it, a failure's too.
    if (webBuild !== null && /^\/api(?:[/?]|$)/u.test(incoming.url ?? "")) outgoing.setHeader(webBuildHeaderName, webBuild);
    void serveIncomingRequest(
      publicOrigin,
      routes,
      reportInternalFailure,
      answerLimitMs,
      unanswered,
      incoming,
      outgoing,
      isRead(incoming.method) ? server.signalOfRead(outgoing) : null,
    );
  });
  return server;
}

/** Tells each read when nobody waits for its answer any more, and when the server stops, which waits for the requests under way. */
class PlatformHttpServer extends Server {
  readonly #reads = new Set<AbortController>();
  #stopping = false;

  override close(closed?: (error?: Error) => void): this {
    this.#stopping = true;
    for (const read of this.#reads) read.abort();
    return super.close(closed);
  }

  signalOfRead(outgoing: ServerResponse): AbortSignal {
    const read = new AbortController();
    if (this.#stopping) {
      read.abort();
      return read.signal;
    }
    this.#reads.add(read);
    outgoing.once("close", () => {
      this.#reads.delete(read);
      read.abort();
    });
    return read.signal;
  }
}

function isRead(method = "GET"): boolean {
  return method === "GET" || method === "HEAD";
}

async function serveIncomingRequest(
  publicOrigin: string,
  routes: ReadonlyArray<PlatformHttpRoute>,
  reportInternalFailure: InternalFailureReporter,
  answerLimitMs: number,
  unansweredReply: UnansweredReply,
  incoming: IncomingMessage,
  outgoing: ServerResponse,
  signal: AbortSignal | null,
): Promise<void> {
  // Read from the raw message: the Fetch request may be the thing that failed to exist.
  const report = (error: unknown): void => {
    if (isRequestBrokenOff(error) || isReadGivenUp(error, signal)) return;
    reportInternalFailure({
      route: "PlatformHttpServer",
      method: incoming.method ?? "GET",
      path: requestTargetPath(incoming.url),
      error,
    });
  };
  let request: Request | undefined;
  try {
    request = createFetchRequest(publicOrigin, incoming, signal);
    const response = await answerWithin(answerLimitMs, incoming, dispatch(routes, request), report)
      ?? errorResponse(404, PublicApiErrorCode.NotFound, "Resource not found.");
    await writeFetchResponse(request.method, response, outgoing);
  } catch (error: unknown) {
    report(error);
    if (outgoing.headersSent || outgoing.writableEnded) {
      if (!outgoing.destroyed) {
        outgoing.destroy();
      }
      return;
    }
    const unansweredResponse = isUnanswered(error) && request !== undefined ? unansweredReply(request) : null;
    const response = unansweredResponse ?? errorResponse(
      500,
      PublicApiErrorCode.InternalFailure,
      isUnanswered(error) ? "The request got no answer in time. It may still take effect." : "Internal server error.",
    );
    try {
      await writeFetchResponse(incoming.method ?? "GET", response, outgoing);
    } catch {
      if (!outgoing.destroyed) {
        outgoing.destroy();
      }
    }
  }
}

/**
 * What `work` answers, or a failure once the server took nothing more of the request for `limitMs` and waits for none of it.
 * Nothing is taken back then: the work goes on and records what comes of it, as the services do for an answer that is late, and
 * a failure of it is reported.
 */
async function answerWithin(
  limitMs: number,
  incoming: IncomingMessage,
  work: Promise<Response | null>,
  reportLate: (error: unknown) => void,
): Promise<Response | null> {
  let expire!: () => void;
  const expired = new Promise<typeof unanswered>((resolve) => { expire = () => { resolve(unanswered); }; });
  let timer: ReturnType<typeof setTimeout> | undefined;
  const begin = (): void => {
    clearTimeout(timer);
    timer = setTimeout(() => {
      // The stream still flows, so the client is slow with its body, for which Node has a limit of its own
      // (`Server.requestTimeout`). One nobody reads stops flowing once its buffer is full, and has this limit.
      if (incoming.readableFlowing === true && !incoming.readableEnded && !incoming.destroyed) begin();
      else expire();
    }, limitMs);
  };
  begin();
  incoming.on("data", begin).on("end", begin);
  try {
    const answer = await Promise.race([work, expired]);
    if (answer !== unanswered) return answer;
  } finally {
    incoming.off("data", begin).off("end", begin);
    clearTimeout(timer);
  }
  work.then(async (late) => { await late?.body?.cancel(); }).catch(reportLate);
  throw new DiagnosedFailure(FailureDiagnosis.RequestUnanswered);
}

const unanswered = Symbol("unanswered");

function isUnanswered(error: unknown): boolean {
  return error instanceof DiagnosedFailure && error.diagnosis === FailureDiagnosis.RequestUnanswered;
}

function requestTargetPath(target: string | undefined): string {
  const raw = target ?? "/";
  const end = raw.search(/[?#]/u);
  return end === -1 ? raw : raw.slice(0, end);
}

/** `signal` is absent for a change, whose work goes on whether its client waits or not. */
function createFetchRequest(
  publicOrigin: string,
  incoming: IncomingMessage,
  signal: AbortSignal | null,
): Request {
  const method = incoming.method ?? "GET";
  const url = requestUrl(publicOrigin, incoming.url ?? "/");
  const headers = requestHeaders(incoming.rawHeaders, incoming.headers);
  if (isRead(method)) {
    return new Request(url, { method, headers, signal });
  }
  const init: StreamingRequestInit = {
    method,
    headers,
    body: requestBody(incoming),
    duplex: "half",
  };
  return new Request(url, init);
}

/** The body of `incoming`, whose every end but its last byte is a request that broke off, however a route comes to read it. */
function requestBody(incoming: IncomingMessage): ReadableStream<Uint8Array> {
  const reader = (Readable.toWeb(incoming) as ReadableStream<Uint8Array>).getReader();
  return new ReadableStream<Uint8Array>({
    pull: async (controller) => {
      const part = await reader.read().catch((cause: unknown) => { throw new RequestBrokenOffError({ cause }); });
      if (part.done) controller.close();
      else controller.enqueue(part.value);
    },
    cancel: async (reason) => { await reader.cancel(reason); },
  }, { highWaterMark: 0 });
}

function requestUrl(publicOrigin: string, target: string): URL {
  if (!target.startsWith("/") || target.startsWith("//")) {
    throw new TypeError("incoming request target must use origin form");
  }
  return new URL(target, publicOrigin);
}

function requestHeaders(
  rawHeaders: ReadonlyArray<string>,
  fallbackHeaders: IncomingHttpHeaders,
): Headers {
  const headers = new Headers();
  for (let index = 0; index < rawHeaders.length; index += 2) {
    const name = rawHeaders[index];
    const value = rawHeaders[index + 1];
    if (name !== undefined && value !== undefined) {
      headers.append(name, value);
    }
  }
  if (rawHeaders.length === 0) {
    for (const [name, value] of Object.entries(fallbackHeaders)) {
      if (Array.isArray(value)) {
        value.forEach((item) => headers.append(name, item));
      } else if (value !== undefined) {
        headers.append(name, value);
      }
    }
  }
  return headers;
}

async function dispatch(
  routes: ReadonlyArray<PlatformHttpRoute>,
  request: Request,
): Promise<Response | null> {
  for (const route of routes) {
    const response = await route(request);
    if (response !== null) {
      return response;
    }
  }
  return null;
}

async function writeFetchResponse(
  requestMethod: string,
  response: Response,
  outgoing: ServerResponse,
): Promise<void> {
  if (outgoing.destroyed) {
    // The client hung up before.
    await response.body?.cancel();
    return;
  }
  outgoing.statusCode = response.status;
  // An answer shows what one person may see, and a cache would give it to the next one. Only the files of the web build, the same for all, say otherwise.
  outgoing.setHeader("cache-control", "no-store");
  for (const [name, value] of response.headers) {
    if (name !== "set-cookie") {
      outgoing.setHeader(name, value);
    }
  }
  const cookies = response.headers.getSetCookie();
  if (cookies.length > 0) {
    outgoing.setHeader("set-cookie", cookies);
  }
  outgoing.flushHeaders();

  if (requestMethod === "HEAD") {
    await response.body?.cancel();
    outgoing.end();
    return;
  }
  if (response.body === null) {
    outgoing.end();
    return;
  }
  try {
    await pipeline(Readable.fromWeb(response.body), outgoing);
  } catch (error: unknown) {
    if (!isHangUp(error)) throw error;
  }
}

/** Whether the client hung up within the answer. A body that fails has an error of its own. */
function isHangUp(error: unknown): boolean {
  return error instanceof Error && "code" in error && error.code === "ERR_STREAM_PREMATURE_CLOSE";
}

function errorResponse(
  status: number,
  code: PublicApiErrorCodeValue,
  message: string,
): Response {
  const body = {
    error: { code, message },
  } as const satisfies PublicApiErrorResponse;
  return new Response(JSON.stringify(body), {
    status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

function snapshotRoutes(
  routes: ReadonlyArray<PlatformHttpRoute>,
): ReadonlyArray<PlatformHttpRoute> {
  const snapshot = [...routes];
  if (snapshot.some((route) => typeof route !== "function")) {
    throw new TypeError("routes must contain only route functions");
  }
  return snapshot;
}
