import { Server } from "node:http";
import type {
  IncomingHttpHeaders,
  IncomingMessage,
  ServerResponse,
} from "node:http";
import { Readable, finished } from "node:stream";
import { pipeline } from "node:stream/promises";

import { DiagnosedFailure, FailureDiagnosis, PublicApiErrorCode, RequestBrokenOffError, isReadGivenUp, isRequestBrokenOff, personHeaderName, personHeaderValue, webBuildHeaderName } from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import type { RequestActors } from "@bpmn-lean/platform-identity-policy";
import { ConnectionUse, connectionsFor } from "@bpmn-lean/platform-postgresql-runtime";

import { errorResponse } from "./error-response.js";
import {
  validatePublicOrigin,
} from "./public-origin.js";
import type { ValidatedPublicOrigin } from "./public-origin.js";
import { RequestTime, engineShare } from "./request-time.js";
import type { WaitingRequest } from "./request-time.js";
import type { SignIn } from "./sign-in.js";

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

/**
 * What a request is told that got no answer in time, `null` for one of an entry that has no words of its own for that. One that has is
 * told after `engineShare` of its limit, as whoever waits for anything else of the engine.
 */
export type UnansweredReply = (request: Request) => Response | null;

/** Told of each request that was refused before any route saw it, by the kind of fault alone, since its address is the sender's choice. */
export type UnreadableRequestReporter = (error: DiagnosedFailure) => void;

export type PlatformHttpServerOptions = Readonly<{
  publicOrigin: string;
  routes: ReadonlyArray<PlatformHttpRoute>;
  reportInternalFailure: InternalFailureReporter;
  reportUnreadable?: UnreadableRequestReporter;
  answerLimitMs?: number;
  requestTime?: RequestTime;
  unanswered?: UnansweredReply;
  /** What names the web build the server serves, which every answer under `/api` then carries. */
  webBuild?: string | null;
}>;

/** The routes that work for a person, and what tells who that is. Every address that no open route answers belongs here, an unknown one too. */
export type PersonalRoutes = Readonly<{
  signIn: SignIn;
  /** What the routes ask for the person, who is there while their work for the request lasts. */
  actors: RequestActors;
  routes: ReadonlyArray<PlatformHttpRoute>;
}>;

type StreamingRequestInit = RequestInit & Readonly<{
  duplex: "half";
}>;

/** Adapts Node HTTP transport to ordered Fetch routes without assigning request authority to Host. It knows no person, so all its routes are open. */
export function createPlatformHttpServer(
  options: PlatformHttpServerOptions,
): Server {
  return createPlatformHttpServerFromValidatedOrigin({
    publicOrigin: validatePublicOrigin(options.publicOrigin),
    openRoutes: options.routes,
    personal: null,
    reportInternalFailure: options.reportInternalFailure,
    reportUnreadable: options.reportUnreadable ?? (() => undefined),
    answerLimitMs: options.answerLimitMs ?? defaultAnswerLimitMs,
    ...(options.requestTime === undefined ? {} : { requestTime: options.requestTime }),
    ...(options.unanswered === undefined ? {} : { unanswered: options.unanswered }),
    webBuild: options.webBuild ?? null,
  });
}

export function createPlatformHttpServerFromValidatedOrigin(
  options: Readonly<{
    publicOrigin: ValidatedPublicOrigin;
    /** Tried first, for everybody and without a person. */
    openRoutes: ReadonlyArray<PlatformHttpRoute>;
    personal: PersonalRoutes | null;
    reportInternalFailure: InternalFailureReporter;
    reportUnreadable: UnreadableRequestReporter;
    answerLimitMs: number;
    /** Told how long the person of each request waits, for whatever its routes ask the engine. */
    requestTime?: RequestTime;
    unanswered?: UnansweredReply;
    webBuild: string | null;
  }>,
): Server {
  const publicOrigin = options.publicOrigin;
  const openRoutes = snapshotRoutes(options.openRoutes);
  const personal = options.personal === null ? null : { ...options.personal, routes: snapshotRoutes(options.personal.routes) };
  const reportInternalFailure = options.reportInternalFailure;
  const { answerLimitMs, requestTime = new RequestTime(), unanswered = () => null, webBuild, reportUnreadable } = options;
  const server = new PlatformHttpServer();
  server.on("request", (incoming, outgoing) => {
    // Set before anything is answered, so that every answer has it, a failure's too.
    if (webBuild !== null && /^\/api(?:[/?]|$)/u.test(incoming.url ?? "")) outgoing.setHeader(webBuildHeaderName, webBuild);
    void serveIncomingRequest(
      publicOrigin,
      openRoutes,
      personal,
      reportInternalFailure,
      reportUnreadable,
      answerLimitMs,
      requestTime,
      unanswered,
      incoming,
      outgoing,
      server.signalOf(outgoing),
    );
  });
  return server;
}

/** Tells each request when nobody waits for its answer any more, and when the server stops, which waits for the requests under way. */
class PlatformHttpServer extends Server {
  readonly #underWay = new Set<AbortController>();
  #stopping = false;

  override close(closed?: (error?: Error) => void): this {
    this.#stopping = true;
    for (const request of this.#underWay) request.abort();
    return super.close(closed);
  }

  signalOf(outgoing: ServerResponse): AbortSignal {
    const request = new AbortController();
    if (this.#stopping) {
      request.abort();
      return request.signal;
    }
    this.#underWay.add(request);
    outgoing.once("close", () => {
      this.#underWay.delete(request);
      request.abort();
    });
    return request.signal;
  }
}

function isRead(method = "GET"): boolean {
  return method === "GET" || method === "HEAD";
}

async function serveIncomingRequest(
  publicOrigin: string,
  openRoutes: ReadonlyArray<PlatformHttpRoute>,
  personal: PersonalRoutes | null,
  reportInternalFailure: InternalFailureReporter,
  reportUnreadable: UnreadableRequestReporter,
  answerLimitMs: number,
  requestTime: RequestTime,
  unansweredReply: UnansweredReply,
  incoming: IncomingMessage,
  outgoing: ServerResponse,
  over: AbortSignal,
): Promise<void> {
  const signal = isRead(incoming.method) ? over : null;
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
  let unansweredResponse: Response | null = null;
  let body: RequestBody | null = null;
  try {
    const url = requestUrl(publicOrigin, incoming.url ?? "/");
    if (url === null || incoming.method === "TRACE") {
      reportUnreadable(new DiagnosedFailure(url === null ? FailureDiagnosis.RequestAddressUnreadable : FailureDiagnosis.RequestMethodUnsupported));
      await writeFetchResponse(incoming, unreadableResponse(url === null), outgoing, over);
      return;
    }
    body = isRead(incoming.method) ? null : requestBody(incoming);
    const asked = createFetchRequest(url, incoming, body, signal, personal?.signIn.ownHeaders ?? noHeaders);
    unansweredResponse = unansweredReply(asked);
    const response = await answerWithin(answerLimitMs, unansweredResponse === null ? 1 : engineShare, requestTime, incoming, () => answerOf(openRoutes, personal, asked, incoming, outgoing), report)
      ?? errorResponse(404, PublicApiErrorCode.NotFound, "Resource not found.");
    body?.discard();
    await writeFetchResponse(incoming, response, outgoing, over);
  } catch (error: unknown) {
    body?.discard();
    report(error);
    if (outgoing.headersSent || outgoing.writableEnded) {
      if (!outgoing.destroyed) {
        outgoing.destroy();
      }
      return;
    }
    const response = isUnanswered(error) && unansweredResponse !== null ? unansweredResponse : errorResponse(
      500,
      PublicApiErrorCode.InternalFailure,
      isUnanswered(error) ? "The request got no answer in time. It may still take effect." : "Internal server error.",
    );
    try {
      await writeFetchResponse(incoming, response, outgoing, over);
    } catch {
      if (!outgoing.destroyed) {
        outgoing.destroy();
      }
    }
  }
}

/** What the first route answers that knows the address of `request`. No personal one sees a request whose person is missing or may not change anything. */
async function answerOf(
  openRoutes: ReadonlyArray<PlatformHttpRoute>,
  personal: PersonalRoutes | null,
  request: Request,
  incoming: IncomingMessage,
  outgoing: ServerResponse,
): Promise<Response | null> {
  // Whether the server is ready has to be told also while many look.
  const open = await connectionsFor(ConnectionUse.Action, async () => await dispatch(openRoutes, request));
  if (open !== null || personal === null) return open;
  const { actor, refusal } = personal.signIn.admit(request.method, incoming.rawHeaders);
  // Set here, so that a failure's answer has it too.
  if (actor !== null) outgoing.setHeader(personHeaderName, personHeaderValue(actor.id));
  if (refusal !== null) return refusal;
  const use = isRead(request.method) ? ConnectionUse.Look : ConnectionUse.Action;
  return await personal.actors.within(actor, async () => await connectionsFor(use, async () => await dispatch(personal.routes, request)));
}

/**
 * What `work` answers, or a failure once the server took nothing more of the request for `share` of `limitMs` and waits for none of it.
 * Nothing is taken back then: the work goes on and records what comes of it, as the services do for an answer that is late, and
 * a failure of it is reported.
 */
async function answerWithin(
  limitMs: number,
  share: number,
  requestTime: RequestTime,
  incoming: IncomingMessage,
  answer: () => Promise<Response | null>,
  reportLate: (error: unknown) => void,
): Promise<Response | null> {
  let expire!: () => void;
  const expired = new Promise<typeof unanswered>((resolve) => { expire = () => { resolve(unanswered); }; });
  let timer: ReturnType<typeof setTimeout> | undefined;
  const waiting: WaitingRequest = { untilMs: 0 };
  const begin = (): void => {
    clearTimeout(timer);
    waiting.untilMs = performance.now() + limitMs * engineShare;
    timer = setTimeout(() => {
      // The stream still flows, so the client is slow with its body, for which Node has a limit of its own
      // (`Server.requestTimeout`). One that no route reads at the moment does not flow, and has this limit.
      if (incoming.readableFlowing === true && !incoming.readableEnded && !incoming.destroyed) begin();
      else expire();
    }, limitMs * share);
  };
  begin();
  incoming.on("data", begin).on("end", begin);
  const work = requestTime.within(waiting, answer);
  try {
    const first = await Promise.race([work, expired]);
    if (first !== unanswered) return first;
  } finally {
    waiting.untilMs = Infinity;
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

const noHeaders: ReadonlySet<string> = new Set();

/** `signal` is absent for a change, whose work goes on whether its client waits or not. No route sees a header whose name, in lower case, is in `withheld`. */
function createFetchRequest(
  url: URL,
  incoming: IncomingMessage,
  body: RequestBody | null,
  signal: AbortSignal | null,
  withheld: ReadonlySet<string>,
): Request {
  const method = incoming.method ?? "GET";
  const headers = requestHeaders(incoming.rawHeaders, incoming.headers);
  for (const name of withheld) headers.delete(name);
  if (body === null) {
    return new Request(url, { method, headers, signal });
  }
  const init: StreamingRequestInit = {
    method,
    headers,
    body: body.stream,
    duplex: "half",
  };
  return new Request(url, init);
}

/** What a route reads of a request, and how the rest is taken and thrown away once the request has its answer. */
type RequestBody = Readonly<{
  /** Its every end but the last byte is a request that broke off, however a route comes to read it. */
  stream: ReadableStream<Uint8Array>;
  discard: () => void;
}>;

/**
 * The body of `incoming`, which flows only while a route waits for some of it. The next request of a connection stands behind the
 * whole body of this one, and Node takes the rest of a body away by itself only where nobody has touched it. So the rest is
 * taken here: closing the connection instead could cost a client that still sends its answer. `Server.requestTimeout` limits
 * how long the rest may take. A route that comes to read only after the answer finds a request that broke off, never a shorter body.
 */
function requestBody(incoming: IncomingMessage): RequestBody {
  let open: ReadableStreamDefaultController<Uint8Array> | null = null;
  const take = (part: Uint8Array): void => {
    incoming.pause();
    open?.enqueue(new Uint8Array(part));
  };
  const discard = (cause?: unknown): void => {
    open?.error(new RequestBrokenOffError({ cause }));
    open = null;
    incoming.off("data", take).resume();
  };
  const stream = new ReadableStream<Uint8Array>({
    start: (controller) => { open = controller; },
    pull: () => { incoming.resume(); },
    cancel: () => { discard(); },
  }, { highWaterMark: 0 });
  incoming.pause().on("data", take);
  finished(incoming, { writable: false }, (error) => {
    if (error) return discard(error);
    open?.close();
    open = null;
  });
  return { stream, discard: () => { discard(); } };
}

/** The URL of `target` at this server, `null` where it is no path of it. The URL rules read `\` as `/`, so one can still lead to another host. */
function requestUrl(publicOrigin: string, target: string): URL | null {
  if (!target.startsWith("/") || target.startsWith("//")) return null;
  const url = URL.parse(target, publicOrigin);
  return url?.origin === publicOrigin ? url : null;
}

/** The answer to a request that no route can be given: the Fetch standard knows no `TRACE`, and no route an address that is no path. */
function unreadableResponse(isAddress: boolean): Response {
  if (isAddress) return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The address of the request is no path of this server.");
  const response = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "Method not allowed.");
  response.headers.set("allow", "GET, HEAD, POST, PUT, DELETE");
  return response;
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
  incoming: IncomingMessage,
  response: Response,
  outgoing: ServerResponse,
  over: AbortSignal,
): Promise<void> {
  if (outgoing.destroyed) {
    // The client hung up before.
    await response.body?.cancel();
    return;
  }
  // A read has no body, and its answer can be too long to be held here.
  const isEarly = !outgoing.shouldKeepAlive && !incoming.complete && !isRead(incoming.method);
  const early = isEarly ? new Uint8Array(await response.arrayBuffer()) : null;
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
  if (early !== null) {
    await writeEarly(incoming, early, outgoing, over);
    return;
  }
  outgoing.flushHeaders();

  if (incoming.method === "HEAD") {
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

/**
 * Writes the whole `answer` to a request that still comes in on a connection that is not kept, and closes only once the rest was taken,
 * its client is gone or the server stops. Node closes such a connection as soon as the answer ends, and a client that still sends then
 * can lose it. The answer tells its length, since a web server in front may send nothing more once it has the head: each side would wait
 * for the end of the other.
 */
async function writeEarly(incoming: IncomingMessage, answer: Uint8Array, outgoing: ServerResponse, over: AbortSignal): Promise<void> {
  outgoing.setHeader("content-length", answer.byteLength);
  outgoing.flushHeaders();
  outgoing.write(answer);
  await new Promise<void>((resolve) => { finished(incoming.resume(), { writable: false, signal: over }, () => { resolve(); }); });
  outgoing.end();
}

/** Whether the client hung up within the answer. A body that fails has an error of its own. */
function isHangUp(error: unknown): boolean {
  return error instanceof Error && "code" in error && error.code === "ERR_STREAM_PREMATURE_CLOSE";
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
