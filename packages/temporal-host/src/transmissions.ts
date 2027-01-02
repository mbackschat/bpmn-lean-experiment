/**
 * What the connection knows of the transmissions of one call. SDK 1.27.0 sends a request whose answer was lost again by
 * itself (`grpc-retry.js`), out of the caller's sight, and the first transmission may still be on its way when a later one
 * is refused. So a refusal is the answer to the whole call only when no transmission before it went unanswered.
 *
 * The SDK calls an interceptor once per request, within the call that makes it, so the record of that call is taken from
 * the asynchronous context there; the repeats run in another one. The delays and the decision to repeat stay the SDK's,
 * within the time the call has.
 */
import { AsyncLocalStorage } from "node:async_hooks";

import { defaultGrpcRetryOptions, isGrpcServiceError, makeGrpcRetryInterceptor, type ConnectionOptions, type GrpcRetryOptions } from "@temporalio/client";

import { saysExhausted } from "./status-detail.js";
import { SendingOverError, currentReading, isSentOnce, sendLimitEpochMs } from "./send-limit.js";

type Interceptor = NonNullable<ConnectionOptions["interceptors"]>[number];
type Status = Parameters<GrpcRetryOptions["delayFunction"]>[1];

/** The gRPC status RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const resourceExhausted = 8;
/** And UNAVAILABLE, and those the connection gives by itself: CANCELLED and DEADLINE_EXCEEDED. */
const unavailable = 14;
const ownStatuses: readonly number[] = [1, 4];
/** How long before the server counts as away a reading tries it for the last time, however long the SDK would pause. */
const lastTryMs = 100;

const calls = new AsyncLocalStorage<Transmissions>();

/**
 * The transmissions of one call, which runs in `run`. From `sendBeforeEpochMs` on nobody waits for it, and somebody else may
 * have settled what it asks for by then, so it sends nothing any more. What it has sent it cannot take back: a request that
 * ends with that time is cancelled, and may be taken all the same.
 */
export class Transmissions {
  #seen = false;
  #unanswered = false;

  constructor(readonly sendBeforeEpochMs = Infinity) {}

  async run<T>(call: () => Promise<T>): Promise<T> {
    this.requireTime();
    return await calls.run(this, call);
  }

  /** Throws once the call's time is over. It is wall-clock time, which goes on while the computer sleeps. */
  requireTime(): void {
    requireTimeBefore(this.sendBeforeEpochMs);
  }

  /** A request of the call goes out over a connection that records its transmissions. */
  seen(): void {
    this.#seen = true;
  }

  /** A transmission ended without the server's word on it, and the request is sent again. */
  unanswered(): void {
    this.#unanswered = true;
  }

  /**
   * Throws unless the refusal `code` is the answer to the whole call: an earlier transmission may still be taken, or the
   * connection recorded none, which would hide that.
   */
  requireWholeAnswer(code: string): void {
    if (!this.#seen) throw new TypeError(`the connection records no transmissions (recordingRetries of @bpmn-lean/temporal-host/transmissions), so a refusal says nothing for good (${code})`);
    if (this.#unanswered) throw new Error(`a repeat of the request was refused (${code}), and an earlier transmission of it may still be taken`);
  }
}

function requireTimeBefore(epochMs: number): void {
  if (Date.now() >= epochMs) throw new SendingOverError("nothing is sent any more: the caller no longer waits for it");
}

/**
 * Whether `error` says that Temporal gave no answer for now, so that the same request may get one later: its time was over, nobody was
 * reached, or the server had no room for it. Every other failure is one of the program, or a refusal that waiting does not end, as of the
 * credentials. A certificate that is refused ends the connection before any request and looks like a server that is away.
 */
export function gaveNoAnswer(error: unknown): boolean {
  for (let at = error; at instanceof Error; at = at.cause) {
    if (at instanceof SendingOverError) return true;
    if (isGrpcServiceError(at)) return at.code === resourceExhausted || at.code === unavailable || ownStatuses.includes(at.code);
  }
  return false;
}

/** The record of the call that is being made, for whoever carries its requests. */
export function currentTransmissions(): Transmissions | undefined {
  return calls.getStore();
}

/**
 * Whether `status` is the server's own word that it did not take the request. Server 1.31.2 answers RESOURCE_EXHAUSTED
 * before an Update enters the Run's registry, or once the Run can accept it no more: at once when it was too large
 * (`update/update.go` 301-312), or when the Run continues as new before it accepted it (`runIsClosing`;
 * `service/history/api/updateworkflow/api.go` 74-190, `update/registry.go` 404-431, `update/abort_reason.go` 72-84). It
 * always gives its typed detail. A status without it, or with one that is not read, may be the connection's, as for a
 * stream reset with ENHANCE_YOUR_CALM (`@grpc/grpc-js` `subchannel-call.js`), or another server's. No other status that
 * the SDK repeats excludes that the request was taken.
 */
function isServerRefusal({ code, metadata }: Status): boolean {
  return code === resourceExhausted && saysExhausted(metadata.get("grpc-status-details-bin"));
}

/** The message of the server's `ErrWorkflowClosing` (Server 1.31.2, `service/history/consts/const.go` 62-67). */
const closingMessage = "workflow operation can not be applied because workflow is closing";

const saysClosing = (status: Status): boolean => status.details === closingMessage && isServerRefusal(status);

/**
 * Whether a request failed because the Run it named is closing. Server 1.31.2 says so of a Run that still runs and is about
 * to close, which may go on all the same (`service/history/api/updateworkflow/api.go` 148-154), and of an Update a Run had
 * not accepted when it continued as new. That Update stays in the closed Run's registry, so every repeat to this Run is
 * answered so for as long as the server keeps the Run in memory (`update/update.go`, `abort`). By itself it tells
 * neither which of the two it is nor what became of another request under the same Update ID. Over a Worker's connection it never
 * matches: the SDK leaves the status message out of `details` there (`@temporalio/core-bridge` 1.27.0, `errors.ts`,
 * `ServiceError.fromNative`), so such a failure stays one without an answer.
 */
export function runIsClosing(error: unknown): boolean {
  for (let cause = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause)) return saysClosing(cause);
  }
  return false;
}

/** The gRPC status FAILED_PRECONDITION, which the SDK does not repeat. */
const failedPrecondition = 9;
/** What the message holds with which the server refuses the first Update beyond `history.maxTotalUpdates` (Server 1.31.2, `temporal-premises.temporal-test.ts`). */
const updatesSpentMessage = "The limit on the total number of distinct updates in this workflow has been reached";

/**
 * Whether the server refused an Update since its Run accepted all the 2,000 one takes. It says so before it hands the Update to
 * the Run, which so knows nothing of it; the next Run takes Updates again. The server's text stands in `details` over a client's connection, and over a Worker's
 * in the error's own message alone (`@temporalio/core-bridge` 1.27.0, `src/client.rs` 226: `cx.error(self.message())`, which
 * sets no `details`). For an Update-with-Start the SDK puts it into the message too, over either (`@temporalio/client`
 * 1.27.0, `helpers.ts`, `rethrowKnownErrorTypes`), and leaves in `details` what the server said of the whole call.
 */
export function updatesSpent(error: unknown): boolean {
  for (let cause = error; cause instanceof Error; cause = cause.cause) {
    if (isGrpcServiceError(cause)) return cause.code === failedPrecondition && [cause.details, cause.message].some((text) => text.includes(updatesSpentMessage));
  }
  return false;
}

/**
 * The SDK's default interceptor, which repeats a request, telling the call's record of each transmission it repeats. A
 * request of a call or of work (`send-limit.ts`) that has a time ends with it: it is not begun later, no repeat is waited
 * for that would be, and gRPC cancels the one that is not answered by then, which still waits for its connection perhaps.
 * One of a reading (`sendingFor`) is not repeated once that is over, nor once the server counts as away.
 *
 * A recorded call names its Run, so one that is told the Run is closing decides itself where to go on: the SDK would ask
 * a closed Run ten times over about forty seconds. A call without a record names a chain, whose next Run takes the repeat.
 */
export const recordingRetries: Interceptor = (options, nextCall) => {
  const transmissions = calls.getStore();
  transmissions?.seen();
  const end = Math.min(transmissions?.sendBeforeEpochMs ?? Infinity, sendLimitEpochMs());
  requireTimeBefore(end);
  const reading = currentReading();
  if (reading?.over) throw new SendingOverError("nothing is sent any more: the reading is over");
  const once = isSentOnce();
  const defaults = defaultGrpcRetryOptions();
  let delayMs = 0;
  return makeGrpcRetryInterceptor({
    ...defaults,
    // Asked for every status, the last one too.
    retryableDecider: (attempt, status) => {
      if (status.code === unavailable) reading?.unreachable();
      else if (!ownStatuses.includes(status.code)) reading?.answered();
      if (once || reading?.over || !defaults.retryableDecider(attempt, status)) return false;
      if (transmissions !== undefined && saysClosing(status)) return false;
      delayMs = defaults.delayFunction(attempt, status);
      if (reading !== undefined && status.code === unavailable) {
        delayMs = Math.min(delayMs, reading.awayFromEpochMs - lastTryMs - Date.now());
        if (delayMs <= 0) return false;
      }
      return Date.now() + delayMs < end;
    },
    // Asked once for each transmission that is followed by another, right after the decision.
    delayFunction: (_attempt, status) => {
      if (!isServerRefusal(status)) transmissions?.unanswered();
      return delayMs;
    },
  })(end === Infinity ? options : { ...options, deadline: Math.min(Number(options.deadline ?? Infinity), end) }, nextCall);
};
