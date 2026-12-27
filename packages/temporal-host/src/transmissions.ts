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

import { defaultGrpcRetryOptions, makeGrpcRetryInterceptor, type ConnectionOptions, type GrpcRetryOptions } from "@temporalio/client";

import { saysExhausted } from "./exhaustion-detail.js";

type Interceptor = NonNullable<ConnectionOptions["interceptors"]>[number];
type Status = Parameters<GrpcRetryOptions["delayFunction"]>[1];

/** The gRPC status RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const resourceExhausted = 8;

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
    if (Date.now() >= this.sendBeforeEpochMs) throw new Error("nothing is sent any more: the caller no longer waits for it");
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

/** The record of the call that is being made, for whoever carries its requests. */
export function currentTransmissions(): Transmissions | undefined {
  return calls.getStore();
}

/**
 * Whether `status` is the server's own word that it did not take the request. Server 1.31.2 answers RESOURCE_EXHAUSTED
 * before an Update enters the Run's registry, or once the Run has dropped it again: at once when it was too large
 * (`update/update.go` 301-312), or when the Run continues as new before it accepted it
 * (`service/history/api/updateworkflow/api.go` 74-190, `update/registry.go` 404-431, `update/abort_reason.go` 72-84). It
 * always gives its typed detail. A status without it, or with one that is not read, may be the connection's, as for a
 * stream reset with ENHANCE_YOUR_CALM (`@grpc/grpc-js` `subchannel-call.js`), or another server's. No other status that
 * the SDK repeats excludes that the request was taken.
 */
function isServerRefusal({ code, metadata }: Status): boolean {
  return code === resourceExhausted && saysExhausted(metadata.get("grpc-status-details-bin"));
}

/**
 * The SDK's default interceptor, which repeats a request, telling the call's record of each transmission it repeats. A
 * request of a call that has a time ends with it: it is not begun later, no repeat is waited for that would be, and gRPC
 * cancels the one that is not answered by then, which still waits for its connection perhaps.
 */
export const recordingRetries: Interceptor = (options, nextCall) => {
  const transmissions = calls.getStore();
  transmissions?.seen();
  transmissions?.requireTime();
  const end = transmissions?.sendBeforeEpochMs ?? Infinity;
  const defaults = defaultGrpcRetryOptions();
  let delayMs = 0;
  return makeGrpcRetryInterceptor({
    ...defaults,
    retryableDecider: (attempt, status) => {
      if (!defaults.retryableDecider(attempt, status)) return false;
      delayMs = defaults.delayFunction(attempt, status);
      return Date.now() + delayMs < end;
    },
    // Asked once for each transmission that is followed by another, right after the decision.
    delayFunction: (_attempt, status) => {
      if (!isServerRefusal(status)) transmissions?.unanswered();
      return delayMs;
    },
  })(end === Infinity ? options : { ...options, deadline: Math.min(Number(options.deadline ?? Infinity), end) }, nextCall);
};
