/**
 * What the connection knows of the transmissions of one call. SDK 1.27.0 sends a request whose answer was lost again by
 * itself (`grpc-retry.js`), out of the caller's sight, and the first transmission may still be on its way when a later one
 * is refused. So a refusal is the answer to the whole call only when no transmission before it went unanswered.
 *
 * The SDK calls an interceptor once per request, within the call that makes it, so the record of that call is taken from
 * the asynchronous context there; the repeats run in another one. The delays and the decision to repeat stay the SDK's.
 */
import { AsyncLocalStorage } from "node:async_hooks";

import { defaultGrpcRetryOptions, makeGrpcRetryInterceptor, type ConnectionOptions, type GrpcRetryOptions } from "@temporalio/client";

type Interceptor = NonNullable<ConnectionOptions["interceptors"]>[number];
type Status = Parameters<GrpcRetryOptions["delayFunction"]>[1];

/** The gRPC status RESOURCE_EXHAUSTED ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const resourceExhausted = 8;

const calls = new AsyncLocalStorage<Transmissions>();

/** The transmissions of one call, which runs in `run`. */
export class Transmissions {
  #seen = false;
  #unanswered = false;

  run<T>(call: () => Promise<T>): Promise<T> {
    return calls.run(this, call);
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
 * before an Update enters the Run's registry, or once the Run that continues as new has dropped it
 * (`service/history/api/updateworkflow/api.go` 74-190, `update/registry.go` 404-431, `update/abort_reason.go` 72-84), and
 * always with its typed detail. Without the detail the status may be the connection's, as for a stream reset with
 * ENHANCE_YOUR_CALM (`@grpc/grpc-js` `subchannel-call.js`). No other status that the SDK repeats excludes that the request
 * was taken.
 */
function isServerRefusal({ code, metadata }: Status): boolean {
  return code === resourceExhausted && metadata.get("grpc-status-details-bin").length > 0;
}

/** The SDK's default interceptor, which repeats a request, telling the call's record of each transmission it repeats. */
export const recordingRetries: Interceptor = (options, nextCall) => {
  const transmissions = calls.getStore();
  transmissions?.seen();
  const defaults = defaultGrpcRetryOptions();
  return makeGrpcRetryInterceptor({
    ...defaults,
    // Asked once for each transmission that is followed by another.
    delayFunction: (attempt, status) => {
      if (!isServerRefusal(status)) transmissions?.unanswered();
      return defaults.delayFunction(attempt, status);
    },
  })(options, nextCall);
};
