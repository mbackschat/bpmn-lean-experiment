/**
 * Which failures of a request to Temporal waiting can end. Apart from `transmissions.ts`, because others read the types of this file through
 * `host.ts`, and those of the SDK's client, which that one names, compile only under the settings of this package.
 */
import { defaultGrpcRetryOptions, isGrpcServiceError } from "@temporalio/client";

import { SendingOverError } from "./send-limit.js";

/** The gRPC statuses CANCELLED and DEADLINE_EXCEEDED, which the connection gives by itself ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const endedByItself: readonly number[] = [1, 4];
/** And FAILED_PRECONDITION. */
const failedPrecondition = 9;

/**
 * Whether `error` says that Temporal gave no answer for now, so that the same request may get one later: its time was over, the SDK itself
 * sends such a request again, or the state of a Workflow or of the Namespace forbids it for now. Every other failure is one of the program, or
 * a refusal that waiting does not end, as of the credentials. A certificate that is refused ends the connection before any request and looks
 * like a server that is away.
 */
export function gaveNoAnswer(error: unknown): boolean {
  for (let at = error; at instanceof Error; at = at.cause) {
    if (at instanceof SendingOverError) return true;
    if (isGrpcServiceError(at)) return endedByItself.includes(at.code) || at.code === failedPrecondition || defaultGrpcRetryOptions().retryableDecider(0, at);
  }
  return false;
}
