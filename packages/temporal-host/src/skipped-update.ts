/**
 * An Update that a Worker's SDK skipped (TD-012 of docs/TEMPORAL-DEFECTS-LEDGER.md). Core of SDK 1.27.0 can complete a Workflow
 * Task without having read an Update that came with it, and forgets it with the next one. Server 1.31.2 then ends the Update
 * with a failure of its own that says so (`rejectUnprocessedUpdates`): its Run never saw it, no Event tells of it, and the
 * same Update ID begins it anew. So it is no word on the request, which is sent again unchanged.
 *
 * An Activity needs none of this: the server reads whether it may be repeated from the outermost failure, and this one is
 * a cause within an ordinary error, so its next attempt sends the same Update. Only one without a next attempt resends itself.
 *
 * What makes a second taking harmless is the request's own name, by which its receiver knows a repeat, and the Update ID only
 * beside it: an input to an instance or a population command has one of its content. A registration (`deploymentRequestId`), a
 * timer's order (`revision`), a wake (`EmitWake`) and the records of a key shard have none, so each sending is a new Update.
 */
import { ApplicationFailure, WorkflowUpdateFailedError } from "@temporalio/client";

import { sendLimitEpochMs } from "./send-limit.js";

/** The type the server gives that failure (Server 1.31.2, `service/history/workflow/update/errors_failures.go`). No Workflow here raises one of this name. */
const skippedType = "UnprocessedUpdate";

/** The pauses, in milliseconds, before a skipped Update is sent again: the Task after the one that skipped it reads it. */
const pausesMs: readonly number[] = [100, 400, 1_600];

export function updateSkipped(error: unknown): boolean {
  return error instanceof WorkflowUpdateFailedError && error.cause instanceof ApplicationFailure && error.cause.type === skippedType;
}

/**
 * What `send`, which sends one Update and waits for its outcome, comes to: a skipped one is sent again, few times,
 * and not where the time of the call (`sendBeforeEpochMs`) or of the work it belongs to is over by then. The failure of the last
 * sending is thrown as it is, `updateSkipped` still, since only the caller knows what an earlier sending may have done.
 */
export async function resendingSkipped<T>(send: () => Promise<T>, sendBeforeEpochMs = Infinity): Promise<T> {
  const end = Math.min(sendBeforeEpochMs, sendLimitEpochMs());
  for (const pauseMs of pausesMs) {
    try {
      return await send();
    } catch (error) {
      if (!updateSkipped(error) || Date.now() + pauseMs >= end) throw error;
    }
    await new Promise((resolve) => { setTimeout(resolve, pauseMs); });
  }
  return await send();
}
