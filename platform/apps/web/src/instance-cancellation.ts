import { ProcessStatus } from "@bpmn-lean/platform-contracts";
import type { IncidentActionResult, PublicCommittedExecution } from "@bpmn-lean/platform-contracts";

import { unknownIncidentActionMessage } from "./incident-action-operation.ts";
import type { IncidentActionOperation, IncidentActionRefusal } from "./incident-action-operation.ts";
import { IncidentOperationsApiError } from "./incident-operations-api.ts";
import { isLeft } from "./process-stop-label.ts";

export type InstanceCancellationNotice = Readonly<{
  message: string;
  tone: "success" | "status" | "error";
  /** Whether the same cancellation must be submitted again before anything else is. */
  resubmit: boolean;
  /**
   * What the answer says of the instance's end. `known`: it is over, or unknown to the platform for good, so a status read too early offers no second
   * cancellation. `open`: this cancellation may have ended it or still do so. `none`: this cancellation ends nothing.
   */
  end: "known" | "open" | "none";
}>;

/** Whether an instance can be cancelled by what was last read of it, which may be older than its end. */
export function isCancellable(current: PublicCommittedExecution): boolean {
  return current.state.status === ProcessStatus.Running && !isLeft(current);
}

/** Whether a cancellation has nothing left to end. What cannot be read (`null`) is not over, except once `released`: nobody follows it any more. */
export function isKnownOver(current: PublicCommittedExecution | null, notice: InstanceCancellationNotice | null, released: boolean): boolean {
  return released || notice?.end === "known" || (current !== null && !isCancellable(current));
}

export const pendingCancellation: InstanceCancellationNotice =
  { message: "Cancelling the instance…", tone: "status", resubmit: false, end: "none" };

/** Submits the retained cancellation of `operation` and tells what its answer proves; nothing is read of the instance. */
export async function submitCancellation(operation: Pick<IncidentActionOperation, "submit">): Promise<InstanceCancellationNotice> {
  let cancellation: IncidentActionResult | IncidentActionRefusal;
  try {
    cancellation = await operation.submit();
  } catch (cause: unknown) {
    // Only a repeat throws a conflict. The server answers so where it holds no such cancellation and the instance is over,
    // so this one can do nothing any more. Whether it ended the instance is left open, since its first request may have
    // been recorded between the server's two looks.
    if (cause instanceof IncidentOperationsApiError && cause.status === 409 && cause.code === "conflict") {
      return known("The instance is over.", "status", "known");
    }
    // The server looks for the stored cancellation before it looks for the instance, so it holds neither.
    if (cause instanceof IncidentOperationsApiError && cause.status === 404 && cause.code === "notFound") {
      return known("This platform no longer knows the instance or this cancellation, and sends nothing any more. The cancellation may have been sent before. Search for the instance again.", "error", "known");
    }
    if (cause instanceof IncidentOperationsApiError && cause.status === 503 && cause.code === "operatorNeeded") {
      return uncertain(`${cause.message} If the cancellation was recorded before, the platform goes on sending it only once it can read the event`);
    }
    const reason = cause instanceof IncidentOperationsApiError ? "The server answered without an outcome." : "No usable answer arrived.";
    return uncertain(`${reason} If the cancellation was recorded and nothing stands in its way, the platform goes on sending it by itself`);
  }
  switch (cancellation.state) {
    case "indeterminate":
      return uncertain("The cancellation is recorded, and if nothing stands in its way, the platform goes on sending it by itself, at the latest after its next start");
    case "committed":
      return known("The instance is cancelled.", "success", "known");
    case "outcomeUnknown":
      return known(unknownIncidentActionMessage(cancellation), "status", "open");
    case "refused":
      // The page or list the button stood on was older than the end of the instance, so this is an answer and no failure.
      if (cancellation.code === "conflict") return known("The instance is over.", "status", "known");
      return cancellation.code === "notFound"
        ? known("Nothing was cancelled: this platform does not know the instance. Its database may have been put back to an older state since this page was opened. Search for the instance again.", "error", "none")
        : known(`The cancellation was refused, and this submission sent nothing to the Process. ${refusalAdvice(cancellation)}`, "error", "none");
    case "rejected":
      return rejected(cancellation.engineResult);
  }
}

/**
 * What of `notice` still stands beside the status last read. That an end is not known yet is no news of an instance that has
 * one; whose cancellation ended it stays untold.
 */
export function noticeBeside(notice: InstanceCancellationNotice | null, current: PublicCommittedExecution | null): InstanceCancellationNotice | null {
  return notice?.resubmit === true && current !== null && !isCancellable(current) ? null : notice;
}

/**
 * In how many milliseconds the instance is read again after `rereads` such readings, because it is over or may be and
 * `current` does not show it; `null` when no end is awaited. A reading that failed (`current` is `null`) is no answer.
 */
export function awaitedEndRereadDelay(notice: InstanceCancellationNotice | null, current: PublicCommittedExecution | null, rereads: number): number | null {
  const awaited = notice !== null && notice.end !== "none" && (current === null || isCancellable(current));
  return awaited ? Math.min(1_000 * 2 ** rereads, 60_000) : null;
}

function known(message: string, tone: InstanceCancellationNotice["tone"], end: InstanceCancellationNotice["end"]): InstanceCancellationNotice {
  return { message, tone, resubmit: false, end };
}

function uncertain(sending: string): InstanceCancellationNotice {
  return {
    message: `It is not known yet whether the instance is cancelled. ${sending}, so the instance may still end later, also when it has been repaired by then. The cancellation cannot be withdrawn. Ask again to see how it stands: it never cancels twice.`,
    tone: "status",
    resubmit: true,
    end: "open",
  };
}

function refusalAdvice({ code, reason }: IncidentActionRefusal): string {
  switch (code) {
    case "forbidden":
      return "You may not cancel this instance. Ask someone who may operate it.";
    case "operatorNeeded":
      return `${reason} Cancel again once the platform can read the event.`;
    default:
      return "Reload the page before you cancel again.";
  }
}

function rejected(result: Extract<IncidentActionResult, { state: "rejected" }>["engineResult"]): InstanceCancellationNotice {
  switch (result.kind) {
    case "processClosed":
      return known(result.status === "cancelled"
        ? "The instance was already cancelled by another request."
        : `The instance had already ended: ${result.status}.`, "status", "known");
    case "processStopped":
      return known("The instance had already stopped.", "status", "known");
    case "tooManyOpenSteps":
      return known("Too many steps are open to end the instance at once. Nothing was changed. Complete some of them, then cancel again.", "error", "none");
    case "heldStepOver":
    case "semantic":
      return known("The engine refused to cancel the instance. Nothing was changed.", "error", "none");
  }
}
