import { ProcessStatus } from "@bpmn-lean/platform-contracts";
import type { CurrentCommittedExecution, IncidentActionResult } from "@bpmn-lean/platform-contracts";

import { unknownIncidentActionMessage } from "./incident-action-operation.ts";
import type { IncidentActionOperation, IncidentActionRefusal } from "./incident-action-operation.ts";
import { IncidentOperationsApiError } from "./incident-operations-api.ts";

export type InstanceCancellationNotice = Readonly<{
  message: string;
  tone: "success" | "status" | "error";
  /** Whether the same cancellation must be submitted again before anything else is. */
  resubmit: boolean;
  /** Whether the instance is known to have ended, so that a status read too early offers no second cancellation. */
  over: boolean;
}>;

/** Whether an instance can be cancelled by what was last read of it, which may be older than its end. */
export function isCancellable({ state: { status }, stopped }: CurrentCommittedExecution): boolean {
  return status === ProcessStatus.Running && stopped === undefined;
}

export const pendingCancellation: InstanceCancellationNotice =
  { message: "Cancelling the instance…", tone: "status", resubmit: false, over: false };

/** Submits the retained cancellation of `operation` and tells what its answer proves; nothing is read of the instance. */
export async function submitCancellation(operation: Pick<IncidentActionOperation, "submit">): Promise<InstanceCancellationNotice> {
  let cancellation: IncidentActionResult | IncidentActionRefusal;
  try {
    cancellation = await operation.submit();
  } catch (cause: unknown) {
    const reason = cause instanceof IncidentOperationsApiError ? "The server answered without an outcome." : "No usable answer arrived.";
    return uncertain(`${reason} If the cancellation was recorded, the platform goes on sending it by itself`);
  }
  switch (cancellation.state) {
    case "indeterminate":
      return uncertain("The cancellation is recorded, and the platform goes on sending it by itself, at the latest after its next start");
    case "committed":
      return known("The instance is cancelled.", "success", true);
    case "outcomeUnknown":
      return known(unknownIncidentActionMessage(cancellation), "status", false);
    case "refused":
      // The page or list the button stood on was older than the end of the instance, so this is an answer and no failure.
      return cancellation.code === "conflict"
        ? known("The instance had already ended.", "status", true)
        : known(`The cancellation was refused, and this submission sent nothing to the Process. ${refusalAdvice(cancellation.code)}`, "error", false);
    case "rejected":
      return rejected(cancellation.engineResult);
  }
}

/**
 * What of `notice` still stands beside the status last read. That an end is not known yet is no news of an instance that has
 * one; whose cancellation ended it stays untold.
 */
export function noticeBeside(notice: InstanceCancellationNotice | null, current: CurrentCommittedExecution | null): InstanceCancellationNotice | null {
  return notice?.resubmit === true && current !== null && !isCancellable(current) ? null : notice;
}

/**
 * In how many milliseconds the instance is read again, because it is known to be over and `current` still shows it as
 * running, after `rereads` such readings; `null` when the two agree.
 */
export function behindRereadDelay(notice: InstanceCancellationNotice | null, current: CurrentCommittedExecution | null, rereads: number): number | null {
  return notice?.over === true && current !== null && isCancellable(current) ? Math.min(1_000 * 2 ** rereads, 60_000) : null;
}

function known(message: string, tone: InstanceCancellationNotice["tone"], over: boolean): InstanceCancellationNotice {
  return { message, tone, resubmit: false, over };
}

function uncertain(sending: string): InstanceCancellationNotice {
  return {
    message: `It is not known yet whether the instance is cancelled. ${sending}, so the instance may still end later, also when it has been repaired by then. The cancellation cannot be withdrawn. Ask again to see how it stands: it never cancels twice.`,
    tone: "status",
    resubmit: true,
    over: false,
  };
}

function refusalAdvice(code: IncidentActionRefusal["code"]): string {
  return code === "forbidden"
    ? "You may not cancel this instance. Ask someone who may operate it."
    : "Reload the page before you cancel again.";
}

function rejected(result: Extract<IncidentActionResult, { state: "rejected" }>["engineResult"]): InstanceCancellationNotice {
  switch (result.kind) {
    case "processClosed":
      return known(result.status === "cancelled"
        ? "The instance was already cancelled by another request."
        : `The instance had already ended: ${result.status}.`, "status", true);
    case "processStopped":
      return known("The instance had already stopped.", "status", true);
    case "tooManyOpenSteps":
      return known("Too many steps are open to end the instance at once. Nothing was changed. Complete some of them, then cancel again.", "error", false);
    case "heldStepOver":
    case "semantic":
      return known("The engine refused to cancel the instance. Nothing was changed.", "error", false);
  }
}
