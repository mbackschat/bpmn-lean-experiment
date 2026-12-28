import { ProcessStatus } from "@bpmn-lean/platform-contracts";
import type { CurrentCommittedExecution, IncidentActionResult } from "@bpmn-lean/platform-contracts";

import { unknownIncidentActionMessage } from "./incident-action-operation.ts";
import type { IncidentActionOperation, IncidentActionRefusal } from "./incident-action-operation.ts";
import { currentStatus } from "./process-stop-label.ts";

export type InstanceCancellationNotice = Readonly<{
  message: string;
  tone: "success" | "status" | "error";
  /** Whether the same cancellation must be submitted again before anything else is. */
  resubmit: boolean;
  /** Whether the instance is known to have ended, so that a status read too early offers no second cancellation. */
  over: boolean;
}>;

type AnsweredCancellation = IncidentActionResult | IncidentActionRefusal;

/** Whether an instance can be cancelled by what was last read of it, which may be older than its end. */
export function isCancellable({ state: { status }, stopped }: CurrentCommittedExecution): boolean {
  return status === ProcessStatus.Running && stopped === undefined;
}

/** What is told while the retained cancellation of `operation` is submitted, and when it ended or its end stayed uncertain. */
export async function* cancellationNotices(
  operation: Pick<IncidentActionOperation, "submit">,
  readCurrent: () => Promise<CurrentCommittedExecution | null>,
): AsyncGenerator<InstanceCancellationNotice, void, void> {
  yield { message: "Cancelling the instance…", tone: "status", resubmit: false, over: false };
  let cancellation: AnsweredCancellation;
  try {
    cancellation = await operation.submit();
  } catch (cause: unknown) {
    yield uncertainCancellation(cause instanceof Error ? cause.message : null);
    return;
  }
  yield cancellationNotice(cancellation, cancellation.state === "indeterminate" ? null : await readCurrent());
}

function uncertainCancellation(reason: string | null): InstanceCancellationNotice {
  return {
    message: `It is not known yet whether the instance is cancelled.${reason === null ? "" : ` ${reason}`} Submit it again: it is never cancelled twice.`,
    tone: "status",
    resubmit: true,
    over: false,
  };
}

/** Tells what an answered cancellation did, by the instance as it was read after its end, or `null` when none was read. */
function cancellationNotice(cancellation: AnsweredCancellation, current: CurrentCommittedExecution | null): InstanceCancellationNotice {
  const told = (message: string, tone: InstanceCancellationNotice["tone"], over: boolean): InstanceCancellationNotice =>
    ({ message, tone, resubmit: false, over });
  switch (cancellation.state) {
    case "indeterminate":
      return uncertainCancellation(null);
    case "committed":
      return told("The instance is cancelled.", "success", true);
    case "outcomeUnknown":
      return told(`${unknownIncidentActionMessage(cancellation)} ${nowText(current)}`, "status", false);
    case "refused":
      // The page or list the button stood on was older than the end of the instance, so this is an answer and no failure.
      return cancellation.code === "conflict"
        ? told(alreadyEndedText(current === null || isCancellable(current) ? null : currentStatus(current)), "status", true)
        : told(`The cancellation was refused, and this submission sent nothing to the Process. ${cancellation.reason}`, "error", false);
    case "rejected":
      return rejectedNotice(cancellation.engineResult, told);
  }
}

function rejectedNotice(
  result: Extract<AnsweredCancellation, { state: "rejected" }>["engineResult"],
  told: (message: string, tone: InstanceCancellationNotice["tone"], over: boolean) => InstanceCancellationNotice,
): InstanceCancellationNotice {
  switch (result.kind) {
    case "processClosed":
      return result.status === "cancelled"
        ? told("The instance was already cancelled by another request.", "status", true)
        : told(alreadyEndedText(result.status), "status", true);
    case "tooManyOpenSteps":
      return told("Too many steps are open to end the instance at once. Nothing was changed. Complete some of them, then cancel again.", "error", false);
    case "heldStepOver":
    case "semantic":
      return told("The engine refused to cancel the instance. Nothing was changed.", "error", false);
  }
}

function alreadyEndedText(status: string | null): string {
  return status === null ? "The instance had already ended." : `The instance had already ended: ${status}.`;
}

function nowText(current: CurrentCommittedExecution | null): string {
  return current === null ? "Its status could not be read again." : `It is now ${currentStatus(current)}.`;
}
