import { HeldStepReason, HeldStepReceived, isSameHold, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { IncidentActionResult, PublicHeldStep, PublicHeldStepId, PublicIncidentSnapshot } from "@bpmn-lean/platform-contracts";

import { failureSentence } from "./failure-sentence.ts";
import { openIncidentActionText, unknownIncidentOutcomeText } from "./incident-action-operation.ts";
import type { IncidentActionOperation, IncidentActionRefusal } from "./incident-action-operation.ts";
import { scriptEndText, tooMuchForScriptText } from "./script-end-texts.ts";

export const releaseHeldStepLabel = "Allow one more attempt";

export const heldStepReasonText: Readonly<Record<HeldStepReason, string>> = {
  ...scriptEndText,
  [HeldStepReason.AnswerRefused]: "The engine could not go on with the answer",
  [HeldStepReason.AnswerTooLarge]: "The answer was larger than the engine takes",
  [HeldStepReason.AnswerUnreadable]: "The engine could not read the answer",
  [HeldStepReason.KeyUnusable]: "After this step the instance would wait for a Message that finds it by a value, such as an order number, and that value is missing, empty or no text. If this step itself brings the value, have its handler corrected and then allow one more attempt. If another open task of the instance sets it, complete that task first and then allow one more attempt. No page of the platform sets the value. So only if neither can bring it, cancel the Process instance under Operations, Process instances, and let the model set the value before the Process waits.",
  [HeldStepReason.LimitReached]: "Going on would have passed a limit of the engine",
  [HeldStepReason.StepFailed]: "The step could not be carried out",
  [HeldStepReason.TooMuchForScript]: `The step ${tooMuchForScriptText}`,
  [HeldStepReason.Unknown]: "The engine does not know why",
};

export const heldStepReceivedText: Readonly<Record<HeldStepReceived, string>> = {
  [HeldStepReceived.Answer]: "An answer. It was not kept",
  [HeldStepReceived.Failure]: "The report of a failure. It was not kept",
  [HeldStepReceived.None]: "Nothing",
  [HeldStepReceived.Unknown]: "Not known",
};

export type HeldStepReleaseNotice = Readonly<{
  message: string;
  /** `success` exactly when the permission was given, so that the hold of a list read too early offers no second one. */
  tone: "success" | "status" | "error";
  /** Whether the same release must be submitted again before anything else is. */
  resubmit: boolean;
}>;

type AnsweredRelease = IncidentActionResult | IncidentActionRefusal;

/** What is told while the retained release of `operation` is submitted, and when it ended or its end stayed uncertain. */
export async function* releaseNotices(
  operation: Pick<IncidentActionOperation, "submit">,
  held: PublicHeldStep,
  readList: () => Promise<PublicIncidentSnapshot | null>,
): AsyncGenerator<HeldStepReleaseNotice, void, void> {
  const step = held.heldStep.id.occurrence.elementId;
  yield { message: `Allowing one more attempt of step ${step}…`, tone: "status", resubmit: false };
  let release: AnsweredRelease;
  try {
    release = await operation.submit();
  } catch (cause: unknown) {
    yield uncertainRelease(step, `${failureSentence(cause)} Submit it again:`);
    return;
  }
  yield releaseNotice(release, held, release.state === "indeterminate" ? null : await readList());
}

function uncertainRelease(step: string, more: string): HeldStepReleaseNotice {
  return {
    message: `It is not known yet whether one more attempt of step ${step} is allowed. ${more} the same permission is never given twice.`,
    tone: "status",
    resubmit: true,
  };
}

/** Tells what an answered release did, by the list as it was read after its end, or `null` when none was read. */
function releaseNotice(
  release: AnsweredRelease,
  held: PublicHeldStep,
  snapshot: PublicIncidentSnapshot | null,
): HeldStepReleaseNotice {
  const step = held.heldStep.id.occurrence.elementId;
  const told = (message: string, tone: HeldStepReleaseNotice["tone"]): HeldStepReleaseNotice => ({ message, tone, resubmit: false });
  switch (release.state) {
    case "indeterminate":
      return uncertainRelease(step, `${openIncidentActionText("releaseHeldStep")} Submit it again to ask how it stands;`);
    case "committed":
      return told(`One more attempt of step ${step} is allowed. If the engine cannot use that one either, the step is held again.`, "success");
    case "outcomeUnknown":
      return told(`The outcome of action ${release.actionId}, one more attempt of step ${step}, is unknown. ${unknownIncidentOutcomeText("releaseHeldStep")} ${standing(held, snapshot)}`, "status");
    case "refused":
      return told(`One more attempt was refused, and this submission sent nothing to the Process. ${release.reason} ${standing(held, snapshot)}`, "error");
    case "rejected":
      return told(rejectedReleaseText(held, release.engineResult, snapshot), "error");
  }
}

function rejectedReleaseText(
  held: PublicHeldStep,
  result: Extract<AnsweredRelease, { state: "rejected" }>["engineResult"],
  snapshot: PublicIncidentSnapshot | null,
): string {
  const step = held.heldStep.id.occurrence.elementId;
  switch (result.kind) {
    case "heldStepOver":
      return `Step ${step} is not held in that way any more: an attempt was allowed, or the step went on or ended. ${afterOver(held, snapshot)}`;
    case "processClosed":
      return `The root Process is ${result.status}, so no attempt can follow.`;
    case "processStopped":
      return "The root Process has stopped, so no attempt can follow.";
    case "semantic":
    case "tooManyOpenSteps":
      return `The engine refused one more attempt of step ${step}.`;
  }
}

/** No hold comes back under its number, so a list that still shows one the engine says is over was read before that answer. */
function afterOver({ heldStep: { id } }: PublicHeldStep, snapshot: PublicIncidentSnapshot | null): string {
  if (snapshot === null) return "The held steps could not be read again.";
  const again = snapshot.omittedHeldSteps === undefined
    ? "If the step is held again, it appears in the list as a new entry."
    : "If the step is held again, that is a new entry, which may not appear at once, since the list does not show every held step.";
  return isHeld(id, snapshot) ? `The list still shows it and is older than this answer. ${again}` : again;
}

/**
 * A hold that is in no list any more was released or its step went on; that a list does not know it, or shows only some of the holds,
 * says neither. One that still shows it proves nothing, since a server may answer from a stored list that is older than the action.
 */
function standing({ hostingInstance, heldStep: { id } }: PublicHeldStep, snapshot: PublicIncidentSnapshot | null): string {
  if (snapshot === null) return "The held steps could not be read again, so look at them before you allow another attempt.";
  if (isHeld(id, snapshot)) return "The list still shows this hold and may be older than this action. If it stays there, you can allow one more attempt.";
  const { unread, lostRecords, omittedHeldSteps } = snapshot;
  if (unread?.instances?.some((instance) => instance.hostingInstance.processInstanceId === hostingInstance.processInstanceId)) {
    return "Its Process instance could not be read, so whether the step is still held is not known.";
  }
  // A completed task ends no hold, so what was read of such an instance still tells about its holds.
  const causes = (unread?.causes ?? []).filter(({ cause }) => cause !== UnreadCause.TaskCompleted);
  const isAllTold = lostRecords === undefined && (causes.length === 0 ||
    unread?.instances !== undefined && unread.omittedInstances === undefined && unread.unnamed === undefined &&
    causes.every(({ cause }) => cause !== UnreadCause.NotReadYet));
  if (!isAllTold) return "Its Process instance is perhaps one of those that this list lacks, so whether the step is still held is not known.";
  return omittedHeldSteps !== undefined
    ? "The list does not show every held step, and not this one, so whether it is still held is not known."
    : "The step is not held in that way any more: the attempt was allowed, or the step went on or ended. If it was held again, the list shows it as a new entry.";
}

function isHeld(id: PublicHeldStepId, snapshot: PublicIncidentSnapshot): boolean {
  return (snapshot.heldSteps ?? []).some(({ heldStep }) => isSameHold(heldStep.id, id));
}
