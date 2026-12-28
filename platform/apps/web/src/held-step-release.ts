import { HeldStepReason, HeldStepReceived, isSameHold } from "@bpmn-lean/platform-contracts";
import type { IncidentActionResult, PublicHeldStep, PublicHeldStepId, PublicIncidentSnapshot } from "@bpmn-lean/platform-contracts";

import { unknownIncidentOutcomeText } from "./incident-action-operation.ts";
import type { IncidentActionOperation, IncidentActionRefusal } from "./incident-action-operation.ts";

export const releaseHeldStepLabel = "Allow one more attempt";

export const heldStepReasonText: Readonly<Record<HeldStepReason, string>> = {
  [HeldStepReason.AnswerRefused]: "The engine could not go on with the answer",
  [HeldStepReason.AnswerTooLarge]: "The answer was larger than the engine takes",
  [HeldStepReason.AnswerUnreadable]: "The engine could not read the answer",
  [HeldStepReason.LimitReached]: "Going on would have passed a limit of the engine",
  [HeldStepReason.ScriptLanguage]: "The engine does not run the language of the script",
  [HeldStepReason.StepFailed]: "The step could not be carried out",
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
    yield uncertainRelease(step, cause instanceof Error ? cause.message : null);
    return;
  }
  yield releaseNotice(release, held, release.state === "indeterminate" ? null : await readList());
}

function uncertainRelease(step: string, reason: string | null): HeldStepReleaseNotice {
  return {
    message: `It is not known yet whether one more attempt of step ${step} is allowed.${reason === null ? "" : ` ${reason}`} Submit it again: the same permission is never given twice.`,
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
      return uncertainRelease(step, null);
    case "committed":
      return told(`One more attempt of step ${step} is allowed. If the engine cannot use that one either, the step is held again.`, "success");
    case "outcomeUnknown":
      return told(`The outcome of action ${release.actionId}, one more attempt of step ${step}, is unknown. ${unknownIncidentOutcomeText} ${standing(held, snapshot)}`, "status");
    case "refused":
      return told(`One more attempt was refused, and this submission sent nothing to the Process. ${release.reason} ${standing(held, snapshot)}`, "error");
    case "rejected":
      return told(rejectedReleaseText(step, release.engineResult, standing(held, snapshot)), "error");
  }
}

function rejectedReleaseText(step: string, result: Extract<AnsweredRelease, { state: "rejected" }>["engineResult"], stands: string): string {
  switch (result.kind) {
    case "heldStepOver":
      return `Step ${step} was not held any more as it was shown, so nothing was allowed. ${stands}`;
    case "processClosed":
      return `The root Process is ${result.status}, so nothing was allowed.`;
    case "semantic":
      return `The engine refused one more attempt of step ${step}. ${stands}`;
  }
}

/** A hold that no list shows any more was released or its step went on; that a list does not know it says neither. */
function standing({ hostingInstance, heldStep: { id } }: PublicHeldStep, snapshot: PublicIncidentSnapshot | null): string {
  if (snapshot === null) return "The held steps could not be read again, so look at them before you allow another attempt.";
  if (isHeld(id, snapshot)) return "The step is still held in the same way, so you can allow one more attempt.";
  const { unread } = snapshot;
  const missing = unread !== undefined && (unread.instances?.some((instance) =>
    instance.hostingInstance.processInstanceId === hostingInstance.processInstanceId) ?? true);
  return missing
    ? "Its Process instance could not be read, so whether the step is still held is not known."
    : "The step is not held in that way any more: the attempt was allowed, or the step went on or ended. If it was held again, the list shows it as a new entry.";
}

function isHeld(id: PublicHeldStepId, snapshot: PublicIncidentSnapshot): boolean {
  return (snapshot.heldSteps ?? []).some(({ heldStep }) => isSameHold(heldStep.id, id));
}
