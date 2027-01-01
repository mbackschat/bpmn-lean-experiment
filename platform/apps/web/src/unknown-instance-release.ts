import type { InstanceReleaseRefusal, InstanceReleaseRequest, PublicUnknownInstance, UnknownInstanceChange } from "@bpmn-lean/platform-contracts";

import { IncidentOperationsApiError } from "./incident-operations-api.ts";
import type { IncidentOperationsApi } from "./incident-operations-api.ts";
import { NotAdmittedError } from "./page-person.ts";

export type InstanceReleaseNotice = Readonly<{
  message: string;
  tone: "success" | "status" | "error";
  /** Whether nobody knows if the release took place, so that the same one must be sent again before another is. */
  resubmit: boolean;
}>;

/** Sends the release and tells what its answer proves. `repeated` says that an earlier sending of it had no answer and may still take place. */
export async function submitInstanceRelease(
  api: Pick<IncidentOperationsApi, "releaseInstances">, releaseId: string, request: InstanceReleaseRequest, repeated: boolean,
): Promise<InstanceReleaseNotice> {
  try {
    const answer = await api.releaseInstances(releaseId, request);
    if ("refused" in answer) return nothingReleased(refusalText(answer.refused));
    return { message: `${instances(answer.released)} released at ${moment(answer.recordedAt)}.`, tone: "success", resubmit: false };
  } catch (cause: unknown) {
    if (cause instanceof NotAdmittedError && !repeated) return nothingReleased(cause.message);
    if (cause instanceof IncidentOperationsApiError && !repeated) {
      if (cause.status === 403) return nothingReleased("You may not release instances. Ask someone who may operate them.");
      if (cause.status >= 400 && cause.status < 500) return nothingReleased("The server refused the request. Reload the page before you try again.");
      if (cause.code === "engineUnanswered") return nothingReleased("Temporal did not answer for every instance. Try again in a moment.");
    }
    return {
      message: "It is not known whether the instances were released. Ask again to see how it stands: the same instances are never released twice.",
      tone: "status", resubmit: true,
    };
  }
}

/** The request for those of `listed` that the operator left in, with what an older state of Temporal asks to confirm. */
export function releaseOf(listed: readonly PublicUnknownInstance[], older: boolean): InstanceReleaseRequest {
  const processInstanceIds = listed.map(({ instance }) => instance.processInstanceId);
  return older ? { processInstanceIds, temporalPutBack: true } : { processInstanceIds };
}

function nothingReleased(why: string): InstanceReleaseNotice {
  return { message: `Nothing was released. ${why}`, tone: "error", resubmit: false };
}

function refusalText(refused: InstanceReleaseRefusal): string {
  switch (refused.reason) {
    case "populationNotConfirmed":
      return "Temporal does not show the engine of this environment at the moment. The section about that engine tells what to check.";
    case "temporalStateOlder":
      return `Since ${moment(refused.olderSince)} Temporal shows an older state of the engine. The page has been read again: check the list, and confirm then that Temporal was put back on purpose.`;
    case "unknownInstancesChanged": {
      const changed = new Map<UnknownInstanceChange, string[]>();
      for (const { why, processInstanceId } of refused.changed) changed.set(why, [...changed.get(why) ?? [], processInstanceId]);
      const told = [...changed].map(([why, ids]) => changeText(why, ids)).reduce((all, next) => `${all} ${next}`);
      return `${told} The list has been read again: please check it.`;
    }
  }
}

/** How many instances one sentence names by their IDs. */
const maximumNamed = 3;

function changeText(why: UnknownInstanceChange, ids: readonly string[]): string {
  const count = ids.length;
  const [of, is] = [`${count.toLocaleString("en")} of these instances`, count === 1 ? "is" : "are"];
  switch (why) {
    case "known":
      return `Temporal knows ${of} again.`;
    case "ended":
      return `The end of ${of} is known by now.`;
    case "released":
      return `Somebody released ${of} already.`;
    case "tooRecent":
      return `${of} ${is} not missing for an hour yet.`;
    case "unrecorded":
      return `The platform has no record of ${of}.`;
    // Named here, since the list no longer shows them.
    case "unreadable": {
      const named = new Intl.ListFormat("en").format([...ids.slice(0, maximumNamed), ...count > maximumNamed ? [`${(count - maximumNamed).toLocaleString("en")} more`] : []]);
      return `What the platform stored of the Process ${count === 1 ? "instance" : "instances"} ${named} cannot be read, so ${count === 1 ? "it" : "they"} cannot be released.`;
    }
  }
}

function instances(count: number): string {
  return count === 1 ? "1 Process instance" : `${count.toLocaleString("en")} Process instances`;
}

function moment(at: string): string {
  return new Date(at).toLocaleString();
}
