import { comparePublicIncidents, publicHeldSteps, publicUnreadInstances, publicUnsupportedEntries, publicUntakenSteps } from "@bpmn-lean/platform-contracts";
import type {
  HeldStep,
  PublicAgedReadings,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicProcessInstanceIdentity,
  PublicUnreadInstance,
  UnsupportedIncident,
  UntakenStepsReading,
} from "@bpmn-lean/platform-contracts";

/** What one open instance has for the list. */
export type ReadInstance = Readonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  incidents: readonly PublicIncident[];
  unsupportedIncidents: readonly UnsupportedIncident[];
  heldSteps: readonly HeldStep[];
  untakenSteps: UntakenStepsReading | null;
}>;

export type IncidentListParts = Readonly<{
  read: readonly ReadInstance[];
  unread: readonly PublicUnreadInstance[];
  /** One time for each unreadable instance whose registration is damaged, too, so that nobody can say which it is. */
  unnamedSinceEpochMs?: readonly number[];
  aged: PublicAgedReadings | null;
}>;

/**
 * The public list, of both storage modes. It shows the first `shownEntries` incidents and as many held steps, and counts the
 * rest: as those shown are dealt with, the next ones follow. The untaken steps are told by handler, in a bounded number of lines.
 */
export function currentIncidentList({ read, unread, unnamedSinceEpochMs, aged }: IncidentListParts, shownEntries: number): PublicIncidentSnapshot {
  const incidents = read.flatMap((instance) => instance.incidents).toSorted(comparePublicIncidents);
  const unsupportedIncidents = publicUnsupportedEntries(read.flatMap(({ hostingInstance, unsupportedIncidents: entries }) =>
    entries.map((entry) => ({ hostingInstance, entry }))));
  const heldSteps = publicHeldSteps(read.flatMap(({ hostingInstance, heldSteps: held }) => held.map((heldStep) => ({ hostingInstance, heldStep }))));
  const [firstHeldStep, ...otherHeldSteps] = heldSteps ?? [];
  const untakenSteps = publicUntakenSteps(read.map(({ hostingInstance, untakenSteps: reading }) => ({ hostingInstance, reading })));
  const missing = publicUnreadInstances(unread, unnamedSinceEpochMs);
  return {
    incidents: incidents.slice(0, shownEntries),
    ...(incidents.length > shownEntries ? { omittedIncidents: incidents.length - shownEntries } : {}),
    ...(unsupportedIncidents === null ? {} : { unsupportedIncidents }),
    ...(firstHeldStep === undefined ? {} : { heldSteps: [firstHeldStep, ...otherHeldSteps.slice(0, shownEntries - 1)] }),
    ...(otherHeldSteps.length >= shownEntries ? { omittedHeldSteps: otherHeldSteps.length + 1 - shownEntries } : {}),
    ...(untakenSteps === null ? {} : { untakenSteps }),
    ...(missing === null ? {} : { unread: missing }),
    ...(aged === null ? {} : { aged }),
  };
}
