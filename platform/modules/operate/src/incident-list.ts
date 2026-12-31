import { comparePublicIncidents, publicHeldSteps, publicUnreadInstances, publicUnsupportedEntries, publicUntakenSteps, publicWaitingSteps } from "@bpmn-lean/platform-contracts";
import type {
  HeldStep,
  LaterActionMark,
  PublicAgedReadings,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicProcessInstanceIdentity,
  PublicUnreadInstance,
  UnsupportedIncident,
  UntakenStepsReading,
  InstanceWaitingSteps,
} from "@bpmn-lean/platform-contracts";

/** What one open instance has for the list. `read` holds the instances as they were registered. */
export type ReadInstance = Readonly<{
  hostingInstance: PublicProcessInstanceIdentity;
  incidents: readonly PublicIncident[];
  unsupportedIncidents: readonly UnsupportedIncident[];
  heldSteps: readonly HeldStep[];
  untakenSteps: UntakenStepsReading | null;
  /** Absent where no due step waits for another of the instance to finish. */
  waitingSteps?: InstanceWaitingSteps;
}> & LaterActionMark;

export type IncidentListParts = Readonly<{
  read: readonly ReadInstance[];
  unread: readonly PublicUnreadInstance[];
  /** One time for each unreadable instance whose registration is damaged, too, so that nobody can say which it is. */
  unnamedSinceEpochMs?: readonly number[];
  /** How many instances have no registration any more, so that nothing is known of them. */
  lostRecords?: number;
  /** How many instances the list of open tasks has no registration of any more. */
  lostTaskRecords?: number;
  aged: PublicAgedReadings | null;
  /** Since when each instance of `read` has been asked itself, present where the list follows the changes that the engine reports. */
  everyInstanceAskedSinceEpochMs?: number;
  /** What a search could not look at everywhere. */
  unsearched?: Pick<PublicIncidentSnapshot, "lostStepNames" | "unsearchedBusinessKeys" | "unsearchedStepNames">;
}>;

type ListedStep = PublicIncident["incident"]["id"]["effectId"] | UnsupportedIncident | HeldStep["id"]["occurrence"];

/** Tells which steps of `read` match, by the very objects in it, whether each key that was needed could be read, and whether a name that was needed is missing for now or lost. */
export type IncidentSearch = (read: readonly ReadInstance[]) => Promise<Readonly<{
  isMatch(step: ListedStep): boolean;
  hasAllKeys: boolean;
  isMissingNames: boolean;
  hasLostNames: boolean;
}>>;

/**
 * The public list, of both storage modes. It shows `shownEntries` incidents and as many held steps, those of the instances
 * registered first, and counts the rest. As those shown are dealt with, the next ones follow, and what a new instance adds
 * takes the place of none that waits. The untaken steps are told by handler, in a bounded number of lines, and the waiting steps
 * by instance, those whose step was due first.
 */
export function currentIncidentList({ read, unread, unnamedSinceEpochMs, lostRecords = 0, lostTaskRecords = 0, aged, everyInstanceAskedSinceEpochMs, unsearched }: IncidentListParts, shownEntries: number): PublicIncidentSnapshot {
  const incidents = read.flatMap((instance) => instance.incidents.toSorted(comparePublicIncidents).map((incident) => ({ ...incident, ...markOf(instance) })));
  const unsupportedIncidents = publicUnsupportedEntries(read.flatMap(({ hostingInstance, unsupportedIncidents: entries }) =>
    entries.map((entry) => ({ hostingInstance, entry }))));
  const heldSteps = read.flatMap((instance) => instance.heldSteps.map((heldStep) => ({ hostingInstance: instance.hostingInstance, heldStep, ...markOf(instance) })));
  const shownHeldSteps = publicHeldSteps(heldSteps.slice(0, shownEntries));
  const untakenSteps = publicUntakenSteps(read.map((instance) => ({ hostingInstance: instance.hostingInstance, reading: instance.untakenSteps, ...markOf(instance) })));
  const waitingSteps = publicWaitingSteps(read.map((instance) => ({ hostingInstance: instance.hostingInstance, reading: instance.waitingSteps, ...markOf(instance) })));
  const missing = publicUnreadInstances(unread, unnamedSinceEpochMs);
  return {
    incidents: incidents.slice(0, shownEntries).toSorted(comparePublicIncidents),
    ...(incidents.length > shownEntries ? { omittedIncidents: incidents.length - shownEntries } : {}),
    ...(unsupportedIncidents === null ? {} : { unsupportedIncidents }),
    ...(shownHeldSteps === null ? {} : { heldSteps: shownHeldSteps }),
    ...(heldSteps.length > shownEntries ? { omittedHeldSteps: heldSteps.length - shownEntries } : {}),
    ...(untakenSteps === null ? {} : { untakenSteps }),
    ...(waitingSteps === null ? {} : { waitingSteps }),
    ...(missing === null ? {} : { unread: missing }),
    ...(lostRecords === 0 ? {} : { lostRecords }),
    ...(lostTaskRecords === 0 ? {} : { lostTaskRecords }),
    ...(aged === null ? {} : { aged }),
    ...(everyInstanceAskedSinceEpochMs === undefined ? {} : { everyInstanceAskedSinceEpochMs }),
    ...unsearched,
  };
}

/** The parts with only the incidents and held steps that match, among all there are, and everything else as it was. */
export async function searchedParts(parts: IncidentListParts, search: IncidentSearch | undefined): Promise<IncidentListParts> {
  if (search === undefined) return parts;
  const { isMatch, hasAllKeys, isMissingNames, hasLostNames } = await search(parts.read);
  return {
    ...parts,
    read: parts.read.map((instance) => ({
      ...instance,
      incidents: instance.incidents.filter(({ incident }) => isMatch(incident.id.effectId)),
      unsupportedIncidents: instance.unsupportedIncidents.filter(isMatch),
      heldSteps: instance.heldSteps.filter(({ id }) => isMatch(id.occurrence)),
    })),
    unsearched: { ...(hasAllKeys ? {} : { unsearchedBusinessKeys: true }), ...(isMissingNames ? { unsearchedStepNames: true } : {}), ...(hasLostNames ? { lostStepNames: true } : {}) },
  };
}

function markOf({ mayBeOver }: ReadInstance): LaterActionMark {
  return mayBeOver === undefined ? {} : { mayBeOver };
}
