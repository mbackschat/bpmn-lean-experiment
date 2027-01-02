import type { PublicEffectIncidentId, PublicIncident } from "@bpmn-lean/platform-contracts";
import { answerOrSilence } from "@bpmn-lean/platform-recovery-runtime";

import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import type {
  BoundHeldStepRelease,
  BoundIncidentAction,
  CancelInstanceInteraction,
  IncidentActionRequest,
  IncidentObservationResult,
  IncidentOperationsGateway,
  OperateProcessRegistration,
} from "./incident-contracts.js";
import { boundIncident, sameJson, snapshotObservationResult } from "./incident-values.js";

/** An action on something the engine published: an incident or a held step. */
export type PublishedInteraction = Exclude<IncidentActionRequest, CancelInstanceInteraction>;

/** What such an action is about, as its binding keeps it. */
export type PublishedSubject = Pick<BoundIncidentAction, "incident" | "interaction"> | Pick<BoundHeldStepRelease, "interaction">;

/** The subject with the registered instance that hosts it. */
export type HostedSubject = Readonly<{ registration: OperateProcessRegistration; subject: PublishedSubject }>;

type PublishedOperations = Readonly<Pick<Extract<IncidentObservationResult, { status: "observed" }>, "incidents" | "heldSteps">>;

/**
 * The instance to look in first: the hosting one that a Cancel names, and else the one the step runs in, which hosts it
 * too unless another instance called it.
 */
export function namedInstanceId(interaction: PublishedInteraction): string {
  switch (interaction.kind) {
    case "cancelIncidentProcess":
      return interaction.processInstanceId;
    case "retryIncident":
      return interaction.incidentId.effectId.processInstanceId;
    case "releaseHeldStep":
      return interaction.heldStepId.occurrence.processInstanceId;
  }
}

/** The subject of `interaction` in what one instance publishes, `null` where it publishes no such action. */
export function subjectIn({ incidents, heldSteps }: PublishedOperations, interaction: PublishedInteraction): PublishedSubject | null {
  if (interaction.kind === "releaseHeldStep") {
    return heldSteps.some(({ id }) => sameJson(id, interaction.heldStepId)) ? { interaction } : null;
  }
  const published = incidents.find(({ interactions }) => interactions.some((candidate) => sameJson(candidate, interaction)));
  return published === undefined ? null : { incident: boundIncident(published.incident), interaction };
}

export function incidentIn(
  { incidents }: PublishedOperations,
  hostingInstance: PublicIncident["hostingInstance"],
  incidentId: PublicEffectIncidentId,
): PublicIncident | null {
  const published = incidents.find(({ incident }) => incidentIdsEqual(incident.id, incidentId));
  return published === undefined ? null : { hostingInstance, incident: published.incident, availableInteractions: published.interactions };
}

/**
 * Asks one instance alone, so that neither the number of instances nor another instance's silence stands in the way.
 * `null` says that it is over; an instance that gives no reading leaves unknown what it holds.
 */
export async function observedOperations(
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">,
  { locator, observation, instance: { processInstanceId } }: OperateProcessRegistration,
): Promise<PublishedOperations | null> {
  if (observation === "closed") return null;
  let observed: IncidentObservationResult | null;
  try {
    const answer = await answerOrSilence(async () => await gateway.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId }));
    observed = answer === null ? null : snapshotObservationResult(answer, processInstanceId);
  } catch (error: unknown) {
    throw new IncidentSnapshotUnavailableError(error);
  }
  switch (observed?.status) {
    case "observed":
      return observed;
    case "closed":
      return null;
    case "unreadable":
      throw new IncidentSnapshotUnavailableError(observed.cause);
    case undefined:
    case "unknown":
    case "unavailable":
      throw new IncidentSnapshotUnavailableError();
  }
}

export function incidentIdsEqual(
  left: PublicEffectIncidentId,
  right: PublicEffectIncidentId,
): boolean {
  return left.generation === right.generation &&
    left.effectId.processInstanceId === right.effectId.processInstanceId &&
    left.effectId.elementId === right.effectId.elementId &&
    left.effectId.activation === right.effectId.activation;
}
