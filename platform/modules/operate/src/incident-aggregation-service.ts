import {
  comparePublicIncidents,
  currentListCeilings,
  DiagnosedFailure,
  FailureDiagnosis,
  publicHeldSteps,
  publicUnreadInstances,
  publicUnsupportedEntries,
  publicUntakenSteps,
} from "@bpmn-lean/platform-contracts";
import type { PublicEffectIncidentId, PublicHeldStep, PublicIncident, PublicUnsupportedIncident } from "@bpmn-lean/platform-contracts";
import { OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  CurrentIncident,
  IncidentObservationResult,
  IncidentOperationsGateway,
  IncidentSnapshot,
  OperateProcessRegistration,
} from "./incident-contracts.js";
import { IncidentSnapshotUnavailableError, OperateIncidentIntegrityError } from "./incident-contracts.js";
import type { ProcessInstanceRepository } from "./contracts.js";
import { incidentIdsEqual, incidentIn, namedInstanceId, observedOperations, subjectIn } from "./incident-subjects.js";
import type { HostedSubject, PublishedInteraction } from "./incident-subjects.js";
import {
  requirePositiveSafeInteger,
  snapshotObservationResult,
} from "./incident-values.js";

export type IncidentAggregationServiceOptions = Readonly<{
  repository: ProcessInstanceRepository;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  maxRegistrations?: number;
  maxIncidents?: number;
  /** Whether the engine has instances that Product 2 has not taken up, so that no list and no registration tells of them. */
  hasUnrecordedInstances(): Promise<boolean>;
  /** Told once when an instance begins to be missing from the list by a failure, because the list itself goes on. */
  reportUnread(failure: DiagnosedFailure): void;
}>;

function unreadableIncidents({ instance: { processInstanceId } }: OperateProcessRegistration, cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(FailureDiagnosis.IncidentsUnreadable, { processInstanceId, cause });
}

/** Freshly projects one current snapshot over every nonclosed registration, and tells which of them it could not read. */
export class IncidentAggregationService {
  readonly #repository: Pick<ProcessInstanceRepository, "getRegistration">;
  readonly #gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  readonly #open: OpenRegistrations<OperateProcessRegistration, IncidentObservationResult>;
  readonly #maxIncidents: number;
  readonly #hasUnrecordedInstances: () => Promise<boolean>;

  constructor(options: IncidentAggregationServiceOptions) {
    this.#repository = options.repository;
    this.#gateway = options.gateway;
    this.#hasUnrecordedInstances = options.hasUnrecordedInstances;
    this.#open = new OpenRegistrations<OperateProcessRegistration, IncidentObservationResult>({
      limit: requirePositiveSafeInteger(options.maxRegistrations ?? currentListCeilings.openInstances, "maxRegistrations"),
      key: ({ instance }) => instance.processInstanceId,
      list: async (count, after) => await options.repository.listNonclosed(count, after),
      observe: async (registration) => await this.#observe(registration),
      record: async ({ instance }, observation) => await options.repository.recordObservation(instance.processInstanceId, observation),
      reportFailure: (registration, cause) => options.reportUnread(unreadableIncidents(registration, cause)),
    });
    this.#maxIncidents = requirePositiveSafeInteger(
      options.maxIncidents ?? currentListCeilings.entries,
      "maxIncidents",
    );
  }

  async #observe({ locator, instance: { processInstanceId } }: OperateProcessRegistration): Promise<IncidentObservationResult> {
    const observed = await this.#gateway.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId });
    try {
      return snapshotObservationResult(observed, processInstanceId);
    } catch (cause) {
      return { status: "unreadable", cause };
    }
  }

  async currentSnapshot(): Promise<IncidentSnapshot> {
    const read = await this.#open.read();
    if (!read.complete) {
      throw new IncidentSnapshotUnavailableError(
        read.failure && unreadableIncidents(read.failure.registration, read.failure.cause),
        read.exceededLimit === undefined ? null : { counted: "openInstances", limit: read.exceededLimit },
      );
    }
    const incidents: CurrentIncident[] = [];
    const unsupported: PublicUnsupportedIncident[] = [];
    const held: PublicHeldStep[] = [];
    for (const { registration: { instance }, observed } of read.readings) {
      for (const { incident, interactions } of observed.incidents) {
        incidents.push({
          hostingInstance: structuredClone(instance),
          incident: structuredClone(incident),
          availableInteractions: structuredClone(interactions),
        });
      }
      for (const entry of observed.unsupportedIncidents) unsupported.push({ hostingInstance: structuredClone(instance), entry });
      for (const heldStep of observed.heldSteps) held.push({ hostingInstance: structuredClone(instance), heldStep });
    }
    if (incidents.length + unsupported.length + held.length > this.#maxIncidents) {
      throw new IncidentSnapshotUnavailableError(undefined, { counted: "entries", limit: this.#maxIncidents });
    }
    incidents.sort(comparePublicIncidents);
    const unsupportedIncidents = publicUnsupportedEntries(unsupported);
    const heldSteps = publicHeldSteps(held);
    // Not counted against the ceiling: they are told by handler, in a bounded number of lines.
    const untakenSteps = publicUntakenSteps(read.readings.map(({ registration: { instance }, observed }) =>
      ({ hostingInstance: structuredClone(instance), reading: observed.untakenSteps })));
    const unread = publicUnreadInstances(read.unread.map(({ registration, ...mark }) => ({ hostingInstance: structuredClone(registration.instance), ...mark })));
    return {
      incidents,
      ...(unsupportedIncidents === null ? {} : { unsupportedIncidents }),
      ...(heldSteps === null ? {} : { heldSteps }),
      ...(untakenSteps === null ? {} : { untakenSteps }),
      ...(unread === null ? {} : { unread }),
    };
  }

  /**
   * The incident or held step that `interaction` names. Only its own instance is asked where that is registered, so neither
   * the ceiling of the list nor another instance's silence keeps anybody from it. Nobody tells which instance hosts a
   * called one, so for an entry of such all are asked.
   */
  async publishedSubject(interaction: PublishedInteraction): Promise<HostedSubject | null> {
    const named = await this.registration(namedInstanceId(interaction));
    if (named !== null) {
      const observed = await observedOperations(this.#gateway, named);
      const subject = observed === null ? null : subjectIn(observed, interaction);
      return subject === null ? null : { registration: named, subject };
    }
    const snapshot = await this.currentSnapshot();
    const entries = [
      ...snapshot.incidents.map(({ hostingInstance, incident, availableInteractions }) =>
        ({ hostingInstance, incidents: [{ incident, interactions: availableInteractions }], heldSteps: [] })),
      ...(snapshot.heldSteps ?? []).map(({ hostingInstance, heldStep }) => ({ hostingInstance, incidents: [], heldSteps: [heldStep] })),
    ];
    for (const entry of entries) {
      const subject = subjectIn(entry, interaction);
      if (subject === null) continue;
      const registration = await this.registration(entry.hostingInstance.processInstanceId);
      if (registration === null) throw new OperateIncidentIntegrityError("the subject of the action has no exact registration");
      return { registration, subject };
    }
    await this.#requireComplete(snapshot);
    return null;
  }

  /** One incident, found as `publishedSubject` finds it. */
  async findIncident(incidentId: PublicEffectIncidentId): Promise<PublicIncident | null> {
    const named = await this.registration(incidentId.effectId.processInstanceId);
    if (named !== null) {
      const observed = await observedOperations(this.#gateway, named);
      return observed === null ? null : incidentIn(observed, named.instance, incidentId);
    }
    const snapshot = await this.currentSnapshot();
    const incident = snapshot.incidents.find((candidate) => incidentIdsEqual(candidate.incident.id, incidentId));
    if (incident === undefined) await this.#requireComplete(snapshot);
    return incident ?? null;
  }

  /** An entry absent from the list may belong to an instance that is missing from it, so that it is gone is not known. */
  async #requireComplete({ unread }: IncidentSnapshot): Promise<void> {
    if (unread !== undefined || await this.#hasUnrecordedInstances()) throw new IncidentSnapshotUnavailableError();
  }

  async registration(
    processInstanceId: string,
  ): Promise<OperateProcessRegistration | null> {
    const registration = await this.#repository.getRegistration(processInstanceId);
    return registration === null ? null : structuredClone(registration);
  }
}
