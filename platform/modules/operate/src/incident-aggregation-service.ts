import { currentListSizes, DiagnosedFailure, FailureDiagnosis, publicAgedReadings, UnreadCause, waitingStepsNotKnown } from "@bpmn-lean/platform-contracts";
import type { PublicEffectIncidentId, PublicIncident, PublicInstanceWaitingSteps } from "@bpmn-lean/platform-contracts";
import { localReadingMaxAgeMs, OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  IncidentObservationResult,
  IncidentOperationsGateway,
  IncidentSnapshot,
  OperateProcessRegistration,
} from "./incident-contracts.js";
import { IncidentEntryNotFoundError, IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import type { LocalProcessInstanceRepository } from "./contracts.js";
import { currentIncidentList, searchedParts } from "./incident-list.js";
import type { IncidentListParts, IncidentSearch, ReadInstance } from "./incident-list.js";
import { incidentIdsEqual, incidentIn, namedInstanceId, observedOperations, subjectIn } from "./incident-subjects.js";
import type { HostedSubject, PublishedInteraction } from "./incident-subjects.js";
import {
  requirePositiveSafeInteger,
  snapshotObservationResult,
} from "./incident-values.js";
import { leftOutInstance } from "./process-instance-values.js";

export type IncidentAggregationServiceOptions = Readonly<{
  repository: Pick<LocalProcessInstanceRepository, "getRegistration" | "listNonclosed" | "listUnreadable" | "recordObservation">;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  /** How many instances one look at the list asks the engine for. */
  askedInstances?: number;
  /** How many incidents, and how many held steps, the list shows; the rest are counted. */
  shownEntries?: number;
  /** Whether the engine has instances that Product 2 has not taken up, so that no list and no registration tells of them. */
  hasUnrecordedInstances(): Promise<boolean>;
  /** Told once when an instance begins to be missing from the list by a failure, because the list itself goes on. */
  reportUnread(failure: DiagnosedFailure): void;
}>;

function unreadableIncidents(processInstanceId: string, cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(FailureDiagnosis.IncidentsUnreadable, { processInstanceId, cause });
}

/** Tells the incidents of every nonclosed registration, as new as the look at them where there are not too many, and which ones it could not read. */
export class IncidentAggregationService {
  readonly #repository: Pick<LocalProcessInstanceRepository, "getRegistration" | "listUnreadable">;
  readonly #gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  readonly #open: OpenRegistrations<OperateProcessRegistration, IncidentObservationResult>;
  readonly #stepsNotKnown = new Set<string>();
  readonly #shownEntries: number;
  readonly #hasUnrecordedInstances: () => Promise<boolean>;
  readonly #reportUnread: (failure: DiagnosedFailure) => void;
  /** Since when each open instance whose own registration is damaged is known to be. */
  #damagedSince: ReadonlyMap<string, number> = new Map();

  constructor(options: IncidentAggregationServiceOptions) {
    this.#repository = options.repository;
    this.#gateway = options.gateway;
    this.#hasUnrecordedInstances = options.hasUnrecordedInstances;
    this.#reportUnread = options.reportUnread;
    this.#open = new OpenRegistrations<OperateProcessRegistration, IncidentObservationResult>({
      limit: requirePositiveSafeInteger(options.askedInstances ?? currentListSizes.askedInstances, "askedInstances"),
      key: ({ instance }) => instance.processInstanceId,
      list: async (count, after) => await options.repository.listNonclosed(count, after),
      observe: async (registration) => await this.#observe(registration),
      record: async ({ instance }, observation) => await options.repository.recordObservation(instance.processInstanceId, observation),
      reportFailure: (registration, cause) => options.reportUnread(unreadableIncidents(registration.instance.processInstanceId, cause)),
    });
    this.#shownEntries = requirePositiveSafeInteger(options.shownEntries ?? currentListSizes.shownEntries, "shownEntries");
  }

  async #observe({ locator, instance: { processInstanceId } }: OperateProcessRegistration): Promise<IncidentObservationResult> {
    const observed = await this.#gateway.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId });
    let result: IncidentObservationResult;
    try {
      result = snapshotObservationResult(observed, processInstanceId);
    } catch (cause) {
      return { status: "unreadable", cause };
    }
    this.#noteStepsFailure(processInstanceId, result);
    return result;
  }

  /** Reports once that the steps of an instance which only wait cannot be told, and again after they could. */
  #noteStepsFailure(processInstanceId: string, observed: IncidentObservationResult): void {
    const failure = observed.status === "observed" ? observed.stepsFailure : undefined;
    if (failure === undefined) {
      this.#stepsNotKnown.delete(processInstanceId);
    } else if (!this.#stepsNotKnown.has(processInstanceId)) {
      this.#stepsNotKnown.add(processInstanceId);
      this.#reportUnread(new DiagnosedFailure(FailureDiagnosis.StepNoticesUnreadable, { processInstanceId, cause: failure.cause }));
    }
  }

  /** The list, or with `search` its matching incidents and held steps. */
  async currentSnapshot(search?: IncidentSearch): Promise<IncidentSnapshot> {
    return currentIncidentList(await searchedParts(await this.#parts(), search), this.#shownEntries);
  }

  async #parts(): Promise<IncidentListParts> {
    const read = await this.#open.read();
    if (!read.complete) {
      throw new IncidentSnapshotUnavailableError(read.failure && unreadableIncidents(read.failure.registration.instance.processInstanceId, read.failure.cause));
    }
    const unnamedSinceEpochMs = await this.#unnamed();
    const times = read.readings.map(({ readEpochMs }) => readEpochMs);
    return {
      read: read.readings.map(({ registration: { instance: hostingInstance }, observed }) => ({
        hostingInstance: structuredClone(hostingInstance),
        incidents: observed.incidents.map(({ incident, interactions }) => ({
          hostingInstance: structuredClone(hostingInstance),
          incident: structuredClone(incident),
          availableInteractions: structuredClone(interactions),
        })),
        unsupportedIncidents: observed.unsupportedIncidents,
        heldSteps: observed.heldSteps,
        untakenSteps: observed.untakenSteps,
        ...(observed.waitingSteps === undefined ? {} : { waitingSteps: observed.waitingSteps }),
      })),
      unread: read.unread.map(({ registration, ...mark }) => ({ hostingInstance: structuredClone(registration.instance), ...mark })),
      unnamedSinceEpochMs,
      aged: publicAgedReadings(times, {
        openInstances: times.length + read.unread.length + unnamedSinceEpochMs.length, lastReadingEpochMs: Math.max(0, ...times), nowEpochMs: Date.now(), maxAgeMs: localReadingMaxAgeMs,
      }),
    };
  }

  /** One time for each open instance that nobody can name; each is reported when it begins to be one. */
  async #unnamed(): Promise<readonly number[]> {
    const before = this.#damagedSince;
    const damaged = await this.#repository.listUnreadable();
    const since = new Map(damaged.map(({ processInstanceId: id }) => [id, before.get(id) ?? Date.now()]));
    this.#damagedSince = since;
    for (const { processInstanceId, cause } of damaged) if (!before.has(processInstanceId)) this.#reportUnread(leftOutInstance(FailureDiagnosis.IncidentsUnreadable, processInstanceId, cause));
    return [...since.values()];
  }

  /**
   * The incident or held step that `interaction` names. Only its own instance is asked where that is registered, so neither
   * the number of instances nor another one's silence keeps anybody from it. Nobody tells which instance hosts a called one,
   * so an entry of such is looked for in all of them.
   */
  async publishedSubject(interaction: PublishedInteraction): Promise<HostedSubject | null> {
    const registration = await this.registration(namedInstanceId(interaction)) ??
      await this.#hostOf((instance) => subjectIn(published(instance), interaction) !== null);
    const observed = registration === null ? null : await observedOperations(this.#gateway, registration);
    const subject = observed === null ? null : subjectIn(observed, interaction);
    return registration === null || subject === null ? null : { registration, subject };
  }

  /** One incident, found as `publishedSubject` finds it. */
  async findIncident(incidentId: PublicEffectIncidentId): Promise<PublicIncident | null> {
    const registration = await this.registration(incidentId.effectId.processInstanceId) ??
      await this.#hostOf(({ incidents }) => incidents.some(({ incident }) => incidentIdsEqual(incident.id, incidentId)));
    const observed = registration === null ? null : await observedOperations(this.#gateway, registration);
    return registration === null || observed === null ? null : incidentIn(observed, registration.instance, incidentId);
  }

  /**
   * The instance whose last reading has what `isHost` looks for; the instance itself is to be asked again, as that may be an
   * older one. A look asks a part of many instances only, so it goes on while each one still brings some that nobody has read.
   */
  async #hostOf(isHost: (instance: ReadInstance) => boolean): Promise<OperateProcessRegistration | null> {
    // Asked before the list, which then has an instance that is taken up between the two.
    const isAllRecorded = !await this.#hasUnrecordedInstances();
    let parts = await this.#parts();
    const host = () => parts.read.find(isHost);
    for (let before = Infinity; host() === undefined && notReadYet(parts) > 0 && notReadYet(parts) < before;) {
      before = notReadYet(parts);
      parts = await this.#parts();
    }
    const found = host();
    if (found !== undefined) return await this.registration(found.hostingInstance.processInstanceId);
    // It may belong to an instance that is missing here or was read before it, so that it is gone is not known.
    if (parts.unread.length !== 0 || (parts.unnamedSinceEpochMs?.length ?? 0) !== 0 || parts.aged !== null || !isAllRecorded) throw new IncidentEntryNotFoundError();
    return null;
  }

  /** The waiting steps of one registered instance as the engine tells them now; `null` where no such instance is registered. */
  async waitingStepsOf(processInstanceId: string): Promise<PublicInstanceWaitingSteps | null> {
    const registration = await this.registration(processInstanceId);
    if (registration === null) return null;
    const readAt = new Date().toISOString();
    const observed = await this.#observe(registration);
    switch (observed.status) {
      case "observed":
        return { readAt, waitingSteps: observed.waitingSteps ?? null };
      case "closed":
      case "unknown":
        return { readAt, waitingSteps: null };
      case "unavailable":
      case "unreadable":
        return { readAt, waitingSteps: waitingStepsNotKnown };
    }
  }

  async registration(
    processInstanceId: string,
  ): Promise<OperateProcessRegistration | null> {
    const registration = await this.#repository.getRegistration(processInstanceId);
    return registration === null ? null : structuredClone(registration);
  }
}

function published({ incidents, heldSteps }: ReadInstance) {
  return { incidents: incidents.map(({ incident, availableInteractions }) => ({ incident, interactions: availableInteractions })), heldSteps };
}

function notReadYet({ unread }: IncidentListParts): number {
  return unread.filter(({ cause }) => cause === UnreadCause.NotReadYet).length;
}
