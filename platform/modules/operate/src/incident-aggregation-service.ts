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
import type { PublicHeldStep, PublicUnsupportedIncident } from "@bpmn-lean/platform-contracts";
import { OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  CurrentIncident,
  IncidentObservationResult,
  IncidentOperationsGateway,
  IncidentSnapshot,
  OperateProcessRegistration,
} from "./incident-contracts.js";
import { IncidentSnapshotUnavailableError } from "./incident-contracts.js";
import type { ProcessInstanceRepository } from "./contracts.js";
import {
  requirePositiveSafeInteger,
  snapshotObservationResult,
} from "./incident-values.js";

export type IncidentAggregationServiceOptions = Readonly<{
  repository: ProcessInstanceRepository;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  maxRegistrations?: number;
  maxIncidents?: number;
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

  constructor(options: IncidentAggregationServiceOptions) {
    this.#repository = options.repository;
    this.#gateway = options.gateway;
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

  async registration(
    processInstanceId: string,
  ): Promise<OperateProcessRegistration | null> {
    const registration = await this.#repository.getRegistration(processInstanceId);
    return registration === null ? null : structuredClone(registration);
  }
}
