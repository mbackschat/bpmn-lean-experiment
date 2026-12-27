import {
  comparePublicIncidents,
  DiagnosedFailure,
  FailureDiagnosis,
  publicUnsupportedEntries,
} from "@bpmn-lean/platform-contracts";
import type { PublicUnsupportedIncident } from "@bpmn-lean/platform-contracts";
import { OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

import type {
  CurrentIncident,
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

const defaultMaxRegistrations = 100;
const defaultMaxIncidents = 1_000;

export type IncidentAggregationServiceOptions = Readonly<{
  repository: ProcessInstanceRepository;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  maxRegistrations?: number;
  maxIncidents?: number;
}>;

function unreadableIncidents({ instance: { processInstanceId } }: OperateProcessRegistration, cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(FailureDiagnosis.IncidentsUnreadable, { processInstanceId, cause });
}

/** Freshly projects one complete current snapshot over every nonclosed registration. */
export class IncidentAggregationService {
  readonly #repository: ProcessInstanceRepository;
  readonly #gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  readonly #open: OpenRegistrations<OperateProcessRegistration>;
  readonly #maxIncidents: number;

  constructor(options: IncidentAggregationServiceOptions) {
    this.#repository = options.repository;
    this.#gateway = options.gateway;
    this.#open = new OpenRegistrations({
      limit: requirePositiveSafeInteger(options.maxRegistrations ?? defaultMaxRegistrations, "maxRegistrations"),
      list: async (count, after) => await options.repository.listNonclosed(count, after),
      observe: async (registration) => await this.#observe(registration),
      recordClosed: async ({ instance }) => await options.repository.recordObservation(instance.processInstanceId, "closed"),
    });
    this.#maxIncidents = requirePositiveSafeInteger(
      options.maxIncidents ?? defaultMaxIncidents,
      "maxIncidents",
    );
  }

  async #observe({ locator, instance: { processInstanceId } }: OperateProcessRegistration) {
    return snapshotObservationResult(
      await this.#gateway.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId }),
      processInstanceId,
    );
  }

  async currentSnapshot(): Promise<IncidentSnapshot> {
    const read = await this.#open.read();
    if (!read.complete) {
      throw new IncidentSnapshotUnavailableError(read.unread && unreadableIncidents(read.unread.registration, read.unread.cause));
    }
    const incidents: CurrentIncident[] = [];
    const unsupported: PublicUnsupportedIncident[] = [];
    let incomplete = false;
    let firstCause: unknown;
    for (const registration of read.registrations) {
      try {
        const result = await this.#observe(registration);
        switch (result.status) {
          case "observed":
            await this.#repository.recordObservation(
              registration.instance.processInstanceId,
              "active",
            );
            for (const published of result.incidents) {
              incidents.push({
                hostingInstance: structuredClone(registration.instance),
                incident: structuredClone(published.incident),
                availableInteractions: structuredClone(published.interactions),
              });
            }
            for (const entry of result.unsupportedIncidents) {
              unsupported.push({ hostingInstance: structuredClone(registration.instance), entry });
            }
            break;
          case "closed":
            await this.#repository.recordObservation(
              registration.instance.processInstanceId,
              "closed",
            );
            break;
          case "unknown":
          case "unavailable":
            await this.#repository.recordObservation(
              registration.instance.processInstanceId,
              "indeterminate",
            );
            incomplete = true;
            break;
          case "unreadable":
            throw result.cause;
        }
      } catch (error: unknown) {
        await this.#repository.recordObservation(
          registration.instance.processInstanceId,
          "indeterminate",
        );
        incomplete = true;
        firstCause ??= unreadableIncidents(registration, error);
      }
    }
    if (incidents.length + unsupported.length > this.#maxIncidents || incomplete) {
      throw new IncidentSnapshotUnavailableError(firstCause);
    }
    incidents.sort(comparePublicIncidents);
    const unsupportedIncidents = publicUnsupportedEntries(unsupported);
    return { incidents, ...(unsupportedIncidents === null ? {} : { unsupportedIncidents }) };
  }

  async registration(
    processInstanceId: string,
  ): Promise<OperateProcessRegistration | null> {
    const registration = await this.#repository.getRegistration(processInstanceId);
    return registration === null ? null : structuredClone(registration);
  }
}
