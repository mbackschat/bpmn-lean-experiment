import type { ProjectionRead, PublicEffectIncidentId, PublicIncident } from "@bpmn-lean/platform-contracts";

import { IncidentEntryNotFoundError, IncidentEntryNotRecordedYetError } from "./incident-contracts.js";
import type { IncidentOperationsGateway, OperateProcessRegistration } from "./incident-contracts.js";
import type { IncidentMutationAggregation } from "./incident-mutation-service.js";
import { incidentIn, namedInstanceId, observedOperations, subjectIn } from "./incident-subjects.js";
import type { HostedSubject, PublishedInteraction } from "./incident-subjects.js";
import type { InstanceWithoutRecordAnswer } from "./instance-without-record.js";
import type { PostgresqlIncidentLookup } from "./postgresql-incident-lookup.js";
import type { PostgresqlProcessInstanceRepository } from "./postgresql-process-instance-repository.js";

export type PostgresqlIncidentMutationAggregationOptions = Readonly<{
  lookup: Pick<PostgresqlIncidentLookup, "find">;
  repository: Pick<PostgresqlProcessInstanceRepository, "getRegistration">;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  /** The permitted age of a reading that is shown without asking the engine. */
  maxAgeMs: number;
  /** The instances through which one was called, if it is a called one, its caller first. */
  callersOf(processInstanceId: string): readonly string[];
  /** What the engine tells of an instance without a registration (`InstanceWithoutRecord`). */
  withoutRecord(processInstanceId: string): Promise<InstanceWithoutRecordAnswer>;
}>;

/** Finds one incident or held step by its own key, for whoever opens it or acts on it, whatever state the whole list is in. */
export class PostgresqlIncidentMutationAggregation implements IncidentMutationAggregation {
  constructor(private readonly options: PostgresqlIncidentMutationAggregationOptions) {}

  /** A stored entry is enough however old it is, because the engine judges the command that names it. */
  async publishedSubject(interaction: PublishedInteraction): Promise<HostedSubject | null> {
    const stored = await this.options.lookup.find(interaction);
    if (stored !== null && stored.subject !== null && stored.registration.observation !== "closed") {
      return { registration: stored.registration, subject: stored.subject };
    }
    const registration = stored?.registration ?? await this.#registrationNamed(interaction);
    if (registration === null) return null;
    const observed = await observedOperations(this.options.gateway, registration);
    const subject = observed === null ? null : subjectIn(observed, interaction);
    return subject === null ? null : { registration, subject };
  }

  /** A stored incident is shown within the permitted age; after that the engine is asked for its instance alone. */
  async findIncident(incidentId: PublicEffectIncidentId): Promise<ProjectionRead<PublicIncident> | null> {
    const interaction = { kind: "retryIncident", incidentId } as const;
    const stored = await this.options.lookup.find(interaction);
    if (stored !== null && stored.incident !== null && stored.observed !== null && stored.registration.observation !== "closed") {
      return { value: stored.incident, freshness: { observedAfterEpochMs: stored.observed.atEpochMs, nowEpochMs: stored.observed.nowEpochMs, maxAgeMs: this.options.maxAgeMs } };
    }
    const registration = stored?.registration ?? await this.#registrationNamed(interaction);
    if (registration === null) return null;
    const observed = await observedOperations(this.options.gateway, registration);
    const value = observed === null ? null : incidentIn(observed, registration.instance, incidentId);
    return value === null ? null : { value, freshness: null };
  }

  async registration(processInstanceId: string): Promise<OperateProcessRegistration | null> {
    const registration = await this.options.repository.getRegistration(processInstanceId);
    return registration === null ? null : structuredClone(registration);
  }

  /**
   * The instance to ask for an entry that is not stored, `null` where the engine has none of that identity. Only the engine tells that an
   * entry is gone: the list may lack one for as long as Temporal's list lacks its step. A called instance's identity names those that may host it.
   */
  async #registrationNamed(interaction: PublishedInteraction): Promise<OperateProcessRegistration | null> {
    const named = namedInstanceId(interaction);
    const mayHost = [named, ...this.options.callersOf(named)];
    for (const processInstanceId of mayHost) {
      const registration = await this.options.repository.getRegistration(processInstanceId);
      if (registration !== null) return registration;
    }
    // A called instance is part of the one that hosts it, which the engine knows by that one's identity alone.
    switch (await this.options.withoutRecord(mayHost.at(-1)!)) {
      case "none": return null;
      case "running": throw new IncidentEntryNotRecordedYetError();
      case "tooEarly": throw new IncidentEntryNotFoundError(true);
      case "unknown": throw new IncidentEntryNotFoundError();
    }
  }
}
