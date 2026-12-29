import type { ProjectionRead, PublicEffectIncidentId, PublicIncident } from "@bpmn-lean/platform-contracts";

import { IncidentEntryNotFoundError } from "./incident-contracts.js";
import type { IncidentOperationsGateway, OperateProcessRegistration } from "./incident-contracts.js";
import type { IncidentMutationAggregation } from "./incident-mutation-service.js";
import { incidentIn, namedInstanceId, observedOperations, subjectIn } from "./incident-subjects.js";
import type { HostedSubject, PublishedInteraction } from "./incident-subjects.js";
import type { PostgresqlIncidentLookup } from "./postgresql-incident-lookup.js";
import type { PostgresqlProcessInstanceRepository } from "./postgresql-process-instance-repository.js";

export type PostgresqlIncidentMutationAggregationOptions = Readonly<{
  lookup: Pick<PostgresqlIncidentLookup, "find" | "isKnownAbsent">;
  repository: Pick<PostgresqlProcessInstanceRepository, "getRegistration">;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents">;
  /** The permitted age of a reading that is shown without asking the engine. */
  maxAgeMs: number;
  /** Whether the engine has instances that Product 2 has not taken up, so that no list and no registration tells of them. */
  hasUnrecordedInstances(): Promise<boolean>;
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
    if (stored !== null && stored.incident !== null && stored.observedAtEpochMs !== null && stored.registration.observation !== "closed") {
      return { value: stored.incident, freshness: { observedAfterEpochMs: stored.observedAtEpochMs, maxAgeMs: this.options.maxAgeMs } };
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
   * The instance to ask for an entry that is not stored; `null` only where it is certain that no instance has the entry. The
   * pages link a called instance's entry from the list alone, so whoever follows a link had it from a reading that is no newer.
   */
  async #registrationNamed(interaction: PublishedInteraction): Promise<OperateProcessRegistration | null> {
    const registration = await this.options.repository.getRegistration(namedInstanceId(interaction));
    if (registration !== null) return registration;
    // An instance called by another, or one that Product 2 has not taken up: nobody tells whom to ask.
    if (await this.options.hasUnrecordedInstances() || !await this.options.lookup.isKnownAbsent(interaction)) {
      throw new IncidentEntryNotFoundError();
    }
    return null;
  }
}
