import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { PublicHeldStepId } from "./held-steps.js";
import type { IncidentActionRequest, PublicEffectIncidentId, PublicEffectOccurrenceId } from "./incidents.js";

export type IncidentAuditActionKind = IncidentActionRequest["kind"];

export type IncidentAuditOutcome =
  | "reserved"
  | "committed"
  | "rejected"
  | "indeterminate"
  | "outcomeUnknown";

/** What an audited action was about: the incident it named, or the hold it released. */
export type IncidentAuditSubject = DeepReadonly<
  | { incidentId: PublicEffectIncidentId; actionKind: Exclude<IncidentAuditActionKind, "releaseHeldStep"> }
  | { heldStepId: PublicHeldStepId; actionKind: "releaseHeldStep" }
>;

/** The parts of a subject by which the stores find it: its occurrence, and either the incident's generation or the hold's life and number. */
export function incidentAuditSubjectParts(subject: IncidentAuditSubject): Readonly<{
  occurrence: PublicEffectOccurrenceId;
  generation: number | null;
  life: string | null;
  number: number | null;
}> {
  if (subject.actionKind === "releaseHeldStep") {
    const { life, number, occurrence } = subject.heldStepId;
    return { occurrence, generation: null, life, number };
  }
  return { occurrence: subject.incidentId.effectId, generation: subject.incidentId.generation, life: null, number: null };
}

/** An audited action before its event has an identity and a time. */
export type IncidentAuditEventSeed = IncidentAuditSubject & Readonly<{
  actorId: string;
  hostingProcessInstanceId: string;
  actionId: string;
  outcome: IncidentAuditOutcome;
}>;

export type IncidentAuditEvent = IncidentAuditEventSeed & Readonly<{ eventId: string; recordedAt: string }>;

export type IncidentAuditRequest = DeepReadonly<{
  actorId?: string;
  hostingProcessInstanceId?: string;
  incidentProcessInstanceId?: string;
  incidentElementId?: string;
  incidentActivation?: number;
  incidentGeneration?: number;
  actionKind?: IncidentAuditActionKind;
  cursor?: string;
  limit?: number;
}>;

/** One ascending insertion-order page with an exclusive opaque cursor. */
export type IncidentAuditPage = DeepReadonly<{
  events: IncidentAuditEvent[];
  nextCursor: string | null;
}>;
