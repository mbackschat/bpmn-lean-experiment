import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { AuditOrder } from "./audit-cursor.js";
import type { HistoryCompleteness, HistoryMark } from "./history-marks.js";
import type { PublicHeldStepId } from "./held-steps.js";
import type { IncidentActionRequest, PublicEffectIncidentId, PublicEffectOccurrenceId } from "./incidents.js";

export type IncidentAuditActionKind = IncidentActionRequest["kind"];

export type IncidentAuditOutcome =
  | "reserved"
  | "committed"
  | "rejected"
  | "indeterminate"
  | "outcomeUnknown";

/** What an audited action was about: the incident it named, the hold it released, or the hosting instance itself, which it ended. */
export type IncidentAuditSubject = DeepReadonly<
  | { incidentId: PublicEffectIncidentId; actionKind: Exclude<IncidentAuditActionKind, "cancelInstance" | "releaseHeldStep"> }
  | { heldStepId: PublicHeldStepId; actionKind: "releaseHeldStep" }
  | { actionKind: "cancelInstance" }
>;

/** A subject by its kind. The cancellation of an instance is about no step, so whoever shows or stores a step has to ask first. */
export type IncidentAuditSubjectParts =
  | Readonly<{ kind: "incident"; occurrence: PublicEffectOccurrenceId; generation: number }>
  | Readonly<{ kind: "heldStep"; occurrence: PublicEffectOccurrenceId; life: string; number: number }>
  | Readonly<{ kind: "instance" }>;

export function incidentAuditSubjectParts(subject: IncidentAuditSubject): IncidentAuditSubjectParts {
  switch (subject.actionKind) {
    case "retryIncident":
    case "cancelIncidentProcess":
      return { kind: "incident", occurrence: subject.incidentId.effectId, generation: subject.incidentId.generation };
    case "releaseHeldStep": {
      const { life, number, occurrence } = subject.heldStepId;
      return { kind: "heldStep", occurrence, life, number };
    }
    case "cancelInstance":
      return { kind: "instance" };
  }
}

const noSubjectColumns = {
  incident_process_instance_id: null,
  incident_element_id: null,
  incident_activation: null,
  incident_generation: null,
  held_step_life: null,
  held_step_number: null,
};

/** The columns in which every store of actions and of their audit keeps a subject; a held step's occurrence stands in those of an incident's. */
export function incidentAuditSubjectColumns(subject: IncidentAuditSubject): Readonly<{
  incident_process_instance_id: string | null;
  incident_element_id: string | null;
  incident_activation: number | null;
  incident_generation: number | null;
  held_step_life: string | null;
  held_step_number: number | null;
}> {
  const parts = incidentAuditSubjectParts(subject);
  switch (parts.kind) {
    case "incident":
      return { ...noSubjectColumns, ...occurrenceColumns(parts.occurrence), incident_generation: parts.generation };
    case "heldStep":
      return { ...noSubjectColumns, ...occurrenceColumns(parts.occurrence), held_step_life: parts.life, held_step_number: parts.number };
    case "instance":
      return noSubjectColumns;
  }
}

function occurrenceColumns({ processInstanceId, elementId, activation }: PublicEffectOccurrenceId) {
  return { incident_process_instance_id: processInstanceId, incident_element_id: elementId, incident_activation: activation };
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
  order?: AuditOrder;
  /** Names the last event of a page read in the same order, and is refused in the other one. */
  cursor?: string;
  limit?: number;
}>;

/** One page in the order of its request, with an exclusive opaque cursor. */
export type IncidentAuditPage = DeepReadonly<{
  events: IncidentAuditEvent[];
  nextCursor: string | null;
  marks: HistoryMark<IncidentAuditEvent>[];
  completeness: HistoryCompleteness;
}>;
