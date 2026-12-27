/**
 * What Product 2 does with each fact the engine publishes of an open User Task and an open incident: the one place that
 * decides whether an entry can be presented. An entry it cannot present is told as its step and a fixed reason, never
 * shown with less authority or meaning attached than the engine gave it, and never keeps another entry from its list.
 *
 * The tables name every member of the engine's published details (`canonical-result.schema.json`); a test holds them to the
 * schema, so a new member needs an entry here before it can reach a list.
 */
import type { EngineOccurrenceId } from "@bpmn-lean/engine-api";
import {
  isWorkCandidateGroup,
  isWorkMetadataIdentity,
  UnsupportedIncidentReason,
  UnsupportedTaskReason,
  type UnsupportedEntry,
} from "@bpmn-lean/platform-contracts";

/** The kernel's User Task detail (`canonical-result.schema.json#/$defs/userTaskDetail`), as far as a rule reads it. */
export type UserTaskDetail = Readonly<{
  name: string | null;
  assignee: string | null;
  candidateUsers: readonly string[];
  candidateGroups: readonly string[];
  formKey: string | null;
  formFields: readonly Readonly<{ key: string; type: string }>[];
}>;

/** The kernel's incident detail (`#/$defs/incidentDetail`): exactly one of `effect`, `job` and `timer` is its subject. */
export type IncidentDetail = Readonly<{
  effect?: IncidentEffect;
  job?: unknown;
  timer?: unknown;
  generation: number;
  cancellable: boolean;
}>;

type IncidentEffect = Readonly<{ protocol: string; operation: string; arguments: readonly unknown[] }>;

export enum FactUse {
  Presented = "presented",
  /** Neither shown nor told: the public contracts exclude the fact, and the entry means the same without it. */
  LeftOut = "leftOut",
}

type FactRules<Detail, Reason> = Readonly<Record<string, FactUse | ((detail: Detail) => Reason | null)>>;

export const userTaskFacts: FactRules<UserTaskDetail, UnsupportedTaskReason> = {
  kind: FactUse.Presented,
  name: FactUse.Presented,
  assignee: ({ assignee }) => assignee === null ? null : UnsupportedTaskReason.Assignee,
  candidateUsers: ({ candidateUsers }) => candidateUsers.length === 0 ? null : UnsupportedTaskReason.CandidateUsers,
  candidateGroups: ({ candidateGroups: [group, ...others] }) => {
    if (others.length > 0) return UnsupportedTaskReason.SeveralGroups;
    return group === undefined || isWorkCandidateGroup(group) ? null : UnsupportedTaskReason.GroupName;
  },
  formKey: ({ formKey }) => formKey === null ? null : UnsupportedTaskReason.FormKey,
  formFields: ({ candidateGroups, formFields: [field, ...others] }) => {
    if (field === undefined) return null;
    if (others.length > 0) return UnsupportedTaskReason.SeveralFormFields;
    return candidateGroups.length === 0 ? UnsupportedTaskReason.FormWithoutGroup : unsupportedBy(formFieldFacts, field);
  },
  description: FactUse.LeftOut,
  dueDate: FactUse.LeftOut,
  followUpDate: FactUse.LeftOut,
  priority: FactUse.LeftOut,
  inputs: FactUse.LeftOut,
  owner: FactUse.LeftOut,
  delegationState: FactUse.LeftOut,
  locals: FactUse.LeftOut,
};

export const formFieldFacts: FactRules<UserTaskDetail["formFields"][number], UnsupportedTaskReason> = {
  key: ({ key }) => isWorkMetadataIdentity(key) ? null : UnsupportedTaskReason.FormFieldKey,
  type: ({ type }) => type === "string" || type === "boolean" ? null : UnsupportedTaskReason.FormFieldType,
};

export const incidentFacts: FactRules<IncidentDetail, UnsupportedIncidentReason> = {
  kind: FactUse.Presented,
  effect: ({ effect }) => effect === undefined ? null : unsupportedBy(incidentEffectFacts, effect),
  job: ({ job }) => job === undefined ? null : UnsupportedIncidentReason.Job,
  timer: ({ timer }) => timer === undefined ? null : UnsupportedIncidentReason.Timer,
  generation: FactUse.Presented,
  cancellable: FactUse.Presented,
  cause: FactUse.LeftOut,
};

export const incidentEffectFacts: FactRules<IncidentEffect, UnsupportedIncidentReason> = {
  protocol: FactUse.Presented,
  operation: FactUse.Presented,
  arguments: ({ arguments: values }) => values.length === 0 ? null : UnsupportedIncidentReason.EffectArguments,
  failures: FactUse.LeftOut,
  send: FactUse.LeftOut,
};

/** Why Work cannot present the task, `null` when it can. */
export function unsupportedTaskReason(detail: UserTaskDetail): UnsupportedTaskReason | null {
  return unsupportedBy(userTaskFacts, detail);
}

/** Why Product 2 cannot present the incident of `id` in the instance `hostingProcessInstanceId`, `null` when it can. */
export function unsupportedIncidentReason(
  id: EngineOccurrenceId,
  detail: IncidentDetail,
  hostingProcessInstanceId: string,
): UnsupportedIncidentReason | null {
  const reason = unsupportedBy(incidentFacts, detail);
  if (reason !== null) return reason;
  // The public identity names no counter, so a Multi-Instance body's effect would take its first instance's identity.
  if (id.role !== undefined) return UnsupportedIncidentReason.OccurrenceRole;
  return id.processInstanceId === hostingProcessInstanceId ? null : UnsupportedIncidentReason.CalledProcess;
}

export function unsupportedEntry<Reason extends string>(id: EngineOccurrenceId, reason: Reason): UnsupportedEntry<Reason> {
  return { processInstanceId: id.processInstanceId, elementId: id.elementId, reason };
}

/** The reason of the first fact, in the table's order, that cannot be presented. */
function unsupportedBy<Detail, Reason>(facts: FactRules<Detail, Reason>, detail: Detail): Reason | null {
  for (const rule of Object.values(facts)) {
    const reason = typeof rule === "function" ? rule(detail) : null;
    if (reason !== null) return reason;
  }
  return null;
}
