/**
 * What Product 2 does with each fact the engine publishes of an open User Task and an open incident: the one place that
 * decides whether an entry can be presented. An entry it cannot present is told as its step and a fixed reason, never
 * shown with less authority or meaning attached than the engine gave it, and never keeps another entry from its list.
 * It judges only entries the engine API has read whole: a damaged one is no entry (`EngineObservationIntegrityError`).
 *
 * The tables name every member of the engine's published details (`canonical-result.schema.json`); a test holds them to the
 * schema, so a new member needs an entry here before it can reach a list.
 */
import type { EngineIncidentDetail, EngineIncidentWait, EngineOccurrenceId, EngineUserTaskDetail, EngineUserTaskWait } from "@bpmn-lean/engine-api";
import {
  isWorkCandidateGroup,
  isWorkMetadataIdentity,
  UnsupportedIncidentReason,
  UnsupportedTaskReason,
  type PublicCalledProcess,
  type UnsupportedEntry,
} from "@bpmn-lean/platform-contracts";

type IncidentEffect = NonNullable<EngineIncidentDetail["effect"]>;

export enum FactUse {
  Presented = "presented",
  /** Neither shown nor told: the public contracts exclude the fact, and the entry means the same without it. */
  LeftOut = "leftOut",
}

type FactRules<Detail, Reason> = Readonly<Record<string, FactUse | ((detail: Detail) => Reason | null)>>;

export const userTaskFacts: FactRules<EngineUserTaskDetail, UnsupportedTaskReason> = {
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

export const formFieldFacts: FactRules<EngineUserTaskDetail["formFields"][number], UnsupportedTaskReason> = {
  key: ({ key }) => isWorkMetadataIdentity(key) ? null : UnsupportedTaskReason.FormFieldKey,
  type: ({ type }) => type === "string" || type === "boolean" ? null : UnsupportedTaskReason.FormFieldType,
};

export const incidentFacts: FactRules<EngineIncidentDetail, UnsupportedIncidentReason> = {
  kind: FactUse.Presented,
  effect: ({ effect }) => effect === undefined ? null : unsupportedBy(incidentEffectFacts, effect),
  job: ({ job }) => job === undefined ? null : UnsupportedIncidentReason.Job,
  timer: ({ timer }) => timer === undefined ? null : UnsupportedIncidentReason.Timer,
  generation: FactUse.Presented,
  cancellable: FactUse.Presented,
  // A text of any origin. Of a Script's the engine tells a fixed word instead (`engineScriptFailure`), which both forms carry.
  cause: FactUse.LeftOut,
};

export const incidentEffectFacts: FactRules<IncidentEffect, UnsupportedIncidentReason> = {
  protocol: FactUse.Presented,
  operation: FactUse.Presented,
  /** By their number alone: values and names can be anything of the instance, and Retry and Cancel need neither. */
  arguments: FactUse.Presented,
  failures: FactUse.LeftOut,
  send: FactUse.LeftOut,
};

/** Why Work cannot present the task, `null` when it can. */
export function unsupportedTaskReason(detail: EngineUserTaskDetail): UnsupportedTaskReason | null {
  return unsupportedBy(userTaskFacts, detail);
}

/** Why Product 2 cannot present the incident of `id`, `null` when it can. */
export function unsupportedIncidentReason(id: EngineOccurrenceId, detail: EngineIncidentDetail): UnsupportedIncidentReason | null {
  // The public identity names no counter, so a Multi-Instance body's effect would take its first instance's identity.
  return unsupportedBy(incidentFacts, detail) ?? (id.role === undefined ? null : UnsupportedIncidentReason.OccurrenceRole);
}

export function unsupportedEntry<Reason extends string>(wait: EngineIncidentWait | EngineUserTaskWait, reason: Reason): UnsupportedEntry<Reason> {
  return { processInstanceId: wait.id.processInstanceId, elementId: wait.id.elementId, reason, ...calledProcessOf(wait) };
}

/** The called process that another file brought. One of the caller's own file has neither a version nor a file of its own. */
export function calledProcessOf({ definition }: Pick<EngineIncidentWait | EngineUserTaskWait, "definition">): Readonly<{ calledProcess?: PublicCalledProcess }> {
  if (definition === null || definition.version === null || definition.sourceSha256 === null) return {};
  return { calledProcess: { processId: definition.key, version: definition.version, sourceSha256: definition.sourceSha256 } };
}

/** The reason of the first fact, in the table's order, that cannot be presented. */
function unsupportedBy<Detail, Reason>(facts: FactRules<Detail, Reason>, detail: Detail): Reason | null {
  for (const rule of Object.values(facts)) {
    const reason = typeof rule === "function" ? rule(detail) : null;
    if (reason !== null) return reason;
  }
  return null;
}
