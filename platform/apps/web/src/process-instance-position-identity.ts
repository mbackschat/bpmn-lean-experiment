import type { StateOccurrenceId, StateOccurrenceRole, StateOpenWait } from "@bpmn-lean/platform-contracts";

/**
 * Structural React identity for one open wait. The detail kind is part of it because the canonical state orders
 * waits by occurrence and then detail kind, so one occurrence may hold waits of different kinds.
 */
export function openWaitKey(wait: StateOpenWait): string {
  return JSON.stringify([
    wait.id.processInstanceId,
    wait.id.elementId,
    wait.id.activation,
    wait.id.role ?? null,
    wait.detail.kind,
  ]);
}

const roleLabels: Readonly<Record<StateOccurrenceRole, string>> = {
  multiInstanceBody: "Multi-Instance body",
  job: "Job",
  errorExit: "Error exit",
};

/** What an occurrence identity's role names: the counter its activation counts on besides the element's own. */
export function occurrenceRoleLabel(role: StateOccurrenceRole): string {
  return roleLabels[role];
}

export function displayOccurrence(id: StateOccurrenceId): string {
  const role = id.role === undefined ? "" : ` (${occurrenceRoleLabel(id.role)})`;
  return `${id.processInstanceId} / ${id.elementId} / activation ${id.activation}${role}`;
}
