import { candidateGroupOf } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask, PublicWorkTaskId } from "@bpmn-lean/platform-contracts";

/** The identity of a task's row in the list, under which an address names the task as well. */
export function workTaskRowId(task: PublicWorkTask): string {
  const id = task.task.id;
  return JSON.stringify([
    task.hostingInstance.processInstanceId,
    id.processInstanceId,
    id.elementId,
    id.activation,
  ]);
}

/** The task that a row or a link names, or `null` where the text names none. */
export function workTaskIdOfRow(rowId: string): PublicWorkTaskId | null {
  let parts: unknown;
  try {
    parts = JSON.parse(rowId);
  } catch {
    return null;
  }
  if (!Array.isArray(parts) || parts.length !== 4) return null;
  const [host, processInstanceId, elementId, activation] = parts as readonly unknown[];
  return typeof host === "string" && typeof processInstanceId === "string" && typeof elementId === "string" && Number.isSafeInteger(activation)
    ? { processInstanceId, elementId, activation: activation as number } : null;
}

/** What stands in the group's place. Without a group, only the operations group is told of the task. */
export function candidateGroupText({ task }: PublicWorkTask): string {
  return candidateGroupOf(task) ?? "The model names no group";
}

export function isClaimedAs(task: PublicWorkTask, rowId: string): boolean {
  return task.claim !== null && workTaskRowId(task) === rowId;
}
