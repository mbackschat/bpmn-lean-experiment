import type { PublicTaskDetail, PublicWorkTask, PublicWorkTaskId } from "@bpmn-lean/platform-contracts";
import { skipToken } from "@tanstack/react-query";
import type { QueryClient, QueryFunction, SkipToken } from "@tanstack/react-query";

import type { WorkApiClient } from "./work-tasks-api.ts";

/** One reading of a task's details, as the query cache keeps it. */
export type TaskDetailReading = Readonly<{
  detail: PublicTaskDetail;
  /** How many completions of the task were known to have ended without success when this reading started. */
  refusalsBefore: number;
}>;

type TaskDetailQueryKey = readonly ["work", "task", string, number | null];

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

/** The reading of a task's details under one claim generation, which reads nothing while no task is chosen. */
export function taskDetailQuery(api: Pick<WorkApiClient, "getTask">, task: PublicWorkTask | null): Readonly<{
  queryKey: TaskDetailQueryKey;
  queryFn: QueryFunction<TaskDetailReading, TaskDetailQueryKey> | SkipToken;
  refetchInterval: (query: Readonly<{ state: Readonly<{ data: TaskDetailReading | undefined }> }>) => number | false;
}> {
  const queryKey: TaskDetailQueryKey = ["work", "task", task === null ? "none" : workTaskRowId(task), task?.claimGeneration ?? null];
  return {
    queryKey,
    queryFn: task === null
      ? skipToken
      : async ({ client }) => {
        const refusalsBefore = refusalsOf(client, task);
        return { detail: await api.getTask(task.task.id), refusalsBefore };
      },
    // Only what a task still misses comes without the person doing anything.
    refetchInterval: ({ state }) => state.data?.detail.emptyCompletion?.kind === "missing" ? 5_000 : false,
  };
}

/** The completions of each task that ended without success, by its row, for as long as the cache that keeps its readings. */
const refusals = new WeakMap<QueryClient, Map<string, number>>();

function refusalsOf(client: QueryClient, task: PublicWorkTask): number {
  return refusals.get(client)?.get(workTaskRowId(task)) ?? 0;
}

/**
 * Outdates every reading of the task that has started, under whichever claim, so that its form may not be submitted until
 * the task has been read again.
 *
 * A reading is judged by when it started and not marked in the cache: one under way may have been answered before the
 * refusal, and the library can no longer drop an answer that has settled its request.
 */
export function outdateTaskDetail(client: QueryClient, task: PublicWorkTask): void {
  const counts = refusals.get(client) ?? new Map<string, number>();
  refusals.set(client, counts.set(workTaskRowId(task), refusalsOf(client, task) + 1));
}

export const TaskDetailCurrentness = {
  Current: "current",
  Checking: "checking",
  Unconfirmed: "unconfirmed",
} as const;

export type TaskDetailCurrentness = typeof TaskDetailCurrentness[keyof typeof TaskDetailCurrentness];

export function taskDetailCurrentness(client: QueryClient, task: PublicWorkTask, shown: TaskDetailReading, isReading: boolean): TaskDetailCurrentness {
  if (shown.refusalsBefore === refusalsOf(client, task)) return TaskDetailCurrentness.Current;
  return isReading ? TaskDetailCurrentness.Checking : TaskDetailCurrentness.Unconfirmed;
}
