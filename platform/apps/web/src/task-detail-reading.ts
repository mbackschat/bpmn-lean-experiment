import type { PublicTaskDetail, PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { skipToken } from "@tanstack/react-query";
import type { QueryClient, QueryFunction, SkipToken } from "@tanstack/react-query";

import type { WorkApiClient } from "./work-tasks-api.ts";

/** One reading of a task's details, as the query cache keeps it. */
export type TaskDetailReading = Readonly<{
  detail: PublicTaskDetail;
  /** Whether a completion ended without success after this reading had started, so that its form may not be submitted. */
  outdated: boolean;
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

/** The reading of a task's details under one claim generation, which reads nothing while no task is chosen. */
export function taskDetailQuery(api: Pick<WorkApiClient, "getTask">, task: PublicWorkTask | null): Readonly<{
  queryKey: TaskDetailQueryKey;
  queryFn: QueryFunction<TaskDetailReading, TaskDetailQueryKey> | SkipToken;
}> {
  const queryKey: TaskDetailQueryKey = ["work", "task", task === null ? "none" : workTaskRowId(task), task?.claimGeneration ?? null];
  return {
    queryKey,
    queryFn: task === null
      ? skipToken
      : async () => ({ detail: await api.getTask(task.task.id), outdated: false }),
  };
}

/**
 * Marks the kept reading as outdated until the task has been read again.
 *
 * The mark is part of the cached reading, so it lasts as long as what it is about, whichever task or page is shown: a
 * failed reading leaves both, and only a successful one replaces both. A reading under way may have been answered
 * before the refusal. The library drops a cancelled reading's late answer, so whatever succeeds from here on started later.
 */
export function outdateTaskDetail(client: QueryClient, queryKey: TaskDetailQueryKey): void {
  void client.cancelQueries({ queryKey, exact: true });
  client.setQueryData<TaskDetailReading>(queryKey, (reading) => reading && { ...reading, outdated: true });
}

export const TaskDetailCurrentness = {
  Current: "current",
  Checking: "checking",
  Unconfirmed: "unconfirmed",
} as const;

export type TaskDetailCurrentness = typeof TaskDetailCurrentness[keyof typeof TaskDetailCurrentness];

export function taskDetailCurrentness(shown: TaskDetailReading, isReading: boolean): TaskDetailCurrentness {
  if (!shown.outdated) return TaskDetailCurrentness.Current;
  return isReading ? TaskDetailCurrentness.Checking : TaskDetailCurrentness.Unconfirmed;
}
