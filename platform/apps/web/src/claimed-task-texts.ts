import type { PublicWorkTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { NotAdmittedError } from "./page-person.ts";
import { WorkApiError } from "./work-tasks-api.ts";

/** A task with the claim that an operator was shown, which is the only one they free it from. */
export type ClaimedTask = WorkTaskSnapshot["tasks"][number] & Readonly<{ claim: NonNullable<PublicWorkTask["claim"]> }>;

export function claimedTasksOf({ tasks }: WorkTaskSnapshot): readonly ClaimedTask[] {
  return tasks.flatMap((task) => task.claim === null ? [] : [{ ...task, claim: task.claim }]);
}

export const taskNameOf = ({ task }: PublicWorkTask): string => task.name ?? task.id.elementId;
export const groupOf = ({ task }: PublicWorkTask): string | undefined => task.metadata?.assignment.candidates[0].id;

/** Everybody who can claim the task once it is free. */
const colleaguesOf = (task: ClaimedTask): string => {
  const group = groupOf(task);
  return group === undefined ? "everybody who may work on it" : `everybody in the group ${group}`;
};

export function freeQuestion(task: ClaimedTask): Readonly<{ title: string; consequences: readonly string[] }> {
  const holder = task.claim.actorId;
  return {
    title: `Free ${taskNameOf(task)}?`,
    consequences: [
      `${holder} has claimed this task. Once you free it, ${colleaguesOf(task)} can claim it, ${holder} too.`,
      `What ${holder} has entered but not sent stays on their own page alone. Nobody else sees it, and they can send it only if they claim the task again.`,
      "The action history records that you freed the task, and whose claim you took away.",
    ],
  };
}

export const freedText = (task: ClaimedTask): string =>
  `${taskNameOf(task)} is no longer claimed by ${task.claim.actorId}. Now ${colleaguesOf(task)} can claim it.`;

export function notFreedText(task: ClaimedTask, cause: unknown): string {
  const [name, holder] = [taskNameOf(task), task.claim.actorId];
  if (cause instanceof WorkApiError && (cause.code === "conflict" || cause.code === "notFound")) {
    return `Nothing was changed: ${holder} no longer holds ${name} as this page showed it. The task may be done, given back or claimed again.`;
  }
  if (cause instanceof NotAdmittedError || (cause instanceof WorkApiError && cause.status < 500)) return cause.message;
  const message = cause instanceof Error ? cause.message : "Unknown platform failure";
  return `It is not known whether ${name} was freed: ${/[.!?]$/u.test(message) ? message : `${message}.`} Look at the list before you try again.`;
}
