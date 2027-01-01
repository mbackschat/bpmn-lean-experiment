import { candidateGroupOf } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

import { NotAdmittedError } from "./page-person.ts";
import { WorkApiError } from "./work-tasks-api.ts";

/** A task with the claim that an operator was shown, which is the only one they free it from. */
export type ClaimedTask = WorkTaskSnapshot["tasks"][number] & Readonly<{ claim: NonNullable<PublicWorkTask["claim"]> }>;

export function claimedTasksOf({ tasks }: WorkTaskSnapshot): readonly ClaimedTask[] {
  return tasks.flatMap((task) => task.claim === null ? [] : [{ ...task, claim: task.claim }]);
}

export const taskNameOf = ({ task }: PublicWorkTask): string => task.name ?? task.id.elementId;

/** Everybody who can claim the task once it is free. */
const colleaguesOf = (task: ClaimedTask): string => {
  const group = candidateGroupOf(task.task);
  return group === null ? "every member of the operations group" : `everybody in the group ${group}`;
};

export function freeQuestion(task: ClaimedTask): Readonly<{ title: string; consequences: readonly string[] }> {
  const holder = task.claim.actorId;
  return {
    title: `Free ${taskNameOf(task)}?`,
    consequences: [
      `${holder} holds this task: they claimed it, or the process model gave it to them. Once you free it, ${colleaguesOf(task)} can claim it, and ${holder} only if they belong there.`,
      `What ${holder} has entered but not sent stays on their own page alone. Nobody else sees it, and they can send it only if they claim the task.`,
      "The action history records that you freed the task, and whose claim you took away.",
    ],
  };
}

export const freedText = (task: ClaimedTask): string =>
  `${task.claim.actorId} no longer holds ${taskNameOf(task)}. Now ${colleaguesOf(task)} can claim it.`;

export function notFreedText(task: ClaimedTask, cause: unknown): string {
  const [name, holder] = [taskNameOf(task), task.claim.actorId];
  if (cause instanceof WorkApiError && (cause.code === "conflict" || cause.code === "notFound")) {
    return `This try changed nothing, as ${holder} no longer holds ${name} as this page showed it. You may have freed it already, or the task was done, given back or claimed again.`;
  }
  if (cause instanceof NotAdmittedError || (cause instanceof WorkApiError && cause.status < 500)) return cause.message;
  const message = cause instanceof Error ? cause.message : "Unknown platform failure";
  return `It is not known whether ${name} was freed: ${/[.!?]$/u.test(message) ? message : `${message}.`} Look at the list before you try again.`;
}
