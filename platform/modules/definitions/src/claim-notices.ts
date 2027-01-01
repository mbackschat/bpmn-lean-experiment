import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

/**
 * The tasks that nobody can claim in Tasks, each with the first reason found, and those that only the operations group can claim.
 * Of a task without a group the notice tells, by its `detail`, whether it names a person, who then holds it first.
 * That is no reason to refuse the file: other programs may complete them. Where an expression gives the reason, only the open
 * task tells whether it holds, so a task without a group is told as both.
 */
export function claimNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.flatMap(({ elementId, claimHindrance, namesNoGroup, namesPerson }) => {
    const withoutGroup = namesNoGroup ? [{ code: "platform.taskWithoutGroup", element: elementId, detail: namesPerson ? "assignee" : "candidateGroups" }] : [];
    if (claimHindrance === null) return withoutGroup;
    const { reason, always } = claimHindrance;
    if (always) return [{ code: "platform.taskNotClaimable", element: elementId, detail: reason }];
    return [...withoutGroup, { code: "platform.taskPerhapsNotClaimable", element: elementId, detail: reason }];
  });
}
