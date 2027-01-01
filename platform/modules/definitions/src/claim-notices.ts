import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

/**
 * The tasks that nobody can claim in Tasks, each with the first reason found, those that only the operations group can claim, and those that
 * a person holds first, of which the group learns nothing until they are freed.
 * Of a task without a group the notice tells, by its `detail`, whether it names a person, who then holds it first.
 * That is no reason to refuse the file: other programs may complete them. Where an expression gives the reason, only the open
 * task tells whether it holds, so such a task is told as both.
 */
export function claimNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.flatMap(({ elementId, claimHindrance, namesNoGroup, namesPerson }) => {
    const whose = namesNoGroup ? [{ code: "platform.taskWithoutGroup", element: elementId, detail: namesPerson ? "assignee" : "candidateGroups" }]
      : namesPerson ? [{ code: "platform.taskForOnePerson", element: elementId, detail: "candidateGroups" }]
      : [];
    if (claimHindrance === null) return whose;
    const { reason, always } = claimHindrance;
    if (always) return [{ code: "platform.taskNotClaimable", element: elementId, detail: reason }];
    return [...whose, { code: "platform.taskPerhapsNotClaimable", element: elementId, detail: reason }];
  });
}
