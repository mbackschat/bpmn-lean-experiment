import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

/**
 * The tasks that nobody can claim in Tasks, each with the first reason found. That is no reason to refuse the file: other
 * programs may complete them. Where an expression gives the reason, only the open task tells whether it holds.
 */
export function claimNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.flatMap(({ elementId, claimHindrance }) => {
    if (claimHindrance === null) return [];
    const { reason, always } = claimHindrance;
    if (reason === "noGroup") return [{ code: "platform.taskWithoutGroup", element: elementId, detail: "candidateGroups" }];
    return [{ code: always ? "platform.taskNotClaimable" : "platform.taskPerhapsNotClaimable", element: elementId, detail: reason }];
  });
}
