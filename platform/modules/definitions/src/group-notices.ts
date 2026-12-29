import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

/**
 * The tasks that name no candidate group. Nobody can claim them in Tasks, however else the model assigns them. That is no
 * reason to refuse the file: other programs may complete them.
 */
export function groupNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.filter(({ namesGroup }) => !namesGroup)
    .map(({ elementId }) => ({ code: "platform.taskWithoutGroup", element: elementId, detail: "candidateGroups" }));
}
