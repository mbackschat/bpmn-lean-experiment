import type { PublicWorkTaskId } from "@bpmn-lean/platform-contracts";
import { guardedFailureReport } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport } from "@bpmn-lean/platform-recovery-runtime";

import type { ActorVisibleSystemWorkTask } from "./work-service.js";

export type ExpectedEntriesOptions = Readonly<{
  /** What the model says of a task: the values without which the engine refuses its completion, and whether variables of the instance stand in. */
  userTask(definition: Readonly<{ processId: string; version: number }>, elementId: string):
    Promise<Readonly<{ expectedEntries: Readonly<{ names: readonly string[]; fromInstance: boolean }> | null }> | null>;
  gateway: Readonly<{
    readWorkDetail(request: Readonly<{
      locator: string;
      hostingProcessInstanceId: string;
      taskId: PublicWorkTaskId;
      inputVariableNames: readonly string[];
    }>): Promise<
      | Readonly<{ status: "found"; detail: Readonly<{ inputVariables: readonly unknown[] }> }>
      | Readonly<{ status: "notFound" | "closed" | "unknown" | "unavailable" | "unreadable" }>
    >;
  }>;
  reportFailure: FailureReport;
}>;

/**
 * Whether the engine would refuse a completion of `task` without entries because its model expects some. A task of a called
 * Process is answered `false`, since nothing here names its definition, and so is one whose model cannot be read: the engine
 * then refuses by itself (`CompletionRefusalReason.EntriesExpected`).
 */
export function expectedEntries({ userTask, gateway, reportFailure }: ExpectedEntriesOptions): (task: ActorVisibleSystemWorkTask) => Promise<boolean> {
  const report = guardedFailureReport(reportFailure);
  return async ({ task: { id }, registration: { instance, locator } }) => {
    if (id.processInstanceId !== instance.processInstanceId) return false;
    try {
      const expected = (await userTask({ processId: instance.definition.processId, version: instance.definition.version }, id.elementId))?.expectedEntries ?? null;
      if (expected === null) return false;
      if (!expected.fromInstance) return true;
      const known = await gateway.readWorkDetail({
        locator, hostingProcessInstanceId: instance.processInstanceId, taskId: structuredClone(id), inputVariableNames: expected.names,
      });
      return known.status === "found" && known.detail.inputVariables.length < expected.names.length;
    } catch (error: unknown) {
      report(error);
      return false;
    }
  };
}
