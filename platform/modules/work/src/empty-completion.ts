import { createHash } from "node:crypto";

import type { PublicEmptyCompletion, PublicTakenOverValue } from "@bpmn-lean/platform-contracts";
import { answerOrSilence } from "@bpmn-lean/platform-recovery-runtime";

import { publicFormValueOf } from "./engine-form-value.js";
import type { EngineInputVariable } from "./engine-form-value.js";
import { unreadableTasks, WorkTaskNeedsNotKnownError } from "./work-service.js";
import type { ActorVisibleSystemWorkTask } from "./work-service.js";
import type { WorkDetailGatewayPort } from "./work-task-detail-service.js";

export type EmptyCompletionOptions = Readonly<{
  /**
   * What the model says of a task: the values without which the engine refuses its completion, and, where variables that
   * the task sees stand in for them, what is then copied. `null` where nobody can tell, which this reports itself.
   */
  userTask(definition: Readonly<{ processId: string; version: number }>, elementId: string): Promise<Readonly<{
    expectedEntries: Readonly<{
      names: readonly string[];
      standIns: readonly Readonly<{ from: string; to: string; isCovered: boolean }>[] | null;
    }> | null;
  }> | null>;
  gateway: WorkDetailGatewayPort;
}>;

/**
 * What completing `task` without entries means beyond its end, `undefined` where nothing. Nobody can tell of a task of a
 * called Process, since nothing here names its definition; the engine then refuses by itself where a value is missing
 * (`CompletionRefusalReason.EntriesExpected`). Throws a `WorkTaskNeedsNotKnownError` while the engine does not answer.
 */
export function emptyCompletion({ userTask, gateway }: EmptyCompletionOptions): (task: ActorVisibleSystemWorkTask) => Promise<PublicEmptyCompletion | undefined> {
  return async ({ task: { id }, registration }) => {
    const { instance, locator } = registration;
    if (id.processInstanceId !== instance.processInstanceId) return { kind: "notKnown" };
    const described = await userTask({ processId: instance.definition.processId, version: instance.definition.version }, id.elementId);
    if (described === null) return { kind: "notKnown" };
    if (described.expectedEntries === null) return undefined;
    const { names, standIns } = described.expectedEntries;
    if (standIns === null) return { kind: "refused" };
    const result = await answerOrSilence(async () => await gateway.readWorkDetail({
      locator, hostingProcessInstanceId: instance.processInstanceId, taskId: structuredClone(id),
      inputVariableNames: [...new Set([...names, ...standIns.map(({ to }) => to)])],
    })).catch((cause: unknown) => { throw new WorkTaskNeedsNotKnownError(cause); });
    if (result?.status === "unreadable") throw unreadableTasks(registration, result.cause);
    if (result?.status !== "found") throw new WorkTaskNeedsNotKnownError();
    const seen = new Map(result.detail.inputVariables.map(({ name, value }) => [name, value]));
    const [missing, ...alsoMissing] = names.filter((name) => !seen.has(name));
    if (missing !== undefined) return { kind: "missing", names: [missing, ...alsoMissing] };
    const [first, ...others] = standIns.map((copy) => takenOver(copy, seen));
    return first === undefined ? undefined
      : { kind: "takesOver", values: [first, ...others], version: createHash("sha256").update(JSON.stringify([standIns, [...seen]])).digest("base64url").slice(0, 22) };
  };
}

function takenOver(
  { from, to, isCovered }: Readonly<{ from: string; to: string; isCovered: boolean }>,
  seen: ReadonlyMap<string, EngineInputVariable["value"]>,
): PublicTakenOverValue {
  const replaced = seen.get(to);
  return {
    from,
    value: publicFormValueOf(seen.get(from)),
    to,
    replaced: isCovered ? { kind: "unsupported" } : replaced === undefined ? { kind: "absent" } : publicFormValueOf(replaced),
  };
}
