import { createHash } from "node:crypto";

import type { PublicEmptyCompletion, PublicTakenOverValue } from "@bpmn-lean/platform-contracts";
import { answerOrSilence } from "@bpmn-lean/platform-recovery-runtime";

import { publicFormValueOf } from "./engine-form-value.js";
import type { EngineInputVariable } from "./engine-form-value.js";
import { definitionOfTask } from "./human-task-catalog-reader.js";
import type { HumanTaskCatalogReader } from "./human-task-catalog-reader.js";
import { unreadableTasks, WorkTaskNeedsNotKnownError } from "./work-service.js";
import type { ActorVisibleSystemWorkTask } from "./work-service.js";
import type { WorkDetailGatewayPort } from "./work-task-detail-service.js";

export type EmptyCompletionOptions = Readonly<{
  /**
   * What the model says of a task: the values without which the engine refuses its completion, and, where variables that
   * the task sees stand in for them, what is then copied, which need not name each of them. `null` where nobody can tell, which
   * this reports itself.
   */
  userTask(definition: Readonly<{ processId: string; version: number }>, elementId: string): Promise<Readonly<{
    expectedEntries: Readonly<{
      names: readonly string[];
      standIns: readonly Readonly<{ from: string; to: string; isCovered: boolean }>[] | null;
      computed: readonly Readonly<{ to: string; from: readonly string[] }>[];
    }> | null;
  }> | null>;
  gateway: WorkDetailGatewayPort;
  catalogs: Pick<HumanTaskCatalogReader, "readCalledDefinition">;
}>;

/**
 * What completing `task` without entries means beyond its end, `undefined` where nothing. A task of a called process is judged
 * by the file that brought it. Nobody can tell of one whose process stands in the caller's own file, since nothing here names it; the
 * engine then refuses by itself where a value is missing (`CompletionRefusalReason.EntriesExpected`) and names it. Throws a `WorkTaskNeedsNotKnownError` while the engine or the store of
 * the definitions does not answer.
 */
export function emptyCompletion({ userTask, gateway, catalogs }: EmptyCompletionOptions): (task: ActorVisibleSystemWorkTask) => Promise<PublicEmptyCompletion | undefined> {
  return async ({ task, registration }) => {
    const { id, calledProcess } = task;
    const { instance, locator } = registration;
    const definition = await definitionOfTask(catalogs, instance, task).catch((cause: unknown) => { throw new WorkTaskNeedsNotKnownError(cause); });
    if (definition === null) return { kind: calledProcess === undefined ? "notKnown" : "calledVersionUnknown" };
    const described = await userTask({ processId: definition.processId, version: definition.version }, id.elementId);
    if (described === null) return { kind: "notKnown" };
    if (described.expectedEntries === null) return undefined;
    const { names, standIns, computed } = described.expectedEntries;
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
    const copiedNowhere = names.filter((name) => !standIns.some(({ from }) => from === name) && !computed.some(({ from }) => from.includes(name)));
    // The person is told no value of these, nor of what is computed from, so another one there changes nothing of what was told.
    const told = [...seen].filter(([name]) => standIns.some(({ from, to }) => name === from || name === to));
    return {
      kind: "takesOver", values: standIns.map((copy) => takenOver(copy, seen)), computed: computed.map(({ to }) => to), copiedNowhere,
      version: createHash("sha256").update(JSON.stringify([standIns, told])).digest("base64url").slice(0, 22),
    };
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
