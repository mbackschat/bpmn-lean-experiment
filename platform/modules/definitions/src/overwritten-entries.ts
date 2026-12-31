import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

type OverwrittenEntry = DefinitionUserTask["overwrittenEntries"][number];

/** Each entry that something else of its task writes over, of a stored version too whose form a deployment would refuse by now. */
export function overwrittenEntryNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.flatMap(({ elementId, overwrittenEntries }) => overwrittenEntries.map((entry) => ({
    code: "platform.entryNotKept",
    element: elementId,
    detail: `what is entered for ${entry.name} is not kept as such, because ${writers(entry)}.`,
  })));
}

/**
 * Why a form of `catalog` cannot be used as it is, `null` where each field's value goes somewhere. A task with an output parameter is
 * told of by the notice alone.
 */
export function lostFieldRefusal(catalog: HumanTaskCatalogV1 | null, tasks: readonly DefinitionUserTask[]): string | null {
  for (const { elementId, form } of catalog?.tasks ?? []) {
    const lost = tasks.find((task) => task.elementId === elementId)?.overwrittenEntries
      .find(({ name, hasOutputParameter }) => !hasOutputParameter && form.fields.some(({ key }) => key === name));
    if (lost !== undefined) {
      return `The form of User Task ${elementId} has the field ${lost.name}, and what a person enters there is lost, because ${writers(lost)}. ` +
        "Give the field one item of its own.";
    }
  }
  return null;
}

function writers({ by }: OverwrittenEntry): string {
  return new Intl.ListFormat("en").format(by.map(({ target, from }) =>
    from === null ? `an output parameter of the task writes ${target} after it` : `the task copies ${from} to ${target} after it`));
}
