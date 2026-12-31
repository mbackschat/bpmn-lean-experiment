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
 * Why a form of `catalog` cannot be used as it is, `null` where the value of each field that every action shows goes somewhere. It is
 * certainly lost otherwise, beside an output parameter too, since none computes with an entry (`mapping.expression`). A field that some
 * action hides is judged by the projection (`keepsItsItem`), and what a parameter does to it is told by the notice alone.
 */
export function lostFieldRefusal(catalog: HumanTaskCatalogV1 | null, tasks: readonly DefinitionUserTask[]): string | null {
  for (const { elementId, form } of catalog?.tasks ?? []) {
    const lost = tasks.find((task) => task.elementId === elementId)?.overwrittenEntries
      .find(({ name }) => form.fields.some(({ key, visibleForActions }) => key === name &&
        (visibleForActions === "all" || form.actions.every(({ id }) => visibleForActions.includes(id)))));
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
