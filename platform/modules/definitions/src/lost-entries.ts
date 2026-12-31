import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionNotice } from "./contracts.js";

type LostEntry = DefinitionUserTask["lostEntries"][number];

/** Each entry of a task that goes nowhere, of a stored version too whose form a deployment would refuse by now. */
export function lostEntryNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.flatMap(({ elementId, lostEntries }) => lostEntries.map((entry) => ({
    code: "platform.entryNotKept", element: elementId, detail: `what is entered for ${entry.name} is lost, because ${reasons(entry)}.`,
  })));
}

/**
 * Why a form of `catalog` cannot be used as it is, `null` where the value of each field and the chosen action go
 * somewhere. What is lost is so for certain, whatever the action, since no output parameter computes from an entry there
 * (`mapping.expression`, `mapping.structuredParameter`).
 */
export function lostFieldRefusal(catalog: HumanTaskCatalogV1 | null, tasks: readonly DefinitionUserTask[]): string | null {
  for (const { elementId, form } of catalog?.tasks ?? []) {
    for (const lost of tasks.find((task) => task.elementId === elementId)?.lostEntries ?? []) {
      const isField = form.fields.some(({ key }) => key === lost.name);
      if (!isField && lost.name !== form.resolutionVariable) continue;
      const what = isField ? `has the field ${lost.name}, and what a person enters there is lost` : `gives the chosen action to ${lost.name}, and that is lost`;
      const isByParameter = lost.by.some((by) => by.kind === "output" && by.from === null);
      return `The form of User Task ${elementId} ${what}, because ${reasons(lost)}. ` +
        (isByParameter ? "Remove the output parameter, or let it write another item." : `Give ${isField ? "the field" : "the action"} one item of its own.`);
    }
  }
  return null;
}

function reasons({ by }: LostEntry): string {
  return new Intl.ListFormat("en").format(by.map((taker) => {
    switch (taker.kind) {
      case "output":
        return taker.from === null ? `an output parameter of the task writes ${taker.target} after it` : `the task copies ${taker.from} to ${taker.target} after it`;
      case "taskInput":
        return "an input parameter of the task has the same name, so the value ends with the task, and no output parameter passes it on";
      case "scopeInput":
        return `an input parameter of the Sub-Process ${taker.elementId} has the same name, so the value ends with the Sub-Process, and no output parameter of it passes the value on`;
    }
  }));
}
