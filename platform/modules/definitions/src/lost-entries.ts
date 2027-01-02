import type { HumanTaskCatalogV1 } from "@bpmn-lean/platform-contracts";
import type { DefinitionUserTask } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionDiagnostic, DefinitionNotice } from "./contracts.js";

type LostEntry = DefinitionUserTask["lostEntries"][number];

const listed = new Intl.ListFormat("en");

/**
 * Each entry of a task that does not stay, each value that a completion needs although the task declares none of that name, and each form
 * field that no completion can bring: of a stored version too whose form a deployment would refuse by now.
 */
export function lostEntryNotices(tasks: readonly DefinitionUserTask[]): readonly DefinitionNotice[] {
  return tasks.flatMap(({ elementId, lostEntries, undeclaredReads, counterFields }) => [
    ...lostEntries.map((entry) => ({ code: "platform.entryNotKept", element: elementId, detail: `what is entered for ${entry.name} ${fate(entry)}.` })),
    ...undeclaredReads.map(({ name, target }) => ({
      code: "platform.entryNotDeclared", element: elementId,
      detail: `its output parameter for ${target} reads ${name}, which is no Data Output of the task. Nobody can complete it in Tasks: the engine takes only a completion that brings a value for ${name}, which another program can send.`,
    })),
    ...counterFields.map((field) => ({ code: counterFieldCode, element: elementId, detail: counterFieldText(field) })),
  ]);
}

/**
 * Why a form of `catalog` cannot be used as it is, `null` where the value of each field and the chosen action go somewhere. What is
 * refused is lost for certain, whatever the action: no condition reads an entry under the standard, which is no variable there, and an
 * output parameter that computes from one is refused by the engine (`mapping.expression`, `mapping.structuredParameter`). A form gives values
 * for the Data Outputs alone, so one whose task needs another name could never be completed.
 */
export function lostFieldRefusal(catalog: HumanTaskCatalogV1 | null, tasks: readonly DefinitionUserTask[]): string | null {
  for (const { elementId, form } of catalog?.tasks ?? []) {
    const task = tasks.find((candidate) => candidate.elementId === elementId);
    const [undeclared] = task?.undeclaredReads ?? [];
    if (undeclared !== undefined) {
      return `The form of User Task ${elementId} could never be completed: the output parameter of the task for ${undeclared.target} reads ${undeclared.name}, which is no Data Output of the task, and an output reads nothing else. ` +
        "Remove the output parameter, or let it read a Data Output.";
    }
    for (const lost of task?.lostEntries ?? []) {
      const isField = form.fields.some(({ key }) => key === lost.name);
      if (!isField && lost.name !== form.resolutionVariable || !isUnread(lost)) continue;
      const what = isField ? `has the field ${lost.name}, and what a person enters there` : `gives the chosen action to ${lost.name}, and that`;
      const isByParameter = lost.by.some((by) => by.kind === "output" && by.from === null);
      return `The form of User Task ${elementId} ${what} ${fate(lost)}. ` +
        (isByParameter ? "Remove the output parameter, or let it write another item." : `Give ${isField ? "the field" : "the action"} one item of its own.`);
    }
  }
  return null;
}

/** The form fields that no completion can bring, because the entry would replace a counter by which a loop runs. */
export function counterFieldRefusals(tasks: readonly DefinitionUserTask[]): readonly DefinitionDiagnostic[] {
  return tasks.flatMap(({ elementId, counterFields }) => counterFields.map((field) => ({
    code: counterFieldCode, element: elementId, evidence: `User Task ${elementId}: ${counterFieldText(field)} Give the field another name.`,
  })));
}

const counterFieldCode = "platform.fieldNamedLikeLoopCounter";
const counterFieldText = ({ name, loop }: DefinitionUserTask["counterFields"][number]): string =>
  `its form has the field ${name}. The loop of ${loop} counts under that name, and the engine takes no entry in its place, so the task can never be completed with the form.`;

/** Whether nothing of the model can read the entry any more. Steps inside a Sub-Process may read one that ends with it. */
function isUnread({ by, readBy }: LostEntry): boolean {
  return readBy.length === 0 && by.every((taker) => taker.kind === "output" || taker.scope === null);
}

const readerNames: Readonly<Record<LostEntry["readBy"][number], string>> = {
  flowCondition: "the conditions on the flows leaving the task", loopCondition: "the condition that ends the loop", conditionalEvent: "Conditional Events",
};

/** What becomes of an entry, and by what. */
function fate(entry: LostEntry): string {
  const reasons = listed.format(entry.by.map((taker) => reason(entry.name, taker)));
  if (isUnread(entry)) return `is lost, because ${reasons}`;
  const readers = entry.readBy.map((reader) => readerNames[reader]);
  const [around] = entry.by;
  if (around === undefined || around.kind === "output" || around.scope === null) {
    return `ends with ${around?.kind === "loopElement" ? "that round of the task" : "the task"}, because ${reasons}; only ${listed.format(readers)} can still read it`;
  }
  const isRound = around.kind === "loopElement";
  const inside = [`steps inside ${isRound ? "that round" : "it"}`, ...readers.map((reader) => reader.replace("leaving the task", "leaving it"))];
  return `ends with ${isRound ? "that round of " : ""}the Sub-Process ${around.scope}, because ${reasons}; only ${listed.format(inside)} can use it`;
}

function reason(entry: string, taker: LostEntry["by"][number]): string {
  if (taker.kind === "output") {
    return taker.from === null ? `an output parameter of the task writes ${taker.target} after it` : `the task copies ${taker.from} to ${taker.target} after it`;
  }
  const holder = taker.scope === null ? "of the task" : "there";
  const name = taker.name === entry ? "the same name" : `the name ${taker.name}, under which it is passed on`;
  return taker.kind === "input" ? `an input parameter ${holder} has ${name}, and no output parameter ${holder} passes the value on`
    : `the loop ${holder} gives its element ${name}`;
}
