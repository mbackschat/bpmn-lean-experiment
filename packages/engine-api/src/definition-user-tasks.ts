/** What a definition says of its User Tasks and their open occurrences do not (`EngineUserTaskDetail`). */
import { MultiInstanceOutputs, OutputContext, candidateSplit, elementActivity, elementHeader, valueSourceLiteral, workUser, type Program } from "@bpmn-lean/kernel";

import type { EngineUserTaskDetail } from "./open-waits.js";

/**
 * What a completion copies: the value under the name `from`, into `to`, whatever `to` holds. What a `camunda:outputParameter` writes
 * is the model's own computation and is announced nowhere, also where its expression only reads an entry.
 */
export type EngineOutputCopy = Readonly<{
  from: string;
  to: string;
  /** Whether an input of the task has the name `to` too, so that the open task shows that input under it and not what is replaced. */
  isCovered: boolean;
}>;

/**
 * What the engine refuses a completion without values for (`engineEntriesExpectedCode`), `null` where it needs none: a value
 * for each of the `names`. Where `standIns` is no `null`, a variable of that name which the task sees stands in for the
 * value, and these copies are made from it. A name that none of them comes `from` is needed all the same: another output of the
 * task writes the same target behind it, so its value is copied nowhere.
 */
export type EngineExpectedEntries = Readonly<{ names: readonly string[]; standIns: readonly EngineOutputCopy[] | null }>;

type AssignmentFact = "assignee" | "candidateUsers" | "candidateGroups" | "formKey";

export type EngineDefinitionUserTask = Readonly<{
  /** The element's identifier as its author wrote it, which an open occurrence names too. */
  elementId: string;
  /** What each open occurrence will say of its assignment and its form; a fact that an expression gives is left empty here. */
  written: Pick<EngineUserTaskDetail, AssignmentFact | "formFields">;
  /** The facts that an expression gives as the task opens. */
  computed: readonly AssignmentFact[];
  expectedEntries: EngineExpectedEntries | null;
}>;

/** Each User Task of the document once, in the program's order. */
export function definitionUserTasks(program: Program): readonly EngineDefinitionUserTask[] {
  const tasks = new Map<string, EngineDefinitionUserTask>();
  for (const element of program.elements) {
    const activity = elementActivity(element);
    const user = activity === null ? null : workUser(activity[1].work);
    if (activity === null || user === null) continue;
    const { inputs, outputs, multiInstance } = activity[1].envelope;
    const elementId = elementHeader(element).origin.sourceId;
    // An instance of a loop with an output data item submits exactly that one, whatever the scope holds, but only where the
    // profile reads it (`submittedItem` in the kernel's `feature/work.ts`, CIB-LIM-0001).
    const item = program.options.multiInstanceOutputs === MultiInstanceOutputs.Aggregates ? multiInstance?.outputDataItem ?? null : null;
    // Of several outputs with one target the last stays, whatever the instance holds (`lastWrites` in the kernel's `hooks.ts`): one
    // whose value cannot be computed fails the completion as a whole, and a null is written like any value.
    const lastInto = new Map(outputs.map(({ target }, index) => [target, index]));
    const copies = outputs.flatMap(({ sources, target }, index) => lastInto.get(target) !== index ? []
      : sources.map((from) => ({ from, to: target, isCovered: inputs.some((input) => input.target === target) })));
    const names = item === null ? [...new Set(outputs.flatMap(({ sources }) => sources))] : [item];
    tasks.set(elementId, {
      elementId,
      ...assignmentOf(user),
      expectedEntries: names.length === 0 ? null
        : { names, standIns: item === null && program.options.outputContext === OutputContext.ActivityScope ? copies : null },
    });
  }
  return [...tasks.values()];
}

function assignmentOf({ assignee, candidateUsers, candidateGroups, form }: NonNullable<ReturnType<typeof workUser>>): Pick<EngineDefinitionUserTask, "written" | "computed"> {
  const sources = { assignee: [assignee], candidateUsers, candidateGroups, formKey: [form.key] };
  const identifiers = (entries: typeof candidateUsers) => entries.flatMap((entry) => {
    const text = valueSourceLiteral(entry);
    return text === null ? [] : candidateSplit(text);
  });
  return {
    written: {
      assignee: assignee && valueSourceLiteral(assignee),
      candidateUsers: identifiers(candidateUsers),
      candidateGroups: identifiers(candidateGroups),
      formKey: form.key && valueSourceLiteral(form.key),
      formFields: form.fields.map(([key, type]) => ({ key, type })),
    },
    computed: (Object.keys(sources) as AssignmentFact[]).filter((fact) =>
      sources[fact].some((source) => source !== null && valueSourceLiteral(source) === null)),
  };
}
