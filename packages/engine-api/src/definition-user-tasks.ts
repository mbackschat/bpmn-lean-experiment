/** What a definition says of its User Tasks and their open occurrences do not (`EngineUserTaskDetail`). */
import { MappingDialect, MultiInstanceOutputs, OutputContext, candidateSplit, elementActivity, elementHeader, valueSourceLiteral, workUser, type Mapping, type Program } from "@bpmn-lean/kernel";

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

/**
 * An entry whose value is kept nowhere as it was entered: whatever its task copies it to is written again behind that copy, and no
 * output parameter that only reads it writes another place. Told only where the outputs read the submission alone
 * (`OutputContext.Submission`), since elsewhere the entry stays as the variable of its name.
 */
export type EngineOverwrittenEntry = Readonly<{
  name: string;
  /** What each copy went to and which entry is copied there last, `null` where an output parameter writes it. */
  by: readonly Readonly<{ target: string; from: string | null }>[];
  /** Whether the task has an output parameter, whose expression could read the entry where the profile takes more than its plain name. */
  hasOutputParameter: boolean;
}>;

type AssignmentFact = "assignee" | "candidateUsers" | "candidateGroups" | "formKey";

export type EngineDefinitionUserTask = Readonly<{
  /** The element's identifier as its author wrote it, which an open occurrence names too. */
  elementId: string;
  /** What each open occurrence will say of its assignment and its form; a fact that an expression gives is left empty here. */
  written: Pick<EngineUserTaskDetail, AssignmentFact | "formFields">;
  /** The facts that an expression gives as the task opens. */
  computed: readonly AssignmentFact[];
  expectedEntries: EngineExpectedEntries | null;
  overwrittenEntries: readonly EngineOverwrittenEntry[];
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
      overwrittenEntries: program.options.outputContext === OutputContext.Submission ? overwrittenEntries(outputs, lastInto) : [],
    });
  }
  return [...tasks.values()];
}

/** `lastInto` has the place in `outputs` of the last one into each target. */
function overwrittenEntries(outputs: readonly Mapping[], lastInto: ReadonlyMap<string, number>): readonly EngineOverwrittenEntry[] {
  const hasOutputParameter = outputs.some(({ dialect }) => dialect === MappingDialect.IoParameter);
  return [...new Set(outputs.flatMap(({ sources }) => sources))].flatMap((name) => {
    const copies = outputs.filter(({ sources }) => sources.includes(name));
    // An output parameter with the plain name of the entry in its expression has the same source as the copy.
    const reads = new Set(copies.map(({ source }) => JSON.stringify(source)));
    if (outputs.some(({ source, target }, index) => lastInto.get(target) === index && reads.has(JSON.stringify(source)))) return [];
    const by = [...new Set(copies.map(({ target }) => target))].map((target) => {
      const { dialect, sources } = outputs[lastInto.get(target)!]!;
      return { target, from: dialect === MappingDialect.IoParameter ? null : sources[0] ?? null };
    });
    return [{ name, by, hasOutputParameter }];
  });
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
