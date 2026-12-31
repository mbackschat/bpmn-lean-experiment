/** What a definition says of its User Tasks and their open occurrences do not (`EngineUserTaskDetail`). */
import {
  MultiInstanceOutputs, OutputContext, candidateSplit, elementActivity, elementEnvelope, elementHeader, programElement, valueSourceLiteral, workUser, type Program,
} from "@bpmn-lean/kernel";
import { namesInSource } from "@bpmn-lean/kernel/admission";

import type { EngineUserTaskDetail } from "./open-waits.js";
import { outputOrigins, type OutputOrigin } from "./task-outputs.js";

/**
 * What a completion copies: the value under the name `from`, into `to`, whatever `to` holds. A `camunda:outputParameter` that passes an
 * entry on unchanged makes such a copy like a Data Output Association.
 */
export type EngineOutputCopy = Readonly<{
  from: string;
  to: string;
  /** Whether an input of the task has the name `to` too, so that the open task shows that input under it and not what is replaced. */
  isCovered: boolean;
}>;

/** What an output parameter computes into `to` from the entries `from`, all of them where nobody can tell which it reads. */
export type EngineComputedOutput = Readonly<{ to: string; from: readonly string[] }>;

/**
 * What the engine refuses a completion without values for (`engineEntriesExpectedCode`), `null` where it needs none: a value
 * for each of the `names`. Where `standIns` is no `null`, a variable of that name which the task sees stands in for the
 * value, these copies are made from it, and `computed` is computed from it. A name that neither has is needed all the same: another
 * output of the task writes the same target behind it, so its value goes nowhere. What a parameter writes that reads no entry is the
 * model's own and is announced nowhere.
 */
export type EngineExpectedEntries = Readonly<{
  names: readonly string[]; standIns: readonly EngineOutputCopy[] | null; computed: readonly EngineComputedOutput[];
}>;

/**
 * An entry whose value goes nowhere: no output that stays passes it on or computes from it, and it does not stay as a variable of its
 * name either.
 */
export type EngineLostEntry = Readonly<{ name: string; by: readonly EngineEntryTaker[] }>;

/** The part of the model that an entry is lost by. */
export type EngineEntryTaker =
  /** The last output into `target`: a copy of the entry `from`, `null` where an output parameter writes it. */
  | Readonly<{ kind: "output"; target: string; from: string | null }>
  /** An input parameter of the task has the entry's name, so the entry replaces that one's value and ends with the task. */
  | Readonly<{ kind: "taskInput" }>
  /** The same of the Sub-Process `elementId` around the task: the entry ends with that. */
  | Readonly<{ kind: "scopeInput"; elementId: string }>;

type AssignmentFact = "assignee" | "candidateUsers" | "candidateGroups" | "formKey";

export type EngineDefinitionUserTask = Readonly<{
  /** The element's identifier as its author wrote it, which an open occurrence names too. */
  elementId: string;
  /** What each open occurrence will say of its assignment and its form; a fact that an expression gives is left empty here. */
  written: Pick<EngineUserTaskDetail, AssignmentFact | "formFields">;
  /** The facts that an expression gives as the task opens. */
  computed: readonly AssignmentFact[];
  expectedEntries: EngineExpectedEntries | null;
  lostEntries: readonly EngineLostEntry[];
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
    const origins = outputOrigins(activity[1].envelope, program.options);
    const entries = [...new Set(outputs.flatMap(({ sources }) => sources))];
    const names = item === null ? entries : [item];
    const standsIn = item === null && program.options.outputContext === OutputContext.ActivityScope;
    tasks.set(elementId, {
      elementId,
      ...assignmentOf(user),
      expectedEntries: names.length === 0 ? null : {
        names,
        standIns: !standsIn ? null : [...origins].flatMap(([to, { passes }]) => passes === null || !names.includes(passes) ? []
          : [{ from: passes, to, isCovered: inputs.some(({ target }) => target === to) }]),
        computed: !standsIn ? [] : [...origins].flatMap(([to, { passes, reads, readsAny }]) => {
          const from = passes !== null ? [] : readsAny ? names : names.filter((name) => reads.includes(name));
          return from.length === 0 ? [] : [{ to, from }];
        }),
      },
      lostEntries: lostEntries(program, activity, [...new Set([...entries, ...user.form.fields.map(([key]) => key)])], origins),
    });
  }
  return [...tasks.values()];
}

/** Which of `entries` go nowhere as the given task is completed. */
function lostEntries(
  program: Program, [header, { envelope: { inputs, outputs } }]: NonNullable<ReturnType<typeof elementActivity>>, entries: readonly string[],
  origins: ReadonlyMap<string, OutputOrigin>,
): readonly EngineLostEntry[] {
  const lastInto = (target: string): EngineEntryTaker =>
    ({ kind: "output", target, from: outputs.findLast((output) => output.target === target)?.sources[0] ?? null });
  return entries.flatMap((name) => {
    if ([...origins.values()].some(({ reads, readsAny }) => readsAny || reads.includes(name))) return [];
    if (program.options.outputContext === OutputContext.Submission) {
      const targets = new Set(outputs.filter(({ sources }) => sources.includes(name)).map(({ target }) => target));
      return targets.size === 0 ? [] : [{ name, by: [...targets].map(lastInto) }];
    }
    // The entry is set like a variable of its name: it stays in the nearest scope that holds one, as in CIB
    // (`AbstractVariableScope#setVariable`), and an input parameter makes one there (`InputParameter#execute`).
    if (inputs.some(({ target }) => target === name)) return [{ name, by: [{ kind: "taskInput" }] }];
    if (origins.has(name)) return [{ name, by: [lastInto(name)] }];
    const holder = holderOf(program, header.parent, name);
    return holder === null ? [] : [{ name, by: [{ kind: "scopeInput", elementId: holder }] }];
  });
}

/** The nearest Sub-Process from `scope` outward with an input parameter `name`, `null` for none or for one whose outputs may read it. */
function holderOf(program: Program, scope: string | null, name: string): string | null {
  const element = scope === null ? null : programElement(program, scope);
  if (element === null) return null;
  const envelope = elementEnvelope(element);
  const { origin, parent } = elementHeader(element);
  if (envelope === null || !envelope.inputs.some(({ target }) => target === name)) return holderOf(program, parent, name);
  return envelope.outputs.some(({ source }) => { const { names, any } = namesInSource(source); return any || names.includes(name); }) ? null : origin.sourceId;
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
