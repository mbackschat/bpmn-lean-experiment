/** What a definition says of its User Tasks and their open occurrences do not (`EngineUserTaskDetail`). */
import {
  MultiInstanceOutputs, OutputContext, candidateSplit, elementActivity, elementHeader, endConditions, programElement, valueSourceLiteral, workUser, type Program,
} from "@bpmn-lean/kernel";
import { namesInExpression, namesInSource } from "@bpmn-lean/kernel/admission";

import { endOf, holderOf, mayRead, outermost } from "./entry-ends.js";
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
 * An entry that does not stay in the instance: no output that stays passes it on or computes from it to where it stays, nor does it stay
 * as a variable of its name. Which way the instance goes is not asked: an entry that is read in one branch alone counts as read.
 */
export type EngineLostEntry = Readonly<{
  name: string;
  by: readonly EngineEntryTaker[];
  /** What may still read it as the Activity ends that it ends with. Where that is a Sub-Process, the steps inside may too. */
  readBy: readonly EngineEntryReader[];
}>;

/** The part of the model that an entry ends by. */
export type EngineEntryTaker =
  /** The last output of the task into `target`: a copy of the entry `from`, `null` where an output parameter writes it. */
  | Readonly<{ kind: "output"; target: string; from: string | null }>
  /**
   * The Activity, `null` for the task and else the Sub-Process `scope` around it, has an input parameter `name`, or its loop calls its
   * element so. The entry, set or passed on under that name, replaces that value and ends with the Activity or the round.
   */
  | Readonly<{ kind: "input" | "loopElement"; scope: string | null; name: string }>;

/** A condition on a flow leaving the Activity, the one that ends its loop, or that of a Conditional Event. */
export type EngineEntryReader = "flowCondition" | "loopCondition" | "conditionalEvent";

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
  /**
   * The form fields named like a counter of the loop `loop`, the task or a Sub-Process around it, which the entry would replace: the engine
   * takes no completion that changes one (`multiInstance.resultShadowsInstance`, CIB-LIM-0020), but one that leaves the name out.
   */
  counterFields: readonly Readonly<{ name: string; loop: string }>[];
  /**
   * The names of no Data Output that an output parameter reads although it reads the completion alone, so that the engine takes no completion
   * without a value for each.
   */
  undeclaredReads: readonly Readonly<{ name: string; target: string }>[];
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
    const readsScope = program.options.outputContext === OutputContext.ActivityScope;
    const undeclaredReads = item !== null || readsScope ? [] : outputs.flatMap(({ target, source }) =>
      namesInSource(source).names.filter((name) => !entries.includes(name)).map((name) => ({ name, target })));
    const names = item === null ? [...new Set([...entries, ...undeclaredReads.map(({ name }) => name)])] : [item];
    const standsIn = item === null && readsScope;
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
      counterFields: user.form.fields.flatMap(([name]) => {
        const held = holderOf(program, elementHeader(element).id, name);
        return held?.holding === "loopCounter" ? [{ name, loop: elementHeader(held.element).origin.sourceId }] : [];
      }),
      undeclaredReads,
    });
  }
  return [...tasks.values()];
}

/** Which of `entries` do not stay once the given task is completed. */
function lostEntries(
  program: Program, [{ id, parent }, { envelope: { outputs } }]: NonNullable<ReturnType<typeof elementActivity>>, entries: readonly string[],
  origins: ReadonlyMap<string, OutputOrigin>,
): readonly EngineLostEntry[] {
  const lastInto = (target: string): EngineEntryTaker =>
    ({ kind: "output", target, from: outputs.findLast((output) => output.target === target)?.sources[0] ?? null });
  const installs = program.options.outputContext === OutputContext.ActivityScope;
  return entries.flatMap((name): readonly EngineLostEntry[] => {
    const passed = [...origins].filter(([, origin]) => mayRead(origin, name)).map(([target]) => endOf(program, parent, target));
    if (!installs && passed.length === 0) {
      const targets = new Set(outputs.filter(({ sources }) => sources.includes(name)).map(({ target }) => target));
      return targets.size === 0 ? [] : [{ name, by: [...targets].map(lastInto), readBy: [] }];
    }
    // Under its own name the entry ends with the task where that holds the name, or where an output writes it: one that reads the entry
    // counts among those that pass it on.
    const own = installs ? holderOf(program, id, name) : null;
    const isTasks = own !== null && elementHeader(own.element).id === id;
    const isOverwritten = installs && !isTasks && origins.has(name);
    const ends = [...passed, ...!installs || isTasks || isOverwritten ? [] : [endOf(program, parent, name)]];
    if (ends.includes(null)) return [];
    const end = ends.length === 0 ? null : outermost(program, ends);
    if (end !== null) {
      return [{ name, by: [{ kind: end.holding, scope: elementHeader(programElement(program, end.holder)!).origin.sourceId, name: end.name }],
        readBy: readersOf(program, end.holder, end.name, false) }];
    }
    if (isOverwritten) return [{ name, by: [lastInto(name)], readBy: readersOf(program, id, name, true) }];
    return own?.holding === "input" || own?.holding === "loopElement"
      ? [{ name, by: [{ kind: own.holding, scope: null, name }], readBy: readersOf(program, id, name, false) }] : [];
  });
}

/** What may read `name` as the Activity `id` ends; a Conditional Event outside it does only where the value was set outside it. */
function readersOf(program: Program, id: Parameters<typeof endConditions>[1], name: string, isSetOutside: boolean): readonly EngineEntryReader[] {
  const { flows, loop, events } = endConditions(program, id);
  const reads = (expression: typeof flows[number]): boolean => { const { any, names } = namesInExpression(expression); return any || names.includes(name); };
  const readers: readonly (readonly [EngineEntryReader, typeof flows])[] =
    [["flowCondition", flows], ["loopCondition", loop], ["conditionalEvent", isSetOutside ? events : []]];
  return readers.filter(([, conditions]) => conditions.some(reads)).map(([reader]) => reader);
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
