/** What a definition says of its User Tasks and their open occurrences do not (`EngineUserTaskDetail`). */
import { OutputContext, elementActivity, elementHeader, workUser, type Program } from "@bpmn-lean/kernel";

/**
 * What the engine refuses a completion without values for (`engineEntriesExpectedCode`), `null` where it needs none: a value
 * for each of the `names`, which it also takes from the instance's own variables where `fromInstance` says so.
 */
export type EngineExpectedEntries = Readonly<{ names: readonly string[]; fromInstance: boolean }>;

export type EngineDefinitionUserTask = Readonly<{
  /** The element's identifier as its author wrote it, which an open occurrence names too. */
  elementId: string;
  /** Whether it names a candidate group, as a text or an expression. */
  namesGroup: boolean;
  expectedEntries: EngineExpectedEntries | null;
}>;

/** Each User Task of the document once, in the program's order. */
export function definitionUserTasks(program: Program): readonly EngineDefinitionUserTask[] {
  const tasks = new Map<string, EngineDefinitionUserTask>();
  for (const element of program.elements) {
    const activity = elementActivity(element);
    const user = activity === null ? null : workUser(activity[1].work);
    if (activity === null || user === null) continue;
    const { outputs, multiInstance } = activity[1].envelope;
    const elementId = elementHeader(element).origin.sourceId;
    // An instance of a loop with an output data item submits exactly that one (`feature/work.ts`), whatever the scope holds.
    const item = multiInstance?.outputDataItem ?? null;
    const names = item === null ? [...new Set(outputs.flatMap(({ sources }) => sources))] : [item];
    tasks.set(elementId, {
      elementId,
      namesGroup: user.candidateGroups.length > 0,
      expectedEntries: names.length === 0 ? null
        : { names, fromInstance: item === null && program.options.outputContext === OutputContext.ActivityScope },
    });
  }
  return [...tasks.values()];
}
