/** Which values the outputs of an open User Task need and do not find, for the answer to a completion that was refused for it. */
import { OutputContext, decodeProgram, elementActivity, elementHeader, workUser, type Program } from "@bpmn-lean/kernel";
import { namesInSource } from "@bpmn-lean/kernel/admission";

import type { EngineOccurrenceId } from "./common.js";
import { engineDeployment, registeredProgram } from "./definition-deployment.js";
import { reportUnanswered, type EngineHost } from "./host.js";
import { engineBindings } from "./open-waits.js";
import { ObservedKind, confirmationLimitMs, observeProcess, within } from "./process-observation.js";
import type { EngineProcessLocator } from "./process-locator.js";
import { instanceDeployment } from "./start-dispatch.js";

/**
 * The names that the outputs of `taskId` read whatever way their expressions take, that `given` lacks and, where a variable can stand in,
 * that the task sees none of. Empty where none is missing, and where that cannot be told: the outputs run before any later step, so a name
 * told here is why the completion failed. The state is read after the refusal, which changed nothing.
 */
export async function missingEntries(
  host: EngineHost, locator: EngineProcessLocator, hostingProcessInstanceId: string, taskId: EngineOccurrenceId, given: readonly string[],
): Promise<readonly string[]> {
  try {
    return await within(confirmationLimitMs, (async () => {
      const program = await programOf(host, locator);
      const needed = program === null ? [] : neededNames(program, taskId.elementId);
      const names = needed.filter((name) => !given.includes(name));
      if (program === null || names.length === 0) return [];
      const observed = await observeProcess(host, locator, hostingProcessInstanceId, { task: taskId, names });
      if (observed.kind !== ObservedKind.Running || observed.values === null) return [];
      if (program.options.outputContext === OutputContext.Submission) return names;
      const seen = engineBindings(observed.values, "values").map(({ name }) => name);
      return names.filter((name) => !seen.includes(name));
    })());
  } catch (error) {
    reportUnanswered(host, error);
    return [];
  }
}

async function programOf(host: EngineHost, locator: EngineProcessLocator): Promise<Program | null> {
  const started = await instanceDeployment(host, locator);
  if (started === null) return null;
  const deployment = typeof started === "number" ? { deploymentId: started } : await engineDeployment(host, started);
  const registered = "code" in deployment ? null : await registeredProgram(host, deployment.deploymentId);
  const decoded = registered === null ? null : decodeProgram(registered.program);
  return decoded?.ok === true ? decoded.value : null;
}

/** Of several tasks with one identifier, each in a file of its own, only what all of them need. */
function neededNames(program: Program, elementId: string): readonly string[] {
  const needs = program.elements.flatMap((element) => {
    const activity = elementActivity(element);
    if (activity === null || workUser(activity[1].work) === null || elementHeader(element).origin.sourceId !== elementId) return [];
    const { outputs, multiInstance } = activity[1].envelope;
    // An instance of a loop with an output data item gives that one alone (`definitionUserTasks`).
    if (outputs.length === 0 || multiInstance !== null) return [[]];
    const readsWritten = program.options.outputContext === OutputContext.ActivityScope;
    const written = new Set<string>();
    return [outputs.flatMap(({ target, source }) => {
      const found = namesInSource(source).needed.filter((name) => !readsWritten || !written.has(name));
      written.add(target);
      return found;
    })];
  });
  const [first = [], ...others] = needs;
  return [...new Set(first)].filter((name) => others.every((other) => other.includes(name)));
}
