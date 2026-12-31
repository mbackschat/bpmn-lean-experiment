/**
 * What a definition announces that a completion of a User Task needs (`definitionUserTasks`) against what the kernel does with a
 * completion that brings nothing, over every User Task that a discovered scenario opens. The platform tells a person by the
 * announcement alone which entries are missing, so one that says too little lets a completion fail without a reason, and one that
 * says too much asks for an entry nobody needs.
 *
 * Left out: a stand-in that an input of the task hides, which is tried where a scenario has it and is not required
 * (`platform/foundation/engine-gateway/test/task-without-form.test.ts` has such a task); population scenarios, whose instances run
 * beside others, and so a process called from another file; the value a stand-in brings, of which only the presence is compared
 * here; the types of the entries.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import {
  FailureTag, OpenKindTag, decodeProgram, elementActivity, elementHeader, firingStimulusFromJson, hooks, hostView, itemList,
  scopeList, scopeParent, step, taskValuesJson, variablesList, type JsonValue, type Program, type State,
} from "@bpmn-lean/kernel";
import { admit } from "@bpmn-lean/kernel/admission";

import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "../../differential/test/scenario-discovery.ts";

const { definitionUserTasks } = await import(new URL("../dist/definition-user-tasks.js", import.meta.url).href) as typeof import("../src/definition-user-tasks.js");
const { engineEntriesExpectedCode } = await import(new URL("../dist/completion-refusal.js", import.meta.url).href) as typeof import("../src/completion-refusal.js");

type Announced = ReturnType<typeof definitionUserTasks>[number];
type Task = ReturnType<typeof hostView>["openWaits"][number]["id"];

const entries = (names: readonly string[]): JsonValue => names.map((name) => ({ name, value: { kind: "string", value: "entry" } }));

/** What the kernel makes of `state` when `action` is done at `task`. */
function acting(program: Program, state: State, task: Task, action: JsonValue): ReturnType<typeof step> {
  const { processInstanceId, element: elementId, activation } = task;
  const stimulus = firingStimulusFromJson({ kind: "command", commandId: "announced-entries-trial", occurrence: { processInstanceId, elementId, activation }, action });
  assert.ok(stimulus.ok, "an action at an open task decodes");
  return step(hooks, program, state, stimulus.value[1]);
}

/** Whether the kernel refuses to complete `task` with `names` alone, because an output gets no value. */
function lacksEntries(program: Program, state: State, task: Task, names: readonly string[]): boolean {
  const outcome = acting(program, state, task, { kind: "completeUserTask", values: entries(names) });
  return !outcome.ok && outcome.failure.tag === FailureTag.Rejected && outcome.failure.code === engineEntriesExpectedCode;
}

/** Whether the User Task that is published as `element` is the body of a loop. */
function isRepeated(program: Program, element: string): boolean {
  const written = program.elements.find((candidate) => elementHeader(candidate).origin.sourceId === element);
  const activity = written === undefined ? null : elementActivity(written);
  return activity !== null && activity[1].envelope.multiInstance !== null;
}

/** In how many scopes, from the task's own outward to the root of its process instance, a variable has the name `name`. */
function holders(state: State, task: Task, name: string): number {
  const item = itemList(state.openItems).find((open) => open.kind.tag === OpenKindTag.UserTask && open.element === task.element);
  if (item === undefined) return 0;
  const scopes = scopeList(state.scopes);
  const variables = variablesList(state.variables);
  let held = 0;
  let current = scopes.find((scope) => scope.calledInstance === null && isDeepStrictEqual(scope.occurrence, item.id.occurrence))?.id ?? item.scope;
  for (let next: typeof current | null = current; next !== null; next = scopeParent(current)) {
    current = next;
    if (variables.some(([scope, bindings]) => scope === current && bindings.some(([key]) => key === name))) held += 1;
    if (scopes.some(({ id, calledInstance }) => id === current && calledInstance !== null)) break;
  }
  return held;
}

test("a definition announces exactly the entries without which the engine refuses to complete each User Task that a scenario opens", {
  timeout: pipelineTestTimeoutMs(),
}, async (t) => {
  const differences: string[] = [];
  const opened = new Set<string>();
  const announced = new Set<string>();
  const trials = { nothingNeeded: 0, alwaysRefused: 0, standInMissing: 0, standInPresent: 0, standInCovered: 0, itemOfRepeatedTask: 0 };
  /** Compares what `task` announces with the kernel's answer in `state`, and tells which stand-ins are missing there. */
  const tried = (program: Program, state: State, id: Task, { expectedEntries: expected }: Announced, where: string): readonly string[] => {
    const names = expected?.names ?? [];
    const seen = taskValuesJson(program, state, id, names) as ReadonlyArray<Readonly<{ name: string }>> | null;
    assert.ok(seen !== null, `${where} is open`);
    const missing = names.filter((name) => !seen.some((value) => value.name === name));
    const isRefused = expected !== null && (expected.standIns === null || missing.length > 0);
    if (lacksEntries(program, state, id, []) !== isRefused) {
      differences.push(`${where} needs ${JSON.stringify(expected)}, sees ${JSON.stringify(seen)}, and the engine ${isRefused ? "takes" : "refuses"} a completion without entries`);
    }
    if (names.length > 0 && lacksEntries(program, state, id, names)) differences.push(`${where} is refused with an entry for each of ${JSON.stringify(names)}`);
    if (expected === null) trials.nothingNeeded += 1;
    else if (expected.standIns === null) trials[isRepeated(program, id.element) ? "itemOfRepeatedTask" : "alwaysRefused"] += 1;
    else {
      assert.equal(String(program.options.submission), "installsVariables", `${where} shows a stand-in under the name of its entry`);
      trials[missing.length > 0 ? "standInMissing" : names.some((name) => holders(state, id, name) > 1) ? "standInCovered" : "standInPresent"] += 1;
    }
    return missing;
  };
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const { document, relativePath } = scenario;
    const input = await scenarioKernelInput(relativePath, document.bpmn, document.profile);
    if (input.kind === "refused") continue;
    const decoded = decodeProgram(input.program);
    if (!decoded.ok || admit(decoded.value) !== null) continue;
    const program = decoded.value;
    const tasks = new Map(definitionUserTasks(program).map((task) => [task.elementId, task]));
    const place = (elementId: string): string => `${document.bpmn.relativePath} ${elementId}`;
    for (const elementId of tasks.keys()) announced.add(place(elementId));
    let state: State | null = null;
    for (const item of document.stimuli) {
      const stimulus = firingStimulusFromJson(item);
      if (!stimulus.ok) break;
      const [command, firing] = stimulus.value;
      const outcome = step(hooks, program, state, firing);
      if (!outcome.ok) continue;
      state = outcome.value;
      for (const { id, view } of hostView(program, state).openWaits) {
        if (view.userTask === null) continue;
        const where = `${relativePath} after ${command}: ${id.element}`;
        const task = tasks.get(id.element);
        if (task === undefined) {
          differences.push(`${where} is announced by no definition`);
          continue;
        }
        opened.add(place(id.element));
        const missing = tried(program, state, id, task, where);
        if (missing.length === 0 || !task.expectedEntries?.standIns) continue;
        // Scenarios seldom hold a stand-in, so the same task is tried again with each one it lacks set in the instance.
        const supplied = acting(program, state, id, { kind: "setVariables", values: entries(missing) });
        if (supplied.ok && taskValuesJson(program, supplied.value, id, []) !== null) tried(program, supplied.value, id, task, `${where} with its stand-ins`);
      }
    }
  }
  assert.deepEqual(differences, []);
  t.diagnostic(`trials ${JSON.stringify(trials)}`);
  const never = [...announced].filter((task) => !opened.has(task)).sort();
  t.diagnostic(`${never.length} of ${announced.size} announced User Tasks are opened by no scenario and were not tried, the first: ${never.slice(0, 10).join("; ")}`);
  for (const [kind, count] of Object.entries(trials)) assert.ok(count > 0 || kind === "standInCovered", `no scenario tries ${kind}`);
});
