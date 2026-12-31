/**
 * What a definition announces that a completion of a User Task needs (`definitionUserTasks`) against what the kernel does, over every
 * User Task that a discovered scenario opens: with a completion that brings nothing, one that brings every entry and one that lacks a
 * single entry, and with the copies it makes of what stands in for them. The platform tells a person by the announcement alone which
 * entries are missing and what is replaced by what, so one that says too little lets a completion fail without a reason, one that says
 * too much asks for an entry nobody needs or that the engine refuses.
 *
 * A completion with every entry is refused only by the task itself (`FailureTag.Rejected`), and every such refusal is a difference. A step
 * behind the task may fail with these entries, which are no real values; that rolls the completion back and says nothing of the task.
 *
 * Left out: a stand-in that an input of the task hides, which is tried where a scenario has it and is not required
 * (`platform/foundation/engine-gateway/test/task-without-form.test.ts` has such a task); population scenarios, whose instances run
 * beside others, and so a process called from another file; the types of the entries.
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

/** One text for each name, by which a copy made of it is known. */
const entryOf = (name: string): string => `the entry ${name}`;
const entries = (names: readonly string[]): JsonValue => [...names].sort().map((name) => ({ name, value: { kind: "string", value: entryOf(name) } }));

/** What the kernel makes of `state` when `action` is done at `task`. */
function acting(program: Program, state: State, task: Task, action: JsonValue): ReturnType<typeof step> {
  const { processInstanceId, element: elementId, activation } = task;
  const stimulus = firingStimulusFromJson({ kind: "command", commandId: "announced-entries-trial", occurrence: { processInstanceId, elementId, activation }, action });
  assert.ok(stimulus.ok, "an action at an open task decodes");
  return step(hooks, program, state, stimulus.value[1]);
}

/** With which code the kernel refuses to complete `task` with `names` alone, `null` where the task takes that. */
function refusal(program: Program, state: State, task: Task, names: readonly string[]): string | null {
  const outcome = acting(program, state, task, { kind: "completeUserTask", values: entries(names) });
  return !outcome.ok && outcome.failure.tag === FailureTag.Rejected ? outcome.failure.code : null;
}

/** The entries among `names` that a completion of `task` without values copies, and to where: `null` where a step behind it fails. */
function copied(program: Program, state: State, task: Task, names: readonly string[]): readonly string[] | null {
  const outcome = acting(program, state, task, { kind: "completeUserTask", values: [] });
  if (!outcome.ok) return null;
  const from = new Map(names.map((name) => [entryOf(name), name]));
  return outcome.value.journal.flatMap(({ writes = [] }) => writes.flatMap(({ name: to, value, source }) => {
    if (!("key" in source) || value === null || !("value" in value) || typeof value.value !== "string") return [];
    const { processInstanceId, element, activation } = source.key;
    const entry = isDeepStrictEqual([processInstanceId, element, activation], [task.processInstanceId, task.element, task.activation]) ? from.get(value.value) : undefined;
    return entry === undefined ? [] : [copyText(entry, to)];
  })).sort();
}

const copyText = (from: string, to: string): string => `${from} to ${to}`;

/** The elements that the model writes as User Tasks, told by the type each has in the source and not by what its work does. */
function writtenUserTasks(program: Program): readonly string[] {
  return [...new Set(program.elements.map(elementHeader).filter(({ sourceType }) => sourceType === "userTask").map(({ origin }) => origin.sourceId))].sort();
}

/** Whether the User Task that is published as `element` is the body of a loop. */
function isRepeated(program: Program, element: string): boolean {
  const written = program.elements.find((candidate) => elementHeader(candidate).origin.sourceId === element);
  const activity = written === undefined ? null : elementActivity(written);
  return activity !== null && activity[1].envelope.multiInstance !== null;
}

/**
 * In how many scopes, from the task's own outward to the root of its process instance, a variable has the name `name`, and whether the
 * task's own is among them, as where an input of the task has that name.
 */
function holders(state: State, task: Task, name: string): Readonly<{ count: number; isOwn: boolean }> {
  const item = itemList(state.openItems).find((open) => open.kind.tag === OpenKindTag.UserTask && open.element === task.element);
  if (item === undefined) return { count: 0, isOwn: false };
  const scopes = scopeList(state.scopes);
  const variables = variablesList(state.variables);
  const holds = (scope: typeof item.scope): boolean => variables.some(([id, bindings]) => id === scope && bindings.some(([key]) => key === name));
  const own = scopes.find((scope) => scope.calledInstance === null && isDeepStrictEqual(scope.occurrence, item.id.occurrence))?.id;
  let count = 0;
  let current = own ?? item.scope;
  for (let next: typeof current | null = current; next !== null; next = scopeParent(current)) {
    current = next;
    if (holds(current)) count += 1;
    if (scopes.some(({ id, calledInstance }) => id === current && calledInstance !== null)) break;
  }
  return { count, isOwn: own !== undefined && holds(own) };
}

test("a definition announces exactly the User Tasks that a scenario opens, the entries without which the engine refuses to complete each, and what stands in for them", {
  timeout: pipelineTestTimeoutMs(),
}, async (t) => {
  const differences: string[] = [];
  const opened = new Set<string>();
  const announced = new Set<string>();
  const trials = { nothingNeeded: 0, alwaysRefused: 0, standInMissing: 0, standInPresent: 0, standInCovered: 0, itemOfRepeatedTask: 0, copies: 0 };
  const notTried = { refused: 0, notAdmitted: 0 };
  /** The tasks whose copies are not known, because a step behind them fails. */
  const failingBehind: string[] = [];
  /** Compares what `task` announces with the kernel's answer in `state`, and tells which stand-ins are missing there. */
  const tried = (program: Program, state: State, id: Task, { expectedEntries: expected }: Announced, where: string): readonly string[] => {
    const names = expected?.names ?? [];
    const seen = taskValuesJson(program, state, id, names) as ReadonlyArray<Readonly<{ name: string }>> | null;
    assert.ok(seen !== null, `${where} is open`);
    const missing = names.filter((name) => !seen.some((value) => value.name === name));
    // Nothing, and all but one; where there is one name alone, these are the same.
    for (const given of [[], ...(names.length > 1 ? names.map((left) => names.filter((name) => name !== left)) : [])] as ReadonlyArray<readonly string[]>) {
      const isRefused = names.some((name) => !given.includes(name) && (expected?.standIns === null || missing.includes(name)));
      const code = refusal(program, state, id, given);
      if ((code === engineEntriesExpectedCode) !== isRefused) {
        differences.push(`${where} needs ${JSON.stringify(expected)}, sees ${JSON.stringify(seen)}, and the engine answers ${String(code)} to a completion with ${JSON.stringify(given)}`);
      }
    }
    const refusedWithAll = refusal(program, state, id, names);
    if (refusedWithAll !== null) differences.push(`${where} is refused with ${refusedWithAll} although it gets an entry for each of ${JSON.stringify(names)}`);
    if (expected === null) trials.nothingNeeded += 1;
    else if (expected.standIns === null) trials[isRepeated(program, id.element) ? "itemOfRepeatedTask" : "alwaysRefused"] += 1;
    else {
      assert.equal(String(program.options.submission), "installsVariables", `${where} shows a stand-in under the name of its entry`);
      trials[missing.length > 0 ? "standInMissing" : names.some((name) => holders(state, id, name).count > 1) ? "standInCovered" : "standInPresent"] += 1;
    }
    return missing;
  };
  /** Compares the copies that `task` announces with those the kernel makes of `state`, in which every entry stands. */
  const comparedCopies = (program: Program, state: State, id: Task, { expectedEntries }: Announced, where: string): void => {
    if (expectedEntries === null || expectedEntries.standIns === null) return;
    const { names, standIns } = expectedEntries;
    const made = copied(program, state, id, names);
    if (made === null) failingBehind.push(where);
    else {
      trials.copies += 1;
      const announcedCopies = standIns.map(({ from, to }) => copyText(from, to)).sort();
      if (!isDeepStrictEqual(announcedCopies, made)) differences.push(`${where} announces the copies ${JSON.stringify(announcedCopies)}, and the engine makes ${JSON.stringify(made)}`);
    }
    for (const { to, isCovered } of standIns) {
      if (holders(state, id, to).isOwn !== isCovered) differences.push(`${where} announces that an input of its own ${isCovered ? "covers" : "does not cover"} ${to}, which is not so`);
    }
  };
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const { document, relativePath } = scenario;
    const input = await scenarioKernelInput(relativePath, document.bpmn, document.profile);
    if (input.kind === "refused") {
      notTried.refused += 1;
      continue;
    }
    const decoded = decodeProgram(input.program);
    if (!decoded.ok || admit(decoded.value) !== null) {
      notTried.notAdmitted += 1;
      continue;
    }
    const program = decoded.value;
    const tasks = new Map(definitionUserTasks(program).map((task) => [task.elementId, task]));
    const place = (elementId: string): string => `${document.bpmn.relativePath} ${elementId}`;
    for (const elementId of tasks.keys()) announced.add(place(elementId));
    const written = writtenUserTasks(program);
    if (!isDeepStrictEqual([...tasks.keys()].sort(), written)) differences.push(`${relativePath} announces the User Tasks ${JSON.stringify([...tasks.keys()].sort())}, and its model writes ${JSON.stringify(written)}`);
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
        // Whether a variable can stand in is the profile's to say and not the announcement's, which may lack one that counts.
        if (task.expectedEntries === null || String(program.options.submission) !== "installsVariables") continue;
        // Scenarios seldom hold a stand-in, so the same task is tried again with each one set in the instance, by whose text a copy is known.
        const supplied = acting(program, state, id, { kind: "setVariables", values: entries(task.expectedEntries.names) });
        if (!supplied.ok || taskValuesJson(program, supplied.value, id, []) === null) {
          failingBehind.push(where);
          continue;
        }
        if (missing.length > 0) tried(program, supplied.value, id, task, `${where} with its stand-ins`);
        comparedCopies(program, supplied.value, id, task, `${where} with its stand-ins`);
      }
    }
  }
  assert.deepEqual(differences, []);
  t.diagnostic(`trials ${JSON.stringify(trials)}, not tried ${JSON.stringify({ ...notTried, failingBehind: failingBehind.length })}`);
  const never = [...announced].filter((task) => !opened.has(task)).sort();
  t.diagnostic(`${never.length} of ${announced.size} announced User Tasks are opened by no scenario and were not tried, the first: ${never.slice(0, 10).join("; ")}`);
  // Wrong copies of these tasks go unseen, so they stay the lesser part.
  assert.ok(failingBehind.length <= trials.copies, `a step fails behind ${failingBehind.length} tasks, and only the copies of ${trials.copies} were compared: ${failingBehind.join("; ")}`);
  for (const [kind, count] of Object.entries(trials)) assert.ok(count > 0 || kind === "standInCovered", `no scenario tries ${kind}`);
});
