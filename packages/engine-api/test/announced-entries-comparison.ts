/** What a definition announces of its User Tasks (`definitionUserTasks`) against what the kernel does at an open one, trial by trial. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { isDeepStrictEqual } from "node:util";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { EngineProfile } from "@bpmn-lean/engine-api";
import {
  FailureTag, HaltTag, OpenKindTag, decodeProgram, elementActivity, elementHeader, firingStimulusFromJson, hooks, hostView, instanceText, itemList, occurrenceList, programElement,
  scopeList, scopeParent, step, taskValuesJson, variablesList, type JsonValue, type Program, type State,
} from "@bpmn-lean/kernel";

import { behindScope, cib, type AnnouncedModel, type TrialKind } from "./announced-entries-models.ts";
import { version } from "./caller-models.ts";
import { deployed, limits, testHost } from "./support.ts";

export const { definitionUserTasks } = await import(new URL("../dist/definition-user-tasks.js", import.meta.url).href) as typeof import("../src/definition-user-tasks.js");
const { engineEntriesExpectedCode } = await import(new URL("../dist/completion-refusal.js", import.meta.url).href) as typeof import("../src/completion-refusal.js");

export type Announced = ReturnType<typeof definitionUserTasks>[number];
export type OpenTask = ReturnType<typeof hostView>["openWaits"][number]["id"];

/** One text for each name, by which a copy made of it is known. */
const entryOf = (name: string): string => `the entry ${name}`;
export const entries = (names: readonly string[]): JsonValue => [...names].sort().map((name) => ({ name, value: { kind: "string", value: entryOf(name) } }));

/** What the kernel makes of `state` when `action` is done at `task`. */
export function acting(program: Program, state: State, task: OpenTask, action: JsonValue): ReturnType<typeof step> {
  const { processInstanceId, element: elementId, activation } = task;
  const stimulus = firingStimulusFromJson({ kind: "command", commandId: "announced-entries-trial", occurrence: { processInstanceId, elementId, activation }, action });
  assert.ok(stimulus.ok, "an action at an open task decodes");
  return step(hooks, program, state, stimulus.value[1]);
}

/** The identifier that the author of its file gave the element, which one carried from another file has under another one in the program. */
const writtenId = (program: Program, id: string): string | null => {
  const element = programElement(program, id);
  return element === null ? null : elementHeader(element).origin.sourceId;
};

/** With which code the kernel fails to complete `task` with `names` alone, `null` where it completes it, and whether the task itself refuses. */
function refusal(program: Program, state: State, task: OpenTask, names: readonly string[]): Readonly<{ code: string | null; isByTask: boolean }> {
  const outcome = acting(program, state, task, { kind: "completeUserTask", values: entries(names) });
  if (outcome.ok) return { code: null, isByTask: false };
  const failure = outcome.failure.tag === HaltTag.Located ? outcome.failure.failure : outcome.failure;
  return { code: "code" in failure ? failure.code : failure.tag, isByTask: outcome.failure.tag === FailureTag.Rejected };
}

/** What the kernel answers where an output parameter reads an entry that is missing: this comes before the refusal for the missing entry. */
const unknownVariable = "unknown-variable";

/** The names among `names` whose entry stands in `value`, alone or in something made of it. */
const entriesIn = (value: unknown, names: readonly string[]): readonly string[] => names.filter((name) => JSON.stringify(value ?? null).includes(entryOf(name)));

/**
 * What a completion of `task` without values makes of the entries among `names`: which it copies to where, and which stand in something
 * else that it writes. `null` where a step behind it fails.
 */
function copied(program: Program, state: State, task: OpenTask, names: readonly string[]): Readonly<{ copies: readonly string[]; computed: readonly string[] }> | null {
  const outcome = acting(program, state, task, { kind: "completeUserTask", values: [] });
  if (!outcome.ok) return null;
  const from = new Map(names.map((name) => [entryOf(name), name]));
  const made = outcome.value.journal.flatMap(({ writes = [] }) => writes.flatMap(({ name: to, value, source }) => {
    if (!("key" in source)) return [];
    const { processInstanceId, element, activation } = source.key;
    if (!isDeepStrictEqual([instanceText(processInstanceId), writtenId(program, element), activation], [task.processInstanceId, task.element, task.activation])) return [];
    const entry = value !== null && "value" in value && typeof value.value === "string" ? from.get(value.value) : undefined;
    return entry === undefined ? entriesIn(value, names).map((name) => ({ isCopy: false, text: copyText(name, to) })) : [{ isCopy: true, text: copyText(entry, to) }];
  }));
  const those = (isCopy: boolean) => made.filter((each) => each.isCopy === isCopy).map(({ text }) => text).sort();
  return { copies: those(true), computed: those(false) };
}

const copyText = (from: string, to: string): string => `${from} to ${to}`;

/** The elements that the model writes as User Tasks, told by the type each has in the source and not by what its work does. */
export function writtenUserTasks(program: Program): readonly string[] {
  return [...new Set(program.elements.map(elementHeader).filter(({ sourceType }) => sourceType === "userTask").map(({ origin }) => origin.sourceId))].sort();
}

/** Whether the User Task `element` is the body of a loop in `program`, that of its own file. */
function isRepeated(program: Program, element: string): boolean {
  const written = program.elements.find((candidate) => elementHeader(candidate).origin.sourceId === element);
  const activity = written === undefined ? null : elementActivity(written);
  return activity !== null && activity[1].envelope.multiInstance !== null;
}

/**
 * In how many scopes, from the task's own outward to the root of its process instance, a variable has the name `name`, and whether the
 * task's own is among them, as where an input of the task has that name.
 */
function holders(program: Program, state: State, task: OpenTask, name: string): Readonly<{ count: number; isOwn: boolean }> {
  const scopes = scopeList(state.scopes);
  /** The process instance that holds the scope `from`: the nearest called one from there outward, or the one that was started. */
  const instanceOf = (from: ReturnType<typeof scopeList>[number]["id"]): string => {
    for (let at: typeof from | null = from; at !== null; at = scopeParent(at)) {
      const called = scopes.find(({ id }) => id === at)?.calledInstance ?? null;
      if (called !== null) return instanceText(called);
    }
    return instanceText(state.instanceId);
  };
  // A called process may hold a task of the same identifier as its caller, and several instances of a loop the same task at once.
  const item = itemList(state.openItems).find((open) => open.kind.tag === OpenKindTag.UserTask && writtenId(program, open.element) === task.element &&
    occurrenceList(state.occurrences).find(({ id }) => isDeepStrictEqual(id, open.id.occurrence))?.activation === task.activation &&
    instanceOf(open.scope) === task.processInstanceId);
  assert.ok(item !== undefined, `${task.element} is open`);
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

/** A task as the program of its own file `file` announces it, which is not the program that runs where another file calls its process. */
export type AnnouncedOf = Readonly<{ task: Announced; file: Program }>;

/** What the trials of one run found, and how many of each kind there were. */
export function comparison() {
  const differences: string[] = [];
  const trials: Record<TrialKind | "copies" | "losses", number> =
    { nothingNeeded: 0, alwaysRefused: 0, standInMissing: 0, standInPresent: 0, standInCovered: 0, itemOfRepeatedTask: 0, copies: 0, losses: 0 };
  /** The tasks whose copies are not known, because a step behind them fails. */
  const failingBehind: string[] = [];
  /** Compares what the task announces with the kernel's answer in `state`, and tells which stand-ins are missing there. */
  const tried = (program: Program, state: State, id: OpenTask, { task: { expectedEntries: expected }, file }: AnnouncedOf, where: string): Readonly<{ missing: readonly string[]; kind: TrialKind }> => {
    const names = expected?.names ?? [];
    const seen = taskValuesJson(program, state, id, names) as ReadonlyArray<Readonly<{ name: string }>> | null;
    assert.ok(seen !== null, `${where} is open`);
    const missing = names.filter((name) => !seen.some((value) => value.name === name));
    // Nothing, and all but one; where there is one name alone, these are the same.
    for (const given of [[], ...(names.length > 1 ? names.map((left) => names.filter((name) => name !== left)) : [])] as ReadonlyArray<readonly string[]>) {
      const isRefused = names.some((name) => !given.includes(name) && (expected?.standIns === null || missing.includes(name)));
      const { code } = refusal(program, state, id, given);
      if (isRefused ? code !== engineEntriesExpectedCode && code !== unknownVariable : code === engineEntriesExpectedCode) {
        differences.push(`${where} needs ${JSON.stringify(expected)}, sees ${JSON.stringify(seen)}, and the engine answers ${String(code)} to a completion with ${JSON.stringify(given)}`);
      }
    }
    const refusedWithAll = refusal(program, state, id, names);
    if (refusedWithAll.isByTask) differences.push(`${where} is refused with ${String(refusedWithAll.code)} although it gets an entry for each of ${JSON.stringify(names)}`);
    if (expected !== null && expected.standIns !== null) assert.equal(String(program.options.submission), "installsVariables", `${where} shows a stand-in under the name of its entry`);
    const kind = expected === null ? "nothingNeeded" : expected.standIns === null ? isRepeated(file, id.element) ? "itemOfRepeatedTask" : "alwaysRefused"
      : missing.length > 0 ? "standInMissing" : names.some((name) => holders(program, state, id, name).count > 1) ? "standInCovered" : "standInPresent";
    trials[kind] += 1;
    return { missing, kind };
  };
  /** Compares the copies that `task` announces with those the kernel makes of `state`, in which every entry stands. */
  const comparedCopies = (program: Program, state: State, id: OpenTask, { expectedEntries }: Announced, where: string): void => {
    if (expectedEntries === null || expectedEntries.standIns === null) return;
    const { names, standIns, computed } = expectedEntries;
    const made = copied(program, state, id, names);
    if (made === null) failingBehind.push(where);
    else {
      trials.copies += 1;
      const announcedCopies = standIns.map(({ from, to }) => copyText(from, to)).sort();
      if (!isDeepStrictEqual(announcedCopies, made.copies)) differences.push(`${where} announces the copies ${JSON.stringify(announcedCopies)}, and the engine makes ${JSON.stringify(made.copies)}`);
      const announcedComputed = computed.flatMap(({ from, to }) => from.map((name) => copyText(name, to))).sort();
      if (!isDeepStrictEqual(announcedComputed, made.computed)) differences.push(`${where} announces that the model computes ${JSON.stringify(announcedComputed)}, and the engine makes ${JSON.stringify(made.computed)}`);
    }
    for (const { to, isCovered } of standIns) {
      if (holders(program, state, id, to).isOwn !== isCovered) differences.push(`${where} announces that an input of its own ${isCovered ? "covers" : "does not cover"} ${to}, which is not so`);
    }
  };
  /**
   * Compares the `entered` names that `task` announces as lost with those whose entry no variable of `state` has, where the instance waits
   * behind the task, or behind the scope around it once that has ended (`isScopeEnded`). Tells the names whose entry stands under them
   * alone: only these are compared behind the scope, since a copy in an item that the scope declares ends with it as the model says.
   */
  const comparedLosses = (state: State, { lostEntries }: Announced, entered: readonly string[], isScopeEnded: boolean, where: string): readonly string[] => {
    trials.losses += 1;
    const bindings = variablesList(state.variables).flatMap(([, own]) => own);
    const holding = new Map(entered.map((name) => [name, bindings.filter(([, value]) => entriesIn(value, [name]).length > 0).map(([key]) => key)]));
    const lost = entered.filter((name) => holding.get(name)!.length === 0).sort();
    const announcedLost = lostEntries.filter(({ by }) => by.some((taker) => taker.kind !== "output" && taker.scope !== null) === isScopeEnded).map(({ name }) => name).sort();
    if (!isDeepStrictEqual(announcedLost, lost)) differences.push(`${where} announces ${JSON.stringify(lostEntries)} as lost, and the engine loses ${JSON.stringify(lost)}`);
    return entered.filter((name) => holding.get(name)!.length > 0 && holding.get(name)!.every((key) => key === name));
  };
  /** Tries the open task in `state`, and again with each stand-in set in its instance, by whose text a copy is known. Tells the first kind. */
  const compared = (program: Program, state: State, id: OpenTask, announced: AnnouncedOf, where: string): TrialKind => {
    const { missing, kind } = tried(program, state, id, announced, where);
    // Whether a variable can stand in is the profile's to say and not the announcement's, which may lack one that counts.
    if (announced.task.expectedEntries === null || String(program.options.submission) !== "installsVariables") return kind;
    const supplied = acting(program, state, id, { kind: "setVariables", values: entries(announced.task.expectedEntries.names) });
    if (!supplied.ok || taskValuesJson(program, supplied.value, id, []) === null) {
      failingBehind.push(where);
      return kind;
    }
    if (missing.length > 0) tried(program, supplied.value, id, announced, `${where} with its stand-ins`);
    comparedCopies(program, supplied.value, id, announced.task, `${where} with its stand-ins`);
    return kind;
  };
  return { differences, trials, failingBehind, compared, comparedLosses };
}

async function profileOf(name: AnnouncedModel["profile"]): Promise<EngineProfile> {
  const document = JSON.parse(await readFile(new URL(`../../../profiles/${name}/profile.json`, import.meta.url), "utf8")) as
    Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
  return { id: document.id, relations: document.bpmn.relationships };
}

const decoded = (program: JsonValue): Program => {
  const read = decodeProgram(program);
  assert.ok(read.ok, "a registered program decodes");
  return read.value;
};

/** Runs an instance of `model` to its end and compares every User Task that opens in it, by what the task's own file announces. */
export async function comparedModel({ name, profile: profileName, files, variables, kind, opening }: AnnouncedModel, { differences, compared, comparedLosses }: ReturnType<typeof comparison>): Promise<void> {
  const profile = await profileOf(profileName);
  const host = testHost();
  const announcing: { program: Program; tasks: ReadonlyMap<string, Announced> }[] = [];
  for (const [index, { key, text }] of files.entries()) {
    const bytes = new TextEncoder().encode(text);
    await deployed(await version(host, key, 1, bytes, profile));
    const read = await readKernelProgram({ bytes, overlay: null, profile: profile.id, limits }, kernelProfileOptions(profile.relations));
    assert.ok(read.kind === "read", `${name}: file ${String(index)} is read`);
    const program = decoded(JSON.parse(JSON.stringify(read.program)) as JsonValue);
    const tasks = new Map(definitionUserTasks(program).map((task) => [task.elementId, task]));
    assert.deepEqual([...tasks.keys()].sort(), writtenUserTasks(program), `${name}: each User Task is announced`);
    announcing.push({ program, tasks });
  }
  const program = decoded((await host.population.registered(files.length))!.program as JsonValue);
  const start = firingStimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables });
  assert.ok(start.ok, `${name}: the start decodes`);
  let outcome = step(hooks, program, null, start.value[1]);
  let isOpened = false;
  let entered: Readonly<{ task: Announced; names: readonly string[] }> | null = null;
  // The longest model completes five tasks; the bound ends one that never ends.
  for (let completed = 0; completed < 7; completed += 1) {
    assert.ok(outcome.ok, `${name} goes on after ${String(completed)} completions: ${JSON.stringify(outcome)}`);
    const state = outcome.value;
    const open = hostView(program, state).openWaits.filter(({ view }) => view.userTask !== null).map(({ id }) => {
      const { program: file, tasks } = announcing.at(id.processInstanceId === "I" ? -1 : 0)!;
      return { id, file, task: tasks.get(id.element) ?? assert.fail(`${name}: ${id.element} is announced`) };
    });
    const [first] = open;
    if (first === undefined) {
      assert.ok(isOpened && hostView(program, state).openWaits.length === 0, `${name} opens its task and ends`);
      return;
    }
    if (entered !== null && kind !== "itemOfRepeatedTask") {
      if (completed === 1) entered = { task: entered.task, names: comparedLosses(state, entered.task, entered.names, false, `${name}, behind the task`) };
      if (first.id.element === behindScope) comparedLosses(state, entered.task, entered.names, true, `${name}, behind its scope`);
    }
    const kinds = open.map(({ id, file, task }) => compared(program, state, id, { task, file }, `${name}, after ${String(completed)} completions: ${id.element} ${String(id.activation)}`));
    if (!isOpened && !isDeepStrictEqual(kinds, Array.from({ length: opening }, () => kind))) differences.push(`${name} opens ${JSON.stringify(kinds)} and not ${String(opening)} of ${kind}`);
    isOpened = true;
    // The standard takes no value that its outputs do not read, so no entry of a field alone.
    const names = [...new Set([...first.task.expectedEntries?.names ?? [], ...profileName === cib ? first.task.written.formFields.map(({ key }) => key) : []])];
    if (completed === 0) entered = { task: first.task, names };
    outcome = acting(program, state, first.id, { kind: "completeUserTask", values: entries(names) });
  }
  assert.fail(`${name} does not end`);
}
