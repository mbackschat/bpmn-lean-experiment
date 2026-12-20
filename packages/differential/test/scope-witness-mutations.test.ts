/**
 * Seeded mutations of scope completion, interruption and Terminate that the retained CIB witnesses of PC-SCOPE-01,
 * PC-SCOPE-07, PC-TERMINATE-01 and PC-TERMINATE-02 must notice (ENGINEERING-POLICY "Red/green semantic workflow", step 6). Each test
 * runs one witness twice through `step`: with the registered hooks, which must agree with the retained evidence, and
 * with one realistic wrong account, which must disagree with it. A mutant either wraps one hook or rewrites the state a
 * committed input left, so it stays outside the kernel's modules.
 *
 * The rows' acceptance names the mutants: a first End completing its Sub-Process and a child continuing in the wrong
 * parent (PC-SCOPE-01); interruption that removes only the host's own work or deletes beyond it (PC-SCOPE-07); a
 * Terminate that clears the whole instance or leaves waits of its region open (PC-TERMINATE-01); an inner Terminate
 * that acts like an outer Multi-Instance Cancel boundary, or ends the caller of its called instance or the host of its
 * Event Sub-Process instance (PC-TERMINATE-02).
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";

import {
  ComparisonKind,
  DifferentialTarget,
  compareTargetResults,
  foldSynchronousEffects,
} from "@bpmn-lean/differential";
// guard-exception(16): harness: the seeded hook and state mutants test that the retained witnesses notice them.
import {
  FailureTag, recorded, compareScopeOccurrenceId, decodeProgram, elementHeader, failureCode, failureName, hooks, itemKeyText, observationJson,
  insertItem, insertOccurrence, insertScope, itemList, occurrenceList, orderedEntries, orderedInsert, orderedFilter, orderedFind, recountBusy, scopeList, restoreIndexes, scopeParent, step, stimulusFromJson,
} from "@bpmn-lean/kernel";
import type { Failure, Program, ScopeOccurrenceId, State } from "@bpmn-lean/kernel";

import { projectRoot } from "./pipeline-target-support.ts";
import { readSourceFor } from "./scenario-discovery.ts";
import type { CanonicalResult, ScenarioDocument } from "./scenario-discovery.ts";

type Hooks = typeof hooks;
type Json = Record<string, any>;
/** Rewrites the state a committed input left; `before` is the state the input started from. */
type Surgery = (commandId: string, before: State | null, after: State) => State;
type Mutant = Readonly<{ hooks?: Hooks; surgery?: Surgery }>;

type Witness = Readonly<{
  program: Program;
  stimuli: ReadonlyArray<readonly [string, unknown]>;
  evidence: CanonicalResult;
  synchronousAfter: ReadonlySet<string>;
  effectInputs: ReadonlySet<string>;
}>;

async function witness(directory: string, name: string): Promise<Witness> {
  const base = path.join("scenarios/open-rows", directory, name);
  const scenario = JSON.parse(await readFile(path.join(projectRoot, `${base}.scenario.json`), "utf8")) as ScenarioDocument;
  const stimuli = scenario.stimuli as ReadonlyArray<Json>;
  const evidence = JSON.parse(await readFile(path.join(projectRoot, `${base}.cibseven-evidence.json`), "utf8")) as Json;
  const read = await readSourceFor(`${base}.scenario.json`, scenario.bpmn, scenario.profile);
  assert.equal(read.kind, "read", JSON.stringify(read));
  const decoded = decodeProgram((read as Extract<typeof read, { kind: "read" }>).program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return {
    program: decoded.value,
    stimuli: stimuli.map((stimulus) => {
      const parsed = stimulusFromJson(stimulus);
      assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
      return parsed.value;
    }),
    evidence: evidence["result"] as CanonicalResult,
    synchronousAfter: new Set(((evidence["producerObservations"]?.["mappingExecutions"] ?? []) as Json[])
      .map((run) => run["afterCommandId"] as string)),
    effectInputs: new Set(stimuli.filter((stimulus) => stimulus["kind"] === "effectResult")
      .map((stimulus) => stimulus["commandId"] as string)),
  };
}

/** The canonical result of `run.ts`'s scenario runner, under `mutant`. */
function run(subject: Witness, mutant: Mutant): CanonicalResult {
  const trace: Json[] = [{ kind: "deployment", outcome: "committed" }];
  let state: State | null = null;
  let shown: Json[] = [];
  let outcome = "committed";
  for (const [index, [commandId, input]] of subject.stimuli.entries()) {
    const stepped = step(mutant.hooks ?? hooks, subject.program, state, input as Parameters<typeof step>[3]);
    let failure: Failure;
    if (stepped.ok) {
      // A surgery edits the busy index's content fields by hand; recounting keeps idleness (`State.idle`) reading them.
      const next: State = mutant.surgery === undefined ? stepped.value : restoreIndexes(mutant.surgery(commandId, state, stepped.value));
      // As the runner does, a committed state whose observation fails fails its input.
      const observed = observationJson(subject.program, next);
      if (observed.ok) {
        state = next;
        shown = [observed.value as Json];
        trace.push({ kind: "command", commandId, outcome: "committed" }, ...shown);
        continue;
      }
      failure = observed.failure;
    } else failure = stepped.failure;
    const record = recorded(failure);
    if (!record.ok) throw new Error(record.error);
    trace.push({ kind: "command", commandId, outcome: failureName(record.value), code: failureCode(record.value) }, ...shown);
    if (record.value.tag !== FailureTag.Rejected || index === subject.stimuli.length - 1) {
      outcome = failureName(record.value);
      break;
    }
  }
  return JSON.parse(JSON.stringify({ outcome: { kind: "semantic", outcome }, trace })) as CanonicalResult;
}

function agrees(subject: Witness, mutant: Mutant): boolean {
  const folded = foldSynchronousEffects(run(subject, mutant), subject.evidence, {
    synchronousAfter: subject.synchronousAfter,
    effectInputs: subject.effectInputs,
  });
  return compareTargetResults(
    { target: DifferentialTarget.RetainedCibEvidence, result: subject.evidence },
    [{ target: DifferentialTarget.KernelTs, result: folded }],
  ).kind === ComparisonKind.Agreement;
}

/** The registered kernel agrees with every witness and `mutant` disagrees with at least one. */
async function noticed(directory: string, names: readonly string[], mutant: Mutant): Promise<void> {
  const subjects = await Promise.all(names.map((name) => witness(directory, name)));
  assert.deepEqual(subjects.map((subject) => agrees(subject, {})), names.map(() => true));
  assert.ok(subjects.some((subject) => !agrees(subject, mutant)), `no witness of ${directory} notices the mutant`);
}

const parentOf = (state: State, scope: ScopeOccurrenceId): ScopeOccurrenceId | null =>
  scopeList(state.scopes).some((candidate) => candidate.id === scope) ? scopeParent(scope) : null;

type Thrown = Parameters<Hooks["arriveThrow"]>[3];

/** The throw record the kernel decoded for the End Event `id`, so that a mutant names a throw kind by a witness's own
 * element rather than by a vocabulary literal. */
function throwOf(program: Program, id: string): Thrown {
  const element = program.elements.find((entry) => elementHeader(entry).id === id) as Json | undefined;
  const record = element?.["payload"]?.["role"]?.["record"] as Thrown | undefined;
  assert.ok(record !== undefined, `${id} is no throw Event`);
  return record;
}

/** The Terminate throw of the nested `Child` scope's End in the review desk model. */
async function terminateThrow(): Promise<Thrown> {
  return throwOf((await witness("terminate-containing-region", "inner-scope-terminate")).program, "EndEvent_ChildTerminate");
}

/** An ordinary embedded Sub-Process's scope occurrence: one with an element, owned by an occurrence, not a called root. */
const embedded = (state: State, scope: ScopeOccurrenceId | null): boolean => {
  const found = scopeList(state.scopes).find((candidate) => candidate.id === scope);
  return found !== undefined && found.element !== null && found.occurrence !== null && found.calledInstance === null;
};

/** The scope occurrences an input removed whose parent it kept: the occurrences it left or interrupted. */
function removedRoots(before: State, after: State): ScopeOccurrenceId[] {
  const kept = new Set(scopeList(after.scopes).map((scope) => scope.id));
  return scopeList(before.scopes).filter((scope) => {
    const parent = scopeParent(scope.id);
    return !kept.has(scope.id) && parent !== null && kept.has(parent);
  }).map((scope) => scope.id);
}

function subtreeOf(state: State, root: ScopeOccurrenceId): Set<ScopeOccurrenceId> {
  const inside = new Set([root]);
  for (let grown = true; grown;) {
    grown = false;
    for (const scope of scopeList(state.scopes)) {
      const parent = scopeParent(scope.id);
      if (parent !== null && inside.has(parent) && !inside.has(scope.id)) {
        inside.add(scope.id);
        grown = true;
      }
    }
  }
  return inside;
}

/** `after` with the rows of `before` that sat in `scopes` put back. */
function restore(before: State, after: State, scopes: ReadonlySet<ScopeOccurrenceId>): State {
  const back = <T>(rows: readonly T[], kept: readonly T[], at: (row: T) => ScopeOccurrenceId): T[] =>
    [...kept, ...rows.filter((row) => scopes.has(at(row)) && !kept.includes(row))];
  return {
    ...after,
    // The scope occurrences and the occurrences are maps by key, so the rows put back take their places in them.
    scopes: back(scopeList(before.scopes), scopeList(after.scopes), (scope) => scope.id).reduce(insertScope, null),
    occurrences: back(occurrenceList(before.occurrences), occurrenceList(after.occurrences), (occurrence) => occurrence.scope)
      .reduce(insertOccurrence, null),
    batchTokens: back(before.batchTokens, after.batchTokens, (token) => token.scope),
    variables: back(orderedEntries(before.variables), orderedEntries(after.variables), ([scope]) => scope)
      .reduce<State["variables"]>((map, [scope, entries]) => orderedInsert(map, scope, entries, compareScopeOccurrenceId), null),
    openItems: back(itemList(before.openItems), itemList(after.openItems), (item) => item.scope).reduce(insertItem, null),
  };
}

const quiescence = ["stock-end-first", "verification-last-reverse", "inclusive-join-both-and-waiver", "default-branch-and-stale"];

test("PC-SCOPE-01: a first End that completes its Sub-Process is noticed", async () => {
  const terminate = await terminateThrow();
  const none = throwOf((await witness("nested-scope-quiescence", quiescence[0]!)).program, "EndEvent_Reserved");
  // A None End inside an embedded Sub-Process ends it as a Terminate End would.
  const firstEnd: Hooks = {
    ...hooks,
    arriveThrow: (ctx, header, payload, thrown, occurrence, state) =>
      hooks.arriveThrow(ctx, header, payload,
        thrown.tag === none.tag && embedded(state, occurrence.scope) ? terminate : thrown, occurrence, state),
  };
  await noticed("nested-scope-quiescence", quiescence, { hooks: firstEnd });
});

test("PC-SCOPE-01: a nested Sub-Process whose completion completes its parent is noticed", async () => {
  const wrongParent: Hooks = {
    ...hooks,
    completeScope: (ctx, header, payload, scope, owner, state) => {
      // A Sub-Process nested in another completes the outer one's occurrence instead of its own.
      const parent = scopeList(state.scopes).find((candidate) => candidate.id === scopeParent(scope.id));
      const parentOwner = orderedFind(state.occurrences, (candidate) => candidate.id === parent?.occurrence);
      const nested = embedded(state, scopeParent(scope.id)) && parentOwner !== undefined;
      return hooks.completeScope(ctx, header, payload, scope, nested ? parentOwner : owner, state);
    },
  };
  await noticed("nested-scope-quiescence", quiescence, { hooks: wrongParent });
});

const interruption = ["abort-one-region-mid-work", "abort-both-regions-in-turn", "call-timeout-inside-region"];

test("PC-SCOPE-07: an interruption that removes only the host's own work is noticed", async () => {
  // Nested scope occurrences, a called instance among them, survive with their waits.
  const parentOnly: Surgery = (_, before, after) => {
    if (before === null) return after;
    const nested = new Set(removedRoots(before, after).flatMap((root) => [...subtreeOf(before, root)].filter((id) => id !== root)));
    return restore(before, after, nested);
  };
  await noticed("region-interruption-subtree", interruption, { surgery: parentOnly });
});

test("PC-SCOPE-07: an interruption that also deletes the host's siblings is noticed", async () => {
  // Every wait outside the interrupted host that was open before the input goes too.
  const broad: Surgery = (_, before, after) => {
    if (before === null || removedRoots(before, after).length === 0) return after;
    const earlier = new Set(itemList(before.openItems).map((item) => itemKeyText(item.id)));
    return { ...after, openItems: orderedFilter(after.openItems, (item) => !earlier.has(itemKeyText(item.id))) };
  };
  await noticed("region-interruption-subtree", interruption, { surgery: broad });
});

test("PC-TERMINATE-01: a nested Terminate that clears the whole instance is noticed", async () => {
  const terminate = await terminateThrow();
  const global: Hooks = {
    ...hooks,
    arriveThrow: (ctx, header, payload, thrown, occurrence, state) => {
      if (thrown.tag !== terminate.tag) return hooks.arriveThrow(ctx, header, payload, thrown, occurrence, state);
      let root = occurrence.scope;
      for (let parent = parentOf(state, root); parent !== null; parent = parentOf(state, root)) root = parent;
      return hooks.arriveThrow(ctx, header, payload, thrown, { ...occurrence, scope: root }, state);
    },
  };
  await noticed("terminate-containing-region", ["inner-scope-terminate"], { hooks: global });
});

test("PC-TERMINATE-01: a nested Terminate that leaves a wait of its region open is noticed", async () => {
  const terminate = await terminateThrow();
  // The Terminate's other waits in its own scope occurrence stay open.
  const incomplete: Hooks = {
    ...hooks,
    arriveThrow: (ctx, header, payload, thrown, occurrence, state) => {
      const outcome = hooks.arriveThrow(ctx, header, payload, thrown, occurrence, state);
      if (thrown.tag !== terminate.tag || !outcome.ok) return outcome;
      const left = itemList(state.openItems).filter((item) => item.scope === occurrence.scope && item.id.occurrence !== occurrence.id);
      const owners = occurrenceList(state.occurrences).filter((candidate) => left.some((item) => item.id.occurrence === candidate.id));
      return { ...outcome, value: recountBusy({ ...outcome.value, openItems: left.reduce(insertItem, outcome.value.openItems),
        occurrences: owners.reduce(insertOccurrence, outcome.value.occurrences) }) };
    },
  };
  await noticed("terminate-containing-region", ["inner-scope-terminate"], { hooks: incomplete });
});

/** A Terminate whose region is moved from its own scope occurrence to the one `widen` names, all else unchanged. */
async function widenedTerminate(widen: (state: State, scope: ScopeOccurrenceId) => ScopeOccurrenceId): Promise<Hooks> {
  const terminate = await terminateThrow();
  return {
    ...hooks,
    arriveThrow: (ctx, header, payload, thrown, occurrence, state) =>
      hooks.arriveThrow(ctx, header, payload, thrown,
        thrown.tag === terminate.tag ? { ...occurrence, scope: widen(state, occurrence.scope) } : occurrence, state),
  };
}

const elementOf = (state: State, scope: ScopeOccurrenceId): string | null =>
  scopeList(state.scopes).find((candidate) => candidate.id === scope)?.element ?? null;

test("PC-TERMINATE-02: a Terminate in a Multi-Instance instance that ends the whole Multi-Instance body is noticed", async () => {
  // An instance's Sub-Process occurrence sits below its instance scope and the body occurrence, all of one element; the
  // mutant clears the outermost of them, as an interrupting boundary on the Multi-Instance Activity would.
  const outer = await widenedTerminate((state, scope) => {
    let current = scope;
    for (let parent = parentOf(state, current); parent !== null && elementOf(state, parent) === elementOf(state, scope);
      parent = parentOf(state, current)) current = parent;
    return current;
  });
  await noticed("terminate-multi-instance-bodies",
    ["parallel-first-body-terminates", "parallel-second-body-terminates", "sequential-first-body-terminates"], { hooks: outer });
});

test("PC-TERMINATE-02: a Terminate in a called instance that also ends its caller's region is noticed", async () => {
  // The called root's parent is the scope occurrence the Call Activity runs in.
  const caller = await widenedTerminate((state, scope) => parentOf(state, scope) ?? scope);
  await noticed("terminate-called-child", ["terminate-one-call-sibling-survives", "terminate-both-calls-reversed"], { hooks: caller });
});

test("PC-TERMINATE-02: a Terminate in an Event Sub-Process instance that ends its host Sub-Process is noticed", async () => {
  const host = await widenedTerminate((state, scope) => {
    const parent = parentOf(state, scope);
    return parent !== null && embedded(state, parent) ? parent : scope;
  });
  await noticed("terminate-event-subprocess-instances",
    ["first-handler-instance-terminates", "second-handler-instance-ordinary-first"], { hooks: host });
});

test("a restored compensation context that no run holds fails the observation rather than passing for a Multi-Instance instance", async () => {
  // The Event Sub-Process handler's context hosts the handler occurrence of its own element, which is all an instance
  // scope hosts; only its parent, which belongs to no Multi-Instance body occurrence, tells them apart (PUBLICATION
  // semantics, "State observation").
  const subject = await witness("compensation-context-live-outer", "esp-handler-reads-and-writes-outer");
  assert.equal(agrees(subject, {}), true);
  const unheld: Surgery = (_, __, after) => {
    const compensation = after.slots.compensation;
    return { ...after, slots: { ...after.slots, compensation: { ...compensation, runs: orderedFilter(compensation.runs, (one) => orderedEntries(one.running).length === 0) } } };
  };
  const result = run(subject, { surgery: unheld });
  assert.deepEqual(result.outcome, { kind: "semantic", outcome: "semanticFailure" });
  assert.equal((result.trace.findLast((entry) => (entry as Json)["kind"] === "command") as Json)["code"], "published-scope-unnamed");
});
