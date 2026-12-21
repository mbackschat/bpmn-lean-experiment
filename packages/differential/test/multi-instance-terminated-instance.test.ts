/**
 * A Multi-Instance loop one of whose instances a Terminate End ended (R-12, MULTI-INSTANCE-SEMANTICS-SPEC): the instance
 * is final without having completed. BPMN 2.0.2 §13.3.7 evaluates the completion condition "every time an instance
 * completes", so not at that end, and compensates the Activity "only if all its instances have completed successfully".
 *
 * No admitted model ends an instance this way, so the mutants hand the chosen instances' completions to
 * `Hooks.instanceEnded`, outside the kernel's modules.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

// guard-exception(16): lean-law Kernel.Laws.MultiInstance.instanceEnded_spec: the mutants hand instances to
// Hooks.instanceEnded, whose law states it; no admitted model ends an instance this way (R-12), so no scenario pairs it.
import { decodeProgram, hooks, step, stimulusFromJson } from "@bpmn-lean/kernel";
import type { Outcome, State } from "@bpmn-lean/kernel";

import { activity, loop, userWork, variable } from "../../kernel/test/admission-refusal-support.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { chain, committedState, compensateAll, complete, handlerTask, instance, parts, waiting } from "../../kernel/test/compensation-support.ts";
import { valuesOf } from "../../kernel/test/lean-paired.ts";

type Hooks = typeof hooks;

/** The registry's hooks, where the instances of the activations `terminated` end terminated instead of completing. */
const ending = (...terminated: number[]): Hooks => ({
  ...hooks,
  instanceCompleted: (ctx, body, occurrence, writes, interrupted, state) => terminated.some((activation) => activation === occurrence.activation)
    ? hooks.instanceEnded(ctx, body, occurrence, state)
    : hooks.instanceCompleted(ctx, body, occurrence, writes, interrupted, state),
});

const always: Json = { simpleBoolean: { body: { literal: { value: true } } } };

/** `S -> A -> E`: `A` loops over three items, compensable by `HA`, and `E` compensates everything. */
const program = (mode: string, over: Json = {}, options: Json = {}): Json => chain(
  [activity("A", userWork(), { compensationHandlers: ["HA"], multiInstance: loop({ mode, count: { collection: { items: variable("items") } }, ...over }) })],
  compensateAll, parts({ elements: [handlerTask("HA")], flows: [] }), options);

const items: Json[] = [{ name: "items", value: { kind: "list", value: ["i0", "i1", "i2"].map((value) => ({ kind: "string", value })) } }];

/** The outcome of ending the instances of the activations `order` in turn under `under`. */
function ended(under: Hooks, json: Json, ...order: number[]): Outcome {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state: State | null = null;
  let outcome: Outcome | null = null;
  const ends = order.map((activation) => complete("A", activation, [["result", { kind: "string", value: `r${activation}` }]]));
  for (const stimulus of [{ kind: "start", instanceId: instance, variables: items }, ...ends]) {
    const parsed = stimulusFromJson({ commandId: "c", ...stimulus });
    assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
    outcome = step(under, decoded.value, state, parsed.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  return outcome!;
}

const open = (outcome: Outcome): number[] => valuesOf(committedState(outcome).occurrences)
  .filter((occurrence) => occurrence.element === "A" && occurrence.continuation.tag === "multiInstance")
  .map(({ activation }) => typeof activation === "number" ? activation : assert.fail("an uncommitted activation")).sort();

/** The body finished and the Activity was not compensated: its handler never waited. */
const finished = (outcome: Outcome): void => {
  assert.deepEqual(waiting(outcome), []);
  assert.equal(committedState(outcome).status, "completed");
};

test("a sequential loop begins its next instance after a terminated one", () => {
  assert.deepEqual(open(ended(ending(1), program("sequential"), 1)), [2]);
  finished(ended(ending(1), program("sequential"), 1, 2, 3));
  finished(ended(ending(3), program("sequential"), 1, 2, 3));
});

test("a parallel loop goes on with its other instances and finishes with the last to end, in any order", () => {
  assert.deepEqual(open(ended(ending(2), program("parallel"), 2)), [1, 3]);
  for (const order of [[1, 2, 3], [2, 1, 3], [3, 1, 2]]) finished(ended(ending(2), program("parallel"), ...order));
  finished(ended(ending(1, 2, 3), program("parallel"), 3, 1, 2));
});

test("a terminated instance evaluates no completion condition", () => {
  for (const mode of ["parallel", "sequential"]) {
    const stopping = program(mode, { completionCondition: always });
    assert.deepEqual(open(ended(ending(1), stopping, 1)), mode === "parallel" ? [2, 3] : [2]);
    finished(ended(ending(1), stopping, 1, 2));
  }
});

test("a loop whose instances all completed runs its handler, and one with a terminated instance does not", () => {
  for (const mode of ["parallel", "sequential"]) {
    assert.deepEqual(waiting(ended(ending(), program(mode), 1, 2, 3)), ["HA"]);
    finished(ended(ending(2), program(mode), 1, 2, 3));
  }
});

test("the output collection stays unwritten unless every instance completed", () => {
  const collected = (under: Hooks): boolean => {
    const json = program("parallel", { outputCollection: "results" }, { multiInstanceOutputs: "aggregates", submission: "installsVariables", undeclaredWrite: "atInstanceRoot" });
    return JSON.stringify(valuesOf(committedState(ended(under, json, 1, 2, 3)).variables)).includes("results");
  };
  assert.equal(collected(ending()), true);
  assert.equal(collected(ending(3)), false);
});
