/**
 * A Multi-Instance loop runs at most 20,000 instances (`instanceCapacity`, CIB-LIM-0208): a larger count is
 * `unsupported "multiInstance.countCapacity"` before any instance is allocated, under every count rule, input failure
 * rule, mode and carrier, and changes nothing. Each committing loop ends inside the step that begins it, its completion
 * condition true after the first instance, so the boundary itself runs in milliseconds; past the boundary nothing is
 * allocated, which the parallel case, whose instances all open at once, relies on.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runScenario, step, stimulusFromJson } from "./lean-paired.ts";

import {
  activity, append, base, end, flow, literalValue, loop, scope, start, task, userWork, variable, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const capacity = 20_000;
const refused = { tag: "unsupported", code: "multiInstance.countCapacity" };

/** `S -> U -> T -> E`, `T` a Sub-Process `CS -> CE` looping `count` times until `done`; `U`, a User Task, where `waits`. */
function looping(over: Json, options: Json = {}, waits = false): Json {
  const looped = withFlows(append(task(scope("T", "embedded", {}, {
    multiInstance: loop({ mode: "sequential", count: { cardinality: { count: variable("count") } }, completionCondition: variable("done"),
      inputDataItem: null, outputDataItem: null, ...over }),
  }))(base()), start("CS", null, [], "T"), end("CE", "none", "T")), flow("c1", "CS", "CE"));
  const placed = !waits ? looped : withFlows(append({
    ...looped, flows: (looped.flows as Json[]).map((entry) => entry.id === "f1" ? { ...entry, target: "U" } : entry),
  }, activity("U", userWork())), flow("f0", "U", "T"));
  return wired(withOptions(placed, {
    evaluator: "juel", multiInstanceBinding: "loopReferences", localValues: "activityLocals", multiInstanceCounters: "cibLocals",
    branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt", ...options,
  }));
}

const startOf = (count: number): Json => ({ kind: "start", commandId: "start", instanceId: "I", variables: [
  { name: "count", value: { kind: "integer", value: count } }, { name: "done", value: { kind: "boolean", value: true } },
] });

/** Whether the start commits, or its failure; past admission, which refuses some of the option pairs below. */
function started(program: Json, count: number): unknown {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson(startOf(count));
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  return outcome.ok ? "committed" : outcome.failure;
}

for (const multiInstanceInputFailure of ["rollback", "hold"]) {
  for (const multiInstanceCount of ["javaInt", "integer"]) {
    test(`under ${multiInstanceInputFailure} and ${multiInstanceCount} a loop of 20,000 instances runs and one of 20,001 is unsupported`, () => {
      const program = looping({}, { multiInstanceInputFailure, multiInstanceCount });
      assert.equal(started(program, capacity), "committed");
      // Neither the rollback of an input failure nor a held occurrence: the kernel's limit is no fact about the input.
      assert.deepEqual(started(program, capacity + 1), refused);
    });
  }
}

test("a parallel loop past the capacity is unsupported before it opens an instance", () => {
  assert.deepEqual(started(looping({ mode: "parallel" }), capacity + 1), refused);
});

test("a collection past the capacity is unsupported as a cardinality is", () => {
  // The value domain keeps a collection far below the capacity, so the step runs past the admission of this literal.
  const members = (count: number): Json => ({ collection: { items: literalValue({ kind: "stringList", value: Array.from({ length: count }, () => "") }) } });
  assert.deepEqual(started(looping({ count: members(capacity + 1), elementVariable: "item" }), 0), refused);
});

test("a count refused in a running instance leaves the instance's state as it was", () => {
  const complete: Json = {
    kind: "command", commandId: "complete", occurrence: { processInstanceId: "I", elementId: "U", activation: 1 },
    action: { kind: "completeUserTask", values: [] },
  };
  const { trace } = runScenario(looping({}, {}, true), {
    kind: "scenario", id: "capacity", profile: "p", stimuli: [startOf(capacity + 1), complete],
  }) as { trace: Json[] };
  assert.deepEqual(trace.filter((entry) => entry["kind"] === "command").map((entry) => [entry["commandId"], entry["outcome"], entry["code"] ?? null]),
    [["start", "committed", null], ["complete", "unsupported", refused.code]]);
  const states = trace.filter((entry) => entry["kind"] === "state");
  assert.equal(states.length, 2);
  assert.deepEqual(states[1], states[0]);
});
