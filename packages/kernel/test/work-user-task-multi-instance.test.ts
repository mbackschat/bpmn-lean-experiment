/**
 * A User Task as a Multi-Instance body under `SubmissionRule.installsVariables` (CIB-EXT-0005, PC-HUM-01/PC-HUM-02):
 * CIB's `TaskService.complete` sets each submitted value through the instance's task execution
 * (`AbstractVariableScope#setVariable`), so the loop admits any submission and every name reaches its nearest owner or
 * the root. Under `MultiInstanceOutputs.none` (CIB-LIM-0001) a loop's output data item changes none of that: CIB's parser
 * reads no `outputDataItem`. Under `aggregates` the instance submits exactly that item (BPMN 2.0.2 §13.3.7). The oracle
 * is the retained CIB answer of `human-task-metadata-composition/body-metadata`, where two bodies completed out of order
 * leave the later submission at the root.
 *
 * A submitted name equal to a loop counter would rewrite CIB's loop state, which the kernel computes rather than holds:
 * sequentially the task runs in the body's execution, whose `loopCounter` and `nrOfInstances` the next instance reads
 * (`SequentialMultiInstanceActivityBehavior.java:48-59`); in parallel the body's `nrOfActiveInstances` and
 * `nrOfCompletedInstances` decide its end (`ParallelMultiInstanceActivityBehavior.java:84-87,123`). Such a submission is
 * `unsupported` (`multiInstance.resultShadowsInstance`), as a result named like a counter is. The input data item is the
 * instance's own local, so a submission of that name stays with the instance and changes nothing the loop reads.
 *
 * `S → T → E`, `T` a User Task looping over the two items of `items`, under CIB's counters.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import { activity, base, loop, task, userWork, withOptions, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const installs = { submission: "installsVariables", undeclaredWrite: "atInstanceRoot", multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", multiInstanceOutputs: "none" };

function program(options: Json, outputDataItem: string | null, mode = "parallel") {
  const decoded = decodeProgram(withOptions(wired(task(activity("T", userWork(), {
    multiInstance: loop({ outputDataItem, mode }),
  }))(base())), options));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const stimulus = (raw: Record<string, unknown>) => {
  const decoded = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

type Submission = Readonly<Record<string, string | boolean>>;

const complete = (activation: number, submission: Submission) => stimulus({
  kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation },
  action: { kind: "completeUserTask", values: Object.entries(submission).map(([name, value]) => ({ name, value: { kind: typeof value, value } })) },
});

/** The root variables and the open activations of `T` (or the status once ended) after each completion in turn. */
function run(outputDataItem: string | null, completions: ReadonlyArray<readonly [number, Submission]>, mode = "parallel", options: Json = installs): unknown[] {
  const decoded = program(options, outputDataItem, mode);
  const started = step(decoded, null, stimulus({
    kind: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }],
  }));
  assert.ok(started.ok, JSON.stringify(started));
  const seen = (state: State): unknown => ({
    root: Object.fromEntries((new Map(variablesOf(state.variables)).get(rootScope) ?? [])
      .filter(([name]) => name !== "items").map(([name, value]) => [name, (value as { value: unknown }).value])),
    open: state.status === "running"
      ? valuesOf(state.openItems).map((item) => valuesOf(state.occurrences).find((entry) => entry.id === item.id.occurrence)?.activation)
      : state.status,
  });
  const trace: unknown[] = [];
  let state = started.value;
  for (const [activation, submission] of completions) {
    const outcome = step(decoded, state, complete(activation, submission));
    if (outcome.ok) state = outcome.value;
    trace.push(outcome.ok ? seen(outcome.value) : outcome.failure);
  }
  return trace;
}

test("a User Task body without an output data item is admitted only when the submission installs variables", () => {
  // The counters option is left at its default here: `cibLocals` is admitted only beside JUEL loop expressions.
  assert.equal(admit(program({ submission: "installsVariables", undeclaredWrite: "atInstanceRoot" }, null)), null);
  assert.equal(admit(program({}, null)), "multiInstance.outputDataItem");
});

test("each body's submission reaches the root, the later completion winning", () => {
  assert.deepEqual(run(null, [[2, { grade: "A" }], [1, { grade: "B" }]]), [
    { root: { grade: "A" }, open: [1] },
    { root: { grade: "B" }, open: "completed" },
  ]);
});

/** One submission each of what an instance may be asked to take: another name, the item, nothing, two names, no String. */
const submissions: readonly Submission[] = [{ grade: "A" }, { result: "r1" }, {}, { note: "n", result: "r1" }, { result: true }, { item: "x" }, { loopCounter: "9" }];

test("a declared output data item changes no completion where CIB's reading selects no output collection", () => {
  for (const mode of ["parallel", "sequential"]) {
    for (const first of submissions) {
      const completions = [[1, first], [2, { grade: "B" }]] as const;
      const without = run(null, completions, mode);
      for (const item of ["result", "grade", "loopCounter"]) {
        assert.deepEqual(run(item, completions, mode), without, `${mode} ${item} ${JSON.stringify(first)}`);
      }
    }
  }
  assert.deepEqual(run("result", [[1, { grade: "A" }], [2, { grade: "B" }]]), [
    { root: { grade: "A" }, open: [2] },
    { root: { grade: "B" }, open: "completed" },
  ]);
  assert.deepEqual(run("result", [[1, {}], [2, { result: true }]], "sequential"), [
    { root: {}, open: [2] },
    { root: { result: true }, open: "completed" },
  ]);
});

test("where the loop's outputs are aggregated an instance submits exactly its output data item", () => {
  const rejected = (code: string) => [{ tag: "rejected", code }];
  assert.deepEqual(run("result", [[1, { result: "r1" }]], "parallel", {}), [{ root: {}, open: [2] }]);
  assert.deepEqual(run("result", [[1, { grade: "A" }]], "parallel", {}), rejected("undeclared-output"));
  assert.deepEqual(run("result", [[1, {}]], "parallel", {}), rejected("output-unavailable"));
  assert.deepEqual(run("result", [[1, { result: true }]], "parallel", {}), rejected("instance-output-kind"));
});

test("a sequential body's submission reaches the root as each instance completes in turn", () => {
  assert.deepEqual(run(null, [[1, { grade: "A" }], [2, { grade: "B" }]], "sequential"), [
    { root: { grade: "A" }, open: [2] },
    { root: { grade: "B" }, open: "completed" },
  ]);
});

test("a submission naming a loop counter is unsupported in both modes", () => {
  const shadows = { tag: "unsupported", code: "multiInstance.resultShadowsInstance" };
  assert.deepEqual(run(null, [[1, { nrOfCompletedInstances: "9" }]]), [shadows]);
  assert.deepEqual(run(null, [[1, { loopCounter: "9" }]], "sequential"), [shadows]);
});

test("a submission naming the input data item stays with the instance", () => {
  assert.deepEqual(run(null, [[1, { item: "x" }], [2, { grade: "B" }]]), [
    { root: {}, open: [2] },
    { root: { grade: "B" }, open: "completed" },
  ]);
});
