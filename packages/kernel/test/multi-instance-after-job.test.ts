/**
 * R-04: a Multi-Instance loop marked `asyncAfter` stands each instance's own job once the instance completes, CIB's
 * `async-after` job at the inner activity (`BpmnParse.java:2412-2426`), on an anchor on the element's job counter in the
 * instance's scope occurrence (`openInstanceAfterJob`). The body counts the instance only when that job runs, with the
 * writes the instance completed with, so the completion condition, the output collection and a sequential loop's next
 * instance all wait for it. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, definitionCapabilities, hostView, runScenario, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program } from "@bpmn-lean/kernel";

import {
  activity, base, end, flow, literalValue, loop, simpleBoolean, start, task, userWork, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, driveFrom, instance } from "./compensation-support.ts";

/** `S -> T -> E`, `T` a User Task looping in `mode` over `items`, its instances marked `asyncAfter`, with `over` on its loop. */
const looping = (mode: string, over: Json = {}, env: Json = {}): Json => wired(task(activity("T", userWork(), {
  multiInstance: loop({ mode, asyncAfter: true, ...over }), ...env,
}))(base()));

const variables = (items: string[] = ["a", "b"], flag = false): Json[] => [
  { name: "flag", value: { kind: "boolean", value: flag } },
  { name: "items", value: { kind: "stringList", value: items } },
];
const complete = (activation: number, result = "done"): Json => ({
  kind: "command", occurrence: { processInstanceId: instance, elementId: "T", activation },
  action: { kind: "completeUserTask", values: [{ name: "result", value: { kind: "string", value: result } }] },
});
const fire = (activation: number, logicalTimeMs = 0): Json =>
  ({ kind: "timerFire", logicalTimeMs, occurrence: { processInstanceId: instance, elementId: "T", activation, role: "job" } });

function decoded(program: Json): Program {
  const read = decodeProgram(program);
  assert.ok(read.ok, read.ok ? "" : read.refusal);
  return read.value;
}

/** `T`'s open waits in issue order, as activation, role and kind, and the instance's status. */
function observed(program: Json, outcome: Outcome) {
  const state = committedState(outcome);
  const waits = [...hostView(decoded(program), state).openWaits].filter((wait) => wait.id.element === "T")
    .map((wait) => [wait.id.activation, wait.id.role ?? "element", wait.view.job === null ? "task" : "job"]);
  return { waits, status: state.status };
}

const run = (program: Json, items: string[], ...stimuli: Json[]) => observed(program, driveFrom(program, variables(items), ...stimuli));

test("a parallel loop's completed instance stands its job on the job counter and is counted only when the job runs", () => {
  const program = looping("parallel");
  assert.equal(admit(decoded(program)), null);
  assert.deepEqual(run(program, ["a", "b"], complete(1)),
    { waits: [[2, "element", "task"], [1, "job", "job"]], status: "running" });
  assert.deepEqual(run(program, ["a", "b"], complete(1), fire(1)), { waits: [[2, "element", "task"]], status: "running" });
  assert.deepEqual(run(program, ["a", "b"], complete(1), fire(1), complete(2)), { waits: [[2, "job", "job"]], status: "running" });
  assert.deepEqual(run(program, ["a", "b"], complete(1), fire(1), complete(2), fire(2)), { waits: [], status: "completed" });
});

/** The published scopes of `T`'s instances after each stimulus, as `role:activation name=value,...`. */
function instanceScopes(program: Json, ...stimuli: Json[]): string[][] {
  const begin = { kind: "start", commandId: "start", instanceId: instance, variables: variables(["a", "b"]) };
  const trace = (runScenario(program, { kind: "scenario", id: "scopes", profile: "p",
    stimuli: [begin, ...stimuli.map((stimulus, index) => ({ commandId: `c${String(index)}`, ...stimulus }))] }) as { trace: Json[] }).trace;
  assert.deepEqual(trace.filter((entry) => entry["kind"] === "command").map((entry) => entry["outcome"]),
    Array(stimuli.length + 1).fill("committed"));
  return trace.filter((entry) => entry["kind"] === "state").map((state) => ((state["scopes"] ?? []) as Json[])
    .filter((entry) => (entry["scope"] as Json)["elementId"] === "T" && (entry["scope"] as Json)["role"] !== "multiInstanceBody")
    .map((entry) => {
      const key = entry["scope"] as Json;
      const values = (entry["variables"] as Json[]).map((binding) =>
        `${String(binding["name"])}=${JSON.stringify((binding["value"] as Json)["value"])}`);
      return `${String(key["role"])}:${String(key["activation"])} ${values.join(",")}`;
    }));
}

test("an instance waiting for its job publishes its scope under the job's anchor, apart from a running instance's", () => {
  // The second instance completes first: its job's anchor is the job counter's first, as the running first instance is
  // the element counter's, so the scope is named by role as well as activation (CIB shows a transition instance there).
  assert.deepEqual(instanceScopes(looping("parallel"), complete(2), fire(1)).slice(1), [
    ["multiInstanceInstance:1 item=\"a\"", "multiInstanceInstanceJob:1 item=\"b\",result=\"done\""],
    ["multiInstanceInstance:1 item=\"a\""],
  ]);
});

test("a sequential loop begins its next instance only when the completed instance's job runs", () => {
  const program = looping("sequential");
  assert.deepEqual(run(program, ["a", "b"], complete(1)), { waits: [[1, "job", "job"]], status: "running" });
  assert.deepEqual(run(program, ["a", "b"], complete(1), fire(1)), { waits: [[2, "element", "task"]], status: "running" });
  assert.deepEqual(run(program, ["a", "b"], complete(1), fire(1), complete(2), fire(2)), { waits: [], status: "completed" });
});

test("instance jobs number on the job counter in completion order, whatever the instances' item order", () => {
  const program = looping("parallel");
  assert.deepEqual(run(program, ["a", "b", "c"], complete(3), complete(1)),
    { waits: [[2, "element", "task"], [1, "job", "job"], [2, "job", "job"]], status: "running" });
});

test("the body's own asyncAfter job numbers after its instances' jobs on the one job counter", () => {
  // CIB counts both at the element: its instances' at `<id>`, the body's at `<id>#multiInstanceBody` (R-02).
  const program = looping("parallel", {}, { asyncAfter: true });
  assert.deepEqual(run(program, ["a", "b"], complete(2), complete(1), fire(1), fire(2)),
    { waits: [[3, "job", "job"]], status: "running" });
  assert.deepEqual(run(program, ["a", "b"], complete(2), complete(1), fire(1), fire(2), fire(3)), { waits: [], status: "completed" });
});

test("a completion condition is read when an instance's job runs, removing the other instances and their jobs", () => {
  const program = looping("parallel", { completionCondition: { variable: { name: "flag" } } });
  const drive = (...stimuli: Json[]) => observed(program, driveFrom(program, variables(["a", "b"], true), ...stimuli));
  assert.deepEqual(drive(complete(1), complete(2)), { waits: [[1, "job", "job"], [2, "job", "job"]], status: "running" });
  assert.deepEqual(drive(complete(1), complete(2), fire(2)), { waits: [], status: "completed" });
});

test("the output collection gathers each instance's writes in item order once its job ran", () => {
  // The collection is written where no scope declares it, the instance's root under CIB (`undeclaredWrite`).
  const program = withOptions(looping("parallel", { outputCollection: "results" }), { undeclaredWrite: "atInstanceRoot" });
  const results = (outcome: Outcome) => variablesOf(committedState(outcome).variables)
    .flatMap(([, bindings]) => bindings.filter(([name]) => name === "results").map(([, value]) => value));
  assert.deepEqual(results(driveFrom(program, variables(), complete(2, "y"), complete(1, "x"))), []);
  assert.deepEqual(results(driveFrom(program, variables(), complete(2, "y"), complete(1, "x"), fire(1), fire(2))),
    [{ tag: "stringList", items: ["x", "y"] }]);
});

test("a cardinality loop stands one job per completed instance, as a collection loop does", () => {
  const program = looping("parallel", {
    count: { cardinality: { count: { variable: { name: "count" } } } }, inputDataItem: null, inputDataItemName: null,
    associations: [],
  });
  const counted = [{ name: "count", value: { kind: "integer", value: 2 } }];
  assert.deepEqual(observed(program, driveFrom(program, counted, complete(2))),
    { waits: [[1, "element", "task"], [1, "job", "job"]], status: "running" });
  assert.deepEqual(observed(program, driveFrom(program, counted, complete(2), complete(1), fire(1), fire(2))),
    { waits: [], status: "completed" });
});

/**
 * `S -> T -> C`, `T` looping in parallel over `items` with its instances marked `asyncAfter` and `over` on its loop,
 * `C` a Task neither of whose conditioned flows holds, so a run that reaches it fails (CIB-INT-0012) and fails the job
 * it runs in.
 */
const failingAfter = (over: Json, env: Json = {}): Json => withOptions(wired({
  ...base(),
  elements: [
    start("S"), activity("T", userWork(), { multiInstance: loop({ asyncAfter: true, ...over }), ...env }), activity("C", "none"),
    end("E1"), end("E2"),
  ],
  flows: [flow("f1", "S", "T"), flow("f2", "T", "C"), flow("f3", "C", "E1", simpleBoolean(false)), flow("f4", "C", "E2", simpleBoolean(false))],
}), { continuationFailure: "incident", technicalFailure: "incident", incidentProcessCancellation: true, branchSchedule: "declarationDepthFirst" });

/** The kind, role, retries and due time of each of `T`'s open items. */
function retried(outcome: Outcome): unknown[] {
  return valuesOf(committedState(outcome).openItems).filter((item) => item.element === "T").map((item) => {
    const kind = item.kind as { tag: string; detail?: { retries?: unknown; dueMs?: unknown } };
    return [kind.tag, kind.detail?.retries, kind.detail?.dueMs];
  });
}

test("an instance's job whose run fails keeps the instance uncounted and retries at its loop's retry cycle", () => {
  // CIB sets the loop's `camunda:failedJobRetryTimeCycle` on the inner activity, whose `async-after` job this is, and the
  // element's own only on `<id>#multiInstanceBody` (`DefaultFailedJobParseListener.java:163-174`).
  const program = failingAfter({ retryCycles: [literalValue("R2/PT5S")] }, { retryCycles: [literalValue("PT30S")] });
  // The first job counts its instance; the second's count exhausts the body, whose leave reaches `C` and fails the run.
  assert.deepEqual(retried(driveFrom(program, variables(), complete(1), complete(2), fire(1))), [["job", null, 0]]);
  assert.deepEqual(retried(driveFrom(program, variables(), complete(1), complete(2), fire(1), fire(2))), [["job", 1, 5000]]);
});

test("a loop marked asyncAfter publishes its instances' job definition under the element, after its body's", () => {
  assert.deepEqual((definitionCapabilities(decoded(looping("parallel", {}, { asyncAfter: true }))) as Json)["jobDefinitions"], [
    { elementId: "T", subject: "multiInstanceBody", kind: "asyncAfter" },
    { elementId: "T", subject: "element", kind: "asyncAfter" },
  ]);
});

test("admission admits a loop whose instances are marked asyncAfter, under both schedules", () => {
  for (const branchSchedule of ["orderInvariant", "declarationDepthFirst"]) {
    for (const mode of ["parallel", "sequential"]) {
      assert.equal(admit(decoded(withOptions(looping(mode), { branchSchedule }))), null, `${branchSchedule} ${mode}`);
    }
  }
});
