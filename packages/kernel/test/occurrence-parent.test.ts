/**
 * S13 (2) calibration spike: a begun occurrence publishes its parent's key, the occurrence owning the nearest enclosing
 * scope occurrence, `null` at the process instance's root, as CIB's activity-instance tree needs
 * (`RuntimeService#getActivityInstance`). The second input begins `Pass` inside `SP` and ends `SP` in one closure, so the
 * commit removes `SP`'s scope occurrence: the parent must have been written at begin, never derived from the committed
 * state. The Multi-Instance case shows an instance's parent is its body (role `multiInstanceBody`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runHostView } from "./lean-paired.ts";

import {
  activity, base, end, flow, loop, model, scope, start, userWork, withOptions, wired,
} from "./admission-refusal-support.ts";

type Json = Record<string, any>;

/** Each input's started facts as `element#activation <- parent`, in journal order. */
function parents(program: Json, stimuli: Json[]): string[][] {
  const run = runHostView(program, { stimuli }) as Json;
  assert.equal((run.hostViews as Json[]).length, stimuli.length, JSON.stringify(run.result));
  return (run.hostViews as Json[]).map((view) => (view.journal as Json[]).flatMap((transition) =>
    (transition.started as Json[]).map((fact) => {
      assert.deepEqual(Object.keys(fact).sort(), ["occurrence", "parent", "sourceType"]);
      const parent = fact.parent === null ? "root" : `${fact.parent.elementId}#${fact.parent.activation}:${fact.parent.role}`;
      return `${fact.occurrence.elementId}#${fact.occurrence.activation} <- ${parent}`;
    })));
}

test("a Sub-Process's children publish it as their parent, also when the closure ends it", () => {
  const program = wired(model([
    start("Start"), scope("SP", "embedded"), start("SPStart", null, [], "SP"), activity("Review", userWork(), {}, "SP"),
    activity("Pass", "manual", {}, "SP"), end("SPEnd", "none", "SP"), end("End"),
  ], [
    flow("To_SP", "Start", "SP"), flow("To_Review", "SPStart", "Review"), flow("To_Pass", "Review", "Pass"),
    flow("To_SPEnd", "Pass", "SPEnd"), flow("To_End", "SP", "End"),
  ])(base()));
  const stimuli = [
    { kind: "start", commandId: "start", instanceId: "I", variables: [] },
    { kind: "command", commandId: "review", occurrence: { processInstanceId: "I", elementId: "Review", activation: 1 }, action: { kind: "completeUserTask", values: [] } },
  ];
  assert.deepEqual(parents(program, stimuli), [
    ["Start#1 <- root", "SP#1 <- root", "SPStart#1 <- SP#1:element", "Review#1 <- SP#1:element"],
    ["Pass#1 <- SP#1:element", "SPEnd#1 <- SP#1:element", "End#1 <- root"],
  ]);
});

test("a Multi-Instance instance publishes its body as its parent", () => {
  const program = withOptions(wired(model([
    start("Start"), activity("R", userWork(), { multiInstance: loop() }), end("End"),
  ], [flow("To_R", "Start", "R"), flow("To_End", "R", "End")])(base())), {
    evaluator: "juel", multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals",
    branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
  });
  const items = { name: "items", value: { kind: "stringList", value: ["a", "b"] } };
  const [first] = parents(program, [{ kind: "start", commandId: "start", instanceId: "I", variables: [items] }]);
  assert.deepEqual(first, [
    "Start#1 <- root", "R#1 <- root", "R#1 <- R#1:multiInstanceBody", "R#2 <- R#1:multiInstanceBody",
  ]);
});
