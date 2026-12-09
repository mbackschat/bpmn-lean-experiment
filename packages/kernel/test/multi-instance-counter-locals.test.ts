/**
 * Under `MultiInstanceCounters.cibLocals` (CIB-INT-0018) the Multi-Instance counters are CIB's execution locals: the
 * body holds `nrOfInstances`, `nrOfActiveInstances` and `nrOfCompletedInstances`, each instance its zero-based
 * `loopCounter` beside its item (`MultiInstanceActivityBehavior.java:76-88`, `:196-198`;
 * `ParallelMultiInstanceActivityBehavior.java:64-68`, `:84-87`; `SequentialMultiInstanceActivityBehavior.java:38-45`,
 * `:47-61`, `:67-70`). The oracle is the kernel-only `scopes` publication after each step; under `none` no counter is
 * held, the standards reading of Table 10.30's instance attributes.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { runScenario } from "./lean-paired.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;
const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });

const cib: Json = {
  evaluator: "juel", multiInstanceBinding: "loopReferences", effectResultValues: "activityLocals",
  multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
};

/** `Start → T → End`, `T` a Service Task looping over `items` with the item local `item`. */
function program(mode: string, options: Json = cib): Json {
  return {
    ...slice,
    options: { ...(slice["options"] as Json), ...options },
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: ["To_T"], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [] } } } },
      { activity: { header: header("T", "serviceTask"), payload: {
        work: { service: { payload: { protocol: "urn:p", operation: "urn:o", keyed: false, declared: null, delegateRoot: null, resultVariable: null, fields: [], taskDefinition: false, properties: [] } } },
        envelope: { incoming: ["To_T"], outgoing: ["To_End"], inputs: [], outputs: [], boundaries: [], multiInstance: {
          mode, count: { collection: { items: { variable: { name: "items" } } } }, elementVariable: null,
          completionCondition: null, inputDataItem: "DataInput_Item", outputDataItem: null, outputCollection: null,
          asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], loopDataInputRef: null,
          inputDataItemName: "item", associations: [],
          behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [],
        }, compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null } } } },
      { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish",
        incoming: ["To_End"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [] } } } },
    ],
    flows: [{ id: "To_T", source: "Start", target: "T", condition: null, immediate: true }, { id: "To_End", source: "T", target: "End", condition: null, immediate: true }],
  };
}

const start: Json = { kind: "start", commandId: "start", instanceId: "I",
  variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b", "c"] } }] };
const result = (activation: number): Json => ({
  kind: "effectResult", commandId: `result-${String(activation)}`, occurrence: { processInstanceId: "I", elementId: "T", activation },
  outcome: { kind: "success", outputs: [] },
});

/** Per state, each published scope as `role:activation` with its variables `name=value`. */
function scopes(json: Json, stimuli: Json[]): string[][] {
  const trace = (runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli }) as { trace: Json[] }).trace;
  return trace.filter((entry) => entry["kind"] === "state").map((state) => (state["scopes"] as Json[]).map((entry) => {
    const scope = entry["scope"] as Json;
    const variables = (entry["variables"] as Json[]).map((variable) => `${String(variable["name"])}=${String((variable["value"] as Json)["value"])}`);
    return `${String(scope["role"])}:${String(scope["activation"])} ${variables.join(" ")}`;
  }));
}

test("a parallel body holds the count, the active and the completed instances, and each instance its loopCounter", () => {
  assert.deepEqual(scopes(program("parallel"), [start, result(2)]), [
    [
      "multiInstanceBody:1 nrOfActiveInstances=3 nrOfCompletedInstances=0 nrOfInstances=3",
      "multiInstanceInstance:1 item=a loopCounter=0",
      "multiInstanceInstance:2 item=b loopCounter=1",
      "multiInstanceInstance:3 item=c loopCounter=2",
    ],
    [
      "multiInstanceBody:1 nrOfActiveInstances=2 nrOfCompletedInstances=1 nrOfInstances=3",
      "multiInstanceInstance:1 item=a loopCounter=0",
      "multiInstanceInstance:3 item=c loopCounter=2",
    ],
  ]);
});

test("a sequential body keeps one active instance and the count from entry (CIB-INT-0002)", () => {
  assert.deepEqual(scopes(program("sequential"), [start, result(1)]), [
    ["multiInstanceBody:1 nrOfActiveInstances=1 nrOfCompletedInstances=0 nrOfInstances=3", "multiInstanceInstance:1 item=a loopCounter=0"],
    ["multiInstanceBody:1 nrOfActiveInstances=1 nrOfCompletedInstances=1 nrOfInstances=3", "multiInstanceInstance:2 item=b loopCounter=1"],
  ]);
});

/** Per state, the class of every counter local published in any scope, `unknown` where it names none. */
function counterClasses(json: Json, stimuli: Json[]): string[][] {
  const counters = new Set(["loopCounter", "nrOfInstances", "nrOfActiveInstances", "nrOfCompletedInstances"]);
  const trace = (runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli }) as { trace: Json[] }).trace;
  return trace.filter((entry) => entry["kind"] === "state").map((state) => (state["scopes"] as Json[]).flatMap((entry) =>
    (entry["variables"] as Json[]).filter((variable) => counters.has(String(variable["name"])))
      .map((variable) => `${String(variable["name"])}:${String((variable["value"] as Json)["carrier"] ?? "unknown")}`)));
}

test("every counter local is a Java Integer: at begin, at a parallel completion and at the next sequential instance", () => {
  // CIB autoboxes the `int` it computes (`MultiInstanceActivityBehavior.java:76-77`, `:196-198`).
  const integers = (count: number): string[] => [
    "nrOfActiveInstances:integer", "nrOfCompletedInstances:integer", "nrOfInstances:integer", ...Array<string>(count).fill("loopCounter:integer"),
  ];
  assert.deepEqual(counterClasses(program("parallel"), [start, result(2)]), [integers(3), integers(2)]);
  assert.deepEqual(counterClasses(program("sequential"), [start, result(1)]), [integers(1), integers(1)]);
});

test("under the standards counters no counter is held", () => {
  assert.deepEqual(scopes(program("parallel", { ...cib, evaluator: "simpleBoolean", multiInstanceCounters: "none",
    multiInstanceInputFailure: "hold", multiInstanceCount: "integer" }), [start])[0],
  ["multiInstanceInstance:1 item=a", "multiInstanceInstance:2 item=b", "multiInstanceInstance:3 item=c"]);
});
