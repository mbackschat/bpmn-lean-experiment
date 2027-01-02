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

import { admit, decodeProgram, runScenario, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";

import {
  activity, append, base, callWork, definitionRef, end, flow, loop, mapping, scope, start as startEvent, task, text, userWork, variable,
  wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;
const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });

const cib: Json = {
  evaluator: "juel", multiInstanceBinding: "loopReferences", localValues: "activityLocals",
  multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
};

/** `Start → T → End`, `T` a Service Task looping over `items` with the item local `item`. */
function program(mode: string, options: Json = cib): Json {
  return {
    ...slice,
    options: { ...(slice["options"] as Json), ...options },
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: ["To_T"], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      { activity: { header: header("T", "serviceTask"), payload: {
        work: { service: { payload: { protocol: "urn:p", operation: "urn:o", keyed: false, declared: null, delegateRoot: null, resultVariable: null, fields: [], taskDefinition: false, properties: [], connector: null } } },
        envelope: { incoming: ["To_T"], outgoing: ["To_End"], inputs: [], outputs: [], boundaries: [], multiInstance: {
          mode, count: { collection: { items: { variable: { name: "items" } } } }, elementVariable: null,
          completionCondition: null, inputDataItem: "DataInput_Item", outputDataItem: null, outputCollection: null,
          asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], loopDataInputRef: null,
          inputDataItemName: "item", associations: [],
          behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [],
        }, compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [] } } } },
      { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish",
        incoming: ["To_End"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
    ],
    flows: [{ id: "To_T", source: "Start", target: "T", condition: null, immediate: true, listeners: [] }, { id: "To_End", source: "T", target: "End", condition: null, immediate: true, listeners: [] }],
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

test("a Call's input copying a counter by source hands the called instance a Java Integer", () => {
  // `camunda:in source` copies the counter's typed value into the called instance (CIB-INT-0018: the class travels with
  // a copied counter); only a top-level JUEL result is written of unknown class.
  const looped = task(scope("T", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) }))(base());
  const calling = activity("C", callWork({ calledElement: text("Q"), inputs: [
    mapping("seenCounter", variable("loopCounter"), "callVariable"), mapping("seenCount", variable("nrOfInstances"), "callVariable"),
  ] }), {}, "T");
  const program = withOptions({
    ...withFlows(append(looped, startEvent("TS", null, [], "T"), calling, end("TE", "none", "T"), startEvent("QS"), activity("QU", userWork()), end("QE")),
      flow("t0", "TS", "C"), flow("t1", "C", "TE"), flow("q0", "QS", "QU"), flow("q1", "QU", "QE")),
    processes: [{ definition: definitionRef("Q"), children: ["QS", "QU", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, cib);
  const decoded = decodeProgram(wired(program));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  const stimulus = stimulusFromJson({ ...start, variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const copied = variablesOf(outcome.value.variables).flatMap(([, entries]) =>
    entries.filter(([name]) => name === "seenCounter" || name === "seenCount"));
  const key = ([name, value]: readonly [string, unknown]): string => `${name}${JSON.stringify(value)}`;
  assert.deepEqual(copied.sort((a, b) => (key(a) < key(b) ? -1 : key(a) > key(b) ? 1 : 0)), [
    ["seenCounter", { tag: "int", value: 0, carrier: "integer" }], ["seenCounter", { tag: "int", value: 1, carrier: "integer" }],
    ["seenCount", { tag: "int", value: 2, carrier: "integer" }], ["seenCount", { tag: "int", value: 2, carrier: "integer" }],
  ]);
});

/** Each command's outcome and code after `start`: `loopCounter` is an outer variable of its own there. */
function commanded(json: Json, ...commands: Json[]): unknown[] {
  const stimuli = [{ ...start, variables: [...start["variables"] as Json[], { name: "loopCounter", value: { kind: "string", value: "outer" } }] },
    ...commands.map((command, index) => ({ kind: "command", commandId: `c${String(index)}`, ...command }))];
  const { trace } = runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli }) as { trace: Json[] };
  return trace.filter((entry) => entry["kind"] === "command").slice(1).map((entry) => entry["code"] ?? entry["outcome"]);
}
const at = (elementId: string, activation: number): Json => ({ occurrence: { processInstanceId: "I", elementId, activation } });
const setting = (...names: string[]): Json => ({ action: { kind: "setVariables", values: names.toSorted().map((name) => ({ name, value: { kind: "integer", value: 0 } })) } });
/** CIB's rule for a name found nowhere, beside its counters. */
const open: Json = { ...cib, undeclaredWrite: "atInstanceRoot" };
const removing = (...names: string[]): Json => ({ action: { kind: "removeVariables", names } });

test("a variable command never changes a counter the loop holds, whatever its value and whatever else it names", () => {
  // A parallel body takes an activation of its own before its instances.
  for (const [mode, instance] of [["parallel", 2], ["sequential", 1]] as const) {
    const json = program(mode, open);
    // From an instance the search finds its own `loopCounter`, and the counts in the loop's body.
    for (const name of ["loopCounter", "nrOfInstances", "nrOfActiveInstances", "nrOfCompletedInstances"]) {
      for (const action of [setting(name), setting("item", name), removing(name), removing("item", name)]) {
        assert.deepEqual(commanded(json, { ...at("T", instance), ...action }), ["variable-loop-counter"], `${mode} ${JSON.stringify(action)}`);
      }
    }
    assert.deepEqual(commanded(json, { ...at("T", instance), ...setting("item", "fresh") }, { ...at("T", instance), ...removing("item") }), ["committed", "committed"]);
  }
});

test("a counter's name is an ordinary variable of a command that finds it outside every loop", () => {
  const whole = { processInstanceId: "I" };
  assert.deepEqual(commanded(program("parallel", open), { ...whole, ...setting("loopCounter", "nrOfInstances") }, { ...whole, ...removing("loopCounter") }),
    ["committed", "committed"]);
  const plain = task(activity("T", userWork()))(base());
  const cibPlain = withOptions(plain, open);
  assert.deepEqual(commanded(wired(cibPlain) as Json, { ...at("T", 1), ...setting("loopCounter", "nrOfInstances") }, { ...at("T", 1), ...removing("loopCounter") }),
    ["committed", "committed"]);
  // Where the loop holds no counter, the name found from an instance is the outer variable's.
  assert.deepEqual(commanded(program("parallel", { ...cib, evaluator: "simpleBoolean", multiInstanceCounters: "none", multiInstanceInputFailure: "hold", multiInstanceCount: "integer" }), { ...at("T", 2), ...removing("loopCounter") }), ["committed"]);
});
