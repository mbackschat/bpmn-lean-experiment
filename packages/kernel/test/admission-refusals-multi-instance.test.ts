/**
 * Refusal tests of `admission/multi-instance.ts`: the kernel runs one User Task or Service Task per item of an input
 * collection it reads once on entry, gives each instance its item through a data item, takes a User Task's result
 * through its output data item and a Service Task's as the empty OutputSet, and reads a completion condition only as
 * Simple Boolean. Every other loop shape is refused whole. Under the standards schedule (`orderInvariant`) a parallel
 * loop whose instances race one another where they begin is refused (`concurrentInstances`). Under `Evaluator.juel` the Multi-Instance level admits JUEL,
 * a variable read and text at the cardinality, collection and completion sites, with the profile options it reads
 * (docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md, "Multi-Instance level").
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, callWork, catchEvent, definitionRef, end, flow, foreign, gateway, juel, literalValue, bool, loop, mapping, receiveWork,
  base, refusalOf, refusalTests, scope, serviceWork, signal, simpleBoolean, start, task, text, userWork, variable, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

/** `T` becomes a User Task running the loop `loop(over)`, with the envelope `env`. */
const looping = (over: Json = {}, env: Json = {}) => task(activity("T", userWork(), { multiInstance: loop(over), ...env }));

const admitted = looping();

/** A submission installing variables (CIB-EXT-0005) beside the output collection BPMN 2.0.2 §13.3.7 aggregates. */
const installsAggregating = { submission: "installsVariables", undeclaredWrite: "atInstanceRoot", multiInstanceOutputs: "aggregates" };

/** The options the Multi-Instance level reads under CIB; `over` replaces some. */
const cibLoop = (over: Json = {}) => (program: Json): Json => withOptions(program, {
  evaluator: "juel", multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst",
  multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt", ...over,
});
/** `T` loops under the CIB options. */
const juelLooping = (over: Json = {}, options: Json = {}) => (program: Json): Json => cibLoop(options)(looping(over)(program));
const cardinality = (count: Json): Json => ({ count: { cardinality: { count } }, inputDataItem: null, inputDataItemName: null, associations: [] });
const counter = (name: string): Json => juel({ identifier: { name } }, { integer: { digits: "1" } }, { binary: { payload: { op: "eq", left: 0, right: 1 } } });

/** `T` loops under the CIB options with the item local `item` and the own input mappings `inputs`. */
const ownInputs = (...inputs: Json[]) => (program: Json): Json =>
  cibLoop()(looping({ inputDataItemName: "item", associations: [] }, { inputs })(program));
const present = (name: string): Json => ({ simpleBoolean: { body: { isPresent: { name } } } });
/** `ownInputs` read by the Simple Boolean evaluator, which has no CIB counters. */
const plainOwnInputs = (...inputs: Json[]) => (program: Json): Json =>
  cibLoop({ evaluator: "simpleBoolean", multiInstanceCounters: "none" })(looping({ inputDataItemName: "item", associations: [] }, { inputs })(program));
/** `T` becomes a looping Sub-Process under the CIB options whose User Task `C` has the output mappings `outputs`. */
const nestedOutputs = (...outputs: Json[]) => (program: Json): Json => cibLoop()(append(
  task(scope("T", "embedded", { children: ["C"] }, { multiInstance: loop({ outputDataItem: null, inputDataItemName: "item", associations: [] }) }))(program),
  activity("C", userWork(), { outputs }, "T")));

/** `T` becomes a Service Task running the loop `loop(over)` without an output data item (PC-MI-02). */
const effects = (over: Json = {}) =>
  task(activity("T", serviceWork(), { multiInstance: loop({ outputDataItem: null, ...over }) }));

/**
 * `T` becomes a Sub-Process looping by `loop(over)`, without an output data item, whose instance runs from `TS` to `TE`
 * through `elements`; `path` names the elements in order from `TS` to `TE`, and `flows` adds the flows off that path.
 */
const instances = (over: Json, path: string[] = [], elements: Json[] = [], flows: Json[] = []) => (program: Json): Json => {
  const chain = ["TS", ...path, "TE"];
  return withFlows(append(task(scope("T", "embedded", {}, { multiInstance: loop({ outputDataItem: null, ...over }) }))(program),
    start("TS", null, [], "T"), end("TE", "none", "T"), ...elements),
  ...chain.slice(1).map((id, index) => flow(`t${String(index)}`, chain[index]!, id)), ...flows);
};
/** `T` becomes a Sub-Process looping by `loop(over)`, without a start Event, whose `elements` without an incoming flow
 * begin implicitly (`scopeStart: implicit`). */
const implicitInstances = (over: Json, elements: Json[], flows: Json[] = []) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded", {}, { multiInstance: loop({ outputDataItem: null, ...over }) }))(program), ...elements),
    ...flows);
const itemIsB: Json = { simpleBoolean: { body: { stringEquals: { name: "item", value: "b" } } } };
const review = activity("R", userWork(), {}, "T");
/** The inner Sub-Process `N`, `NS → NE`, whose output writes `x` from the item when it completes. */
const writesX: [Json[], Json[]] = [[
  scope("N", "embedded", {}, { outputs: [mapping("x", variable("item"), "dataAssociation")] }, "T"),
  start("NS", null, [], "N"), end("NE", "none", "N"),
], [flow("n1", "NS", "NE")]];
/**
 * The Call `C` writing `x` from a literal copied through the called process `Q`, `QS → QE`, which returns in the same
 * closure. Its input reads no name: one that reads a name, the instance's item included, may hold (B5,
 * `held-loop-item.test.ts`), and its release would race the other instances' writes whatever wait precedes it.
 */
const callsQ: [Json[], Json[]] = [[
  activity("C", callWork({ calledElement: text("Q"), inputs: [mapping("din", literalValue({ kind: "string", value: "a" }), "dataAssociation")],
    outputs: [mapping("x", variable("din"), "dataAssociation")] }), {}, "T"),
  start("QS"), end("QE"),
], [flow("q1", "QS", "QE")]];
const withCalled = (shape: (program: Json) => Json) => (program: Json): Json =>
  ({ ...shape(program), processes: [{ definition: definitionRef("Q"), children: ["QS", "QE"], variables: ["din"], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] });
/** The Parallel split `P` into the plain Tasks `A` and `B`, joined by `J`. */
const forkJoin: [Json[], Json[]] = [[
  gateway("P", "parallel", {}, "T"), activity("A", "none", {}, "T"), activity("B", "none", {}, "T"), gateway("J", "parallel", {}, "T"),
], [flow("pa", "P", "A"), flow("pb", "P", "B"), flow("aj", "A", "J"), flow("bj", "B", "J")]];
const cibSchedule = (shape: (program: Json) => Json) => (program: Json): Json =>
  withOptions(shape(program), { branchSchedule: "declarationDepthFirst" });

/** A `complexBehaviorDefinition` throwing its Event when the Simple Boolean condition holds. */
const complexBehavior: Json = { condition: simpleBoolean(), throwsEvent: true };

export const rows: readonly Row[] = [
  {
    code: "multiInstance.behavior",
    description: "a loop throwing an Event for each completing instance (behavior None)",
    mutate: looping({ behavior: "none", noneBehaviorEventRef: "SignalDefinition" }),
    control: admitted,
  },
  {
    code: "multiInstance.behavior",
    description: "a loop throwing an Event for its first completing instance (behavior One)",
    mutate: looping({ behavior: "one" }),
    control: admitted,
  },
  {
    code: "multiInstance.behavior",
    description: "a loop whose complex behavior definitions decide its Events (behavior Complex)",
    mutate: looping({ behavior: "complex", complexBehaviors: [complexBehavior] }),
    control: admitted,
  },
  {
    code: "multiInstance.behavior",
    description: "a looping Sub-Process throwing an Event for each completing instance",
    mutate: instances({ behavior: "none" }),
    control: instances({}),
  },
  {
    code: "multiInstance.behaviorEvent",
    description: "a loop of behavior All naming the Event behavior One throws",
    mutate: looping({ oneBehaviorEventRef: "SignalDefinition" }),
    control: admitted,
  },
  {
    code: "multiInstance.behaviorEvent",
    description: "a loop of behavior All naming the Event behavior None throws",
    mutate: looping({ noneBehaviorEventRef: "SignalDefinition" }),
    control: admitted,
  },
  {
    code: "multiInstance.complexBehavior",
    description: "a loop of behavior All with a complex behavior definition",
    mutate: looping({ complexBehaviors: [complexBehavior] }),
    control: admitted,
  },
  {
    code: "expression.outsideSimpleBoolean",
    description: "a collection that is a JUEL expression under Simple Boolean",
    mutate: looping({ count: { collection: { items: juel({ identifier: { name: "items" } }, { dot: { base: 0, property: "all" } }) } } }),
    control: admitted,
  },
  {
    code: "expression.outsideSimpleBoolean",
    description: "a collection that is a foreign expression",
    mutate: looping({ count: { collection: { items: foreign() } } }),
    control: admitted,
  },
  {
    code: "expression.outsideSimpleBoolean",
    description: "a completion condition that is a foreign expression",
    mutate: looping({ completionCondition: foreign() }),
    control: looping({ completionCondition: simpleBoolean() }),
  },
  {
    code: "multiInstance.collectionExpression",
    description: "a collection that is a literal",
    mutate: looping({ count: { collection: { items: literalValue(bool(true)) } } }),
    control: admitted,
  },
  {
    code: "multiInstance.collectionExpression",
    description: "a collection that is a Simple Boolean expression",
    mutate: looping({ count: { collection: { items: simpleBoolean() } } }),
    control: admitted,
  },
  {
    code: "multiInstance.cardinality",
    description: "a loop counted by a cardinality",
    mutate: looping({ count: { cardinality: { count: literalValue({ kind: "integer", value: 3 }) } } }),
    control: admitted,
  },
  {
    code: "multiInstance.completionConditionExpression",
    description: "a completion condition that is a variable read",
    mutate: looping({ completionCondition: variable("done") }),
    control: looping({ completionCondition: simpleBoolean() }),
  },
  {
    code: "multiInstance.completionConditionExpression",
    description: "a completion condition that is a literal",
    mutate: looping({ completionCondition: literalValue(bool(true)) }),
    control: looping({ completionCondition: simpleBoolean() }),
  },
  {
    code: "multiInstance.elementVariable",
    description: "a loop naming an element variable",
    mutate: looping({ elementVariable: "element" }),
    control: admitted,
  },
  {
    code: "multiInstance.elementVariable",
    description: "under the loop references binding, an element variable beside an inputDataItem, whose name CIB sets over it",
    mutate: juelLooping({ elementVariable: "element", inputDataItemName: "item", associations: [] }),
    control: juelLooping({ elementVariable: "element", inputDataItem: null, inputDataItemName: null, associations: [] }),
  },
  {
    code: "profile.multiInstanceCollection.sequentialReread",
    description: "a profile re-reading a sequential collection while aggregating outputs, for a program with a loop",
    mutate: (program: Json) => withOptions(looping({ mode: "sequential" })(program),
      { multiInstanceCollection: "sequentialReread", multiInstanceOutputs: "aggregates" }),
    control: (program: Json) => withOptions(looping({ mode: "sequential" })(program),
      { multiInstanceCollection: "sequentialReread", multiInstanceOutputs: "none" }),
  },
  {
    code: "multiInstance.inputDataItem",
    description: "a loop without an input data item",
    mutate: looping({ inputDataItem: null }),
    control: admitted,
  },
  {
    code: "multiInstance.outputDataItem",
    description: "a loop without an output data item",
    mutate: looping({ outputDataItem: null }),
    control: admitted,
  },
  {
    code: "multiInstance.outputDataItem",
    description: "a loop aggregating an output collection without an output data item, whose submission installs variables",
    mutate: (program: Json) => withOptions(looping({ outputDataItem: null, outputCollection: "results" })(program), installsAggregating),
    control: (program: Json) => withOptions(looping({ outputCollection: "results" })(program), installsAggregating),
  },
  {
    code: "multiInstance.instanceResult",
    description: "a Service Task loop naming an output data item, which the effect's empty OutputSet never fills",
    mutate: effects({ outputDataItem: "result" }),
    control: effects(),
  },
  {
    code: "multiInstance.instanceResult",
    description: "a Service Task loop naming an output collection",
    mutate: effects({ outputCollection: "results" }),
    control: effects(),
  },
  {
    code: "multiInstance.mappings",
    description: "a loop on an Activity with an input mapping",
    mutate: looping({}, { inputs: [mapping("x", variable("y"))] }),
    control: admitted,
  },
  {
    code: "multiInstance.mappings",
    description: "a loop on an Activity with an output mapping",
    mutate: looping({}, { outputs: [mapping("x", variable("y"))] }),
    control: admitted,
  },
  {
    code: "multiInstance.mappings",
    description: "under the loop references binding, a loop on an Activity with an output mapping, a CIB deployment error",
    mutate: (program: Json) => cibLoop()(looping({}, { outputs: [mapping("x", variable("y"))] })(program)),
    control: ownInputs(mapping("x", variable("y"))),
  },
  {
    code: "multiInstance.ownInputReadsInstance",
    description: "under the loop references binding, an own input mapping reading the item, which CIB reads outside the instance",
    mutate: ownInputs(mapping("x", variable("item"))),
    control: ownInputs(mapping("x", variable("y"))),
  },
  {
    code: "multiInstance.ownInputReadsInstance",
    description: "under the loop references binding, an own input mapping reading a counter",
    mutate: ownInputs(mapping("x", counter("loopCounter"))),
    control: ownInputs(mapping("x", juel({ identifier: { name: "y" } }))),
  },
  {
    code: "multiInstance.ownInputReadsInstance",
    description: "under the loop references binding and Simple Boolean, an own input mapping reading the item as a plain variable",
    mutate: plainOwnInputs(mapping("x", variable("item"))),
    control: plainOwnInputs(mapping("x", variable("y"))),
  },
  {
    code: "multiInstance.ownInputReadsInstance",
    description: "under the loop references binding and Simple Boolean, an own input mapping testing the item",
    mutate: plainOwnInputs(mapping("x", present("item"))),
    control: plainOwnInputs(mapping("x", present("y"))),
  },
  {
    code: "multiInstance.counterTarget",
    description: "under the CIB counters, an own input mapping writing a counter",
    mutate: ownInputs(mapping("nrOfInstances", variable("y"))),
    control: ownInputs(mapping("x", variable("y"))),
  },
  {
    code: "multiInstance.counterTarget",
    description: "under the CIB counters, an output mapping inside a Sub-Process instance writing a counter",
    mutate: nestedOutputs(mapping("loopCounter", variable("y"))),
    control: nestedOutputs(mapping("x", counter("loopCounter"))),
  },
  {
    code: "multiInstance.countAndCollection",
    description: "under Simple Boolean, a loop declaring both a cardinality and a collection",
    mutate: looping({ count: { countAndCollection: { count: variable("n"), items: variable("items") } } }),
    control: looping(),
  },
  {
    code: "multiInstance.countAndCollection",
    description: "under JUEL, a loop declaring both a cardinality and a collection",
    mutate: juelLooping({ count: { countAndCollection: { count: variable("n"), items: variable("items") } } }),
    control: juelLooping(cardinality(variable("n"))),
  },
  {
    code: "multiInstance.withoutCount",
    description: "under Simple Boolean, a loop declaring neither a cardinality nor a collection",
    mutate: looping({ count: "absent" }),
    control: looping(),
  },
  {
    code: "multiInstance.withoutCount",
    description: "under JUEL, a loop declaring neither a cardinality nor a collection",
    mutate: juelLooping({ count: "absent" }),
    control: juelLooping(cardinality(variable("n"))),
  },
  {
    code: "multiInstance.emptyCardinality",
    description: "under JUEL, a cardinality whose text is empty, which CIB refuses at deployment",
    mutate: juelLooping(cardinality(juel({ text: { value: "" } }))),
    control: juelLooping(cardinality(juel({ text: { value: " " } }))),
  },
  {
    code: "multiInstance.expressionLanguage",
    description: "under JUEL, a completion condition in a declared language other than JUEL",
    mutate: juelLooping({ completionCondition: foreign() }),
    control: juelLooping({ completionCondition: variable("done") }),
  },
  {
    code: "expression.juel.syntax",
    description: "under JUEL, a cardinality whose text the reader could not parse",
    mutate: juelLooping(cardinality({ foreign: { language: "urn:cibseven:expression-language:juel", source: "${" } })),
    control: juelLooping(cardinality(literalValue({ kind: "string", value: "3" }))),
  },
  {
    code: "expression.outsideJuel",
    description: "under JUEL, a Simple Boolean completion condition",
    mutate: juelLooping({ completionCondition: simpleBoolean() }),
    control: juelLooping({ completionCondition: counter("nrOfCompletedInstances") }),
  },
  {
    code: "expression.juel.multiInstanceCounter",
    description: "under JUEL, a counter name in the loop's own cardinality",
    mutate: juelLooping(cardinality(counter("loopCounter"))),
    control: juelLooping(cardinality(variable("n"))),
  },
  {
    code: "profile.multiInstanceCounters.none",
    description: "a JUEL profile without CIB's counters, for a program with a loop",
    mutate: juelLooping({ completionCondition: counter("loopCounter") }, { multiInstanceCounters: "none" }),
    control: juelLooping({ completionCondition: counter("loopCounter") }),
  },
  {
    code: "multiInstance.itemNamedLikeCounter",
    description: "under the CIB counters, an item named like a counter",
    mutate: juelLooping({ inputDataItemName: "nrOfInstances", associations: [] }),
    control: juelLooping(),
  },
  {
    code: "multiInstance.inputDataItem",
    description: "under JUEL, a collection loop without an input data item, which a cardinality loop needs none of",
    mutate: juelLooping({ inputDataItem: null }),
    control: juelLooping(cardinality(literalValue({ kind: "string", value: "3" }))),
  },
  {
    // BPMN 2.0.2 :5726: an inputDataItem is the item of the loopDataInput's collection; CIB refuses an element variable
    // or a named inputDataItem without a collection at deployment (`BpmnParse.java:1881-1883`).
    code: "multiInstance.itemWithoutCollection",
    description: "under JUEL, a cardinality loop naming an element variable",
    mutate: juelLooping({ ...cardinality(literalValue({ kind: "string", value: "3" })), elementVariable: "element" }),
    control: juelLooping(cardinality(literalValue({ kind: "string", value: "3" }))),
  },
  {
    code: "multiInstance.itemWithoutCollection",
    description: "under JUEL, a cardinality loop with a named input data item beside an element variable",
    mutate: juelLooping({ ...cardinality(literalValue({ kind: "string", value: "3" })), elementVariable: "element", inputDataItem: "item",
      inputDataItemName: "item", associations: [] }),
    control: juelLooping(cardinality(literalValue({ kind: "string", value: "3" }))),
  },
  {
    // CIB deploys this one: the unnamed item overwrites the element variable with none (CIB-LIM-0064).
    code: "multiInstance.itemWithoutCollection",
    description: "under JUEL, a cardinality loop with an unnamed input data item",
    mutate: juelLooping({ ...cardinality(literalValue({ kind: "string", value: "3" })), inputDataItem: "item" }),
    control: juelLooping(cardinality(literalValue({ kind: "string", value: "3" }))),
  },
  {
    code: "profile.multiInstanceInputFailure.hold",
    description: "a JUEL profile holding an unavailable loop input, for a program with a loop",
    mutate: juelLooping({}, { multiInstanceInputFailure: "hold" }),
    control: juelLooping(),
  },
  {
    // CIB's counters are Java `int`s (`MultiInstanceActivityBehavior.java:76-77`), which the standards count exceeds.
    code: "profile.multiInstanceCount.integer",
    description: "CIB's counters beside the standards count reading, for a program with a loop",
    mutate: juelLooping({}, { multiInstanceCount: "integer" }),
    control: juelLooping(),
  },
  {
    code: "profile.multiInstanceCounters.cibLocals",
    description: "a Simple Boolean profile selecting CIB's counters, for a program with a loop",
    mutate: (program: Json) => withOptions(looping()(program), { multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst" }),
    control: admitted,
  },
  {
    // BPMN 2.0.2 §13.3.7: the instances interleave in any order, so which instance's completion closes the loop is undefined.
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop with a completion condition whose instance may complete where it begins",
    mutate: instances({ completionCondition: itemIsB }),
    control: instances({ completionCondition: itemIsB }, ["R"], [review]),
  },
  {
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop with a completion condition whose instance completes past a Parallel join",
    mutate: instances({ completionCondition: itemIsB }, ["P", "J"], ...forkJoin),
    control: instances({ completionCondition: itemIsB }, ["P", "J", "R"], forkJoin[0].concat(review), forkJoin[1]),
  },
  {
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop whose instances write one name from an inner Sub-Process before they wait",
    mutate: instances({}, ["N"], ...writesX),
    control: instances({ mode: "sequential" }, ["N"], ...writesX),
  },
  {
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop whose instances write one name from a Call that returns at once",
    mutate: withCalled(instances({}, ["C"], ...callsQ)),
    control: withCalled(instances({}, ["R", "C"], callsQ[0].concat(review), callsQ[1])),
  },
  {
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop with a completion condition whose implicitly begun Task completes the instance",
    mutate: implicitInstances({ completionCondition: itemIsB }, [activity("M", "manual", {}, "T")]),
    control: implicitInstances({ completionCondition: itemIsB }, [review]),
  },
  {
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop whose instances write one name from an implicitly begun Sub-Process",
    mutate: implicitInstances({}, ...writesX),
    control: implicitInstances({ mode: "sequential" }, ...writesX),
  },
  {
    // One broadcast resumes every instance's catch in one closure, which completes the idle instances in scope order.
    code: "multiInstance.concurrentInstances",
    description: "under the standards schedule, a parallel loop with a completion condition whose instances one broadcast completes",
    mutate: instances({ completionCondition: itemIsB }, ["C"], [catchEvent("C", signal(), [], "T")]),
    control: instances({ completionCondition: itemIsB }, ["C", "R"], [catchEvent("C", signal(), [], "T"), review]),
  },
];

refusalTests("multi-instance", rows);

test("multi-instance: instances that always wait, a sequential loop and CIB's schedule are admitted", () => {
  const condition = { completionCondition: simpleBoolean() };
  assert.equal(refusalOf(looping(condition)(base())), null, "a User Task body (PC-MI-01)");
  assert.equal(refusalOf(effects(condition)(base())), null, "a Service Task body (PC-MI-02)");
  assert.equal(refusalOf(task(activity("T", receiveWork({ messageRef: "M", name: text("M") }),
    { multiInstance: loop({ outputDataItem: null, ...condition }) }))(base())), null, "a Receive Task body");
  assert.equal(refusalOf(instances({})(base())), null, "a Sub-Process body that writes nothing, without a condition");
  assert.equal(refusalOf(instances({ mode: "sequential", completionCondition: itemIsB })(base())), null, "a sequential loop");
  assert.equal(refusalOf(cibSchedule(instances({ completionCondition: itemIsB }))(base())), null, "declarationDepthFirst");
  assert.equal(refusalOf(cibSchedule(instances({}, ["N"], ...writesX))(base())), null, "declarationDepthFirst");
});

/**
 * One closure finishes a parallel loop's body at most once, which the group roots of a batch rest on (`groupsFresh`):
 * finishing it twice needs two of its instances completing in one closure, each meeting the completion condition, and
 * such a loop is refused; without a condition the body finishes only with its last instance.
 */
test("multi-instance: one closure finishes a body once, since instances completing together under a condition are refused", () => {
  const broadcast = (over: Json) => instances(over, ["C"], [catchEvent("C", signal(), [], "T")]);
  assert.equal(refusalOf(broadcast({ completionCondition: itemIsB })(base())), "multiInstance.concurrentInstances");
  assert.equal(refusalOf(broadcast({})(base())), null);
});
