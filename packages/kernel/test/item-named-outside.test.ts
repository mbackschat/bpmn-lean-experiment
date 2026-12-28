/**
 * A model that names a Sub-Process's item from outside the Sub-Process is refused (`data.itemNamedOutside`): BPMN 2.0.2
 * §10.4.1 lets only the Sub-Process's contents access it, and the kernel's frames show an item only there, so the outside
 * element would never see a value it, a caller or a start gave that name. The refusal reads the one account the IL keeps of
 * what an element names; each row below is one place of the model that names a variable. Each program is
 * `Start → T → End` with a Sub-Process `B` beside it that declares `P`; the same place naming `Q` is no such refusal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admitAll, decodeProgram } from "./lean-paired.ts";

import {
  activity, allVariables, append, base, boundary, callWork, catchEvent, choice, computed, conditionOn, copies, criterion, definitionRef, end, eventSubProcess,
  externalWork, flow, form, itemDecl, juel, literalValue, loop, mapping, message, receiveWork, replace, ruleWork, scope, scriptWork, signalThrow, start,
  structuredMapping, task, text, throwing, timer, userWork, variable, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const CODE = "data.itemNamedOutside";
const one = literalValue({ kind: "integer", value: 1 });
/** `${name == 1}` as a node table, whose reads the account counts as every name. */
const reads = (name: string): Json => juel({ identifier: { name } }, { integer: { digits: "1" } }, { binary: { payload: { op: "eq", left: 0, right: 1 } } });
const present = (name: string): Json => ({ simpleBoolean: { body: { isPresent: { name } } } });
const when = (name: string, variableName: string | null = null): Json => ({ condition: { payload: { condition: reads(name), variableName, variableEvents: [] } } });
const calls = (over: Json): Json => activity("T", callWork({ calledElement: text("C"), ...over }));
const user = (over: Json, env: Json = {}): Json => activity("T", userWork(over), env);
const service = (resultVariable: string): Json => {
  const work = externalWork() as { service: { payload: Json } };
  return activity("T", { service: { payload: { ...work.service.payload, resultVariable } } });
};

/** `B` runs `BS → BU → BE` and declares `P`; `env` is its envelope and `inside` its task's. */
const beside = (program: Json, env: Json = {}, inside: Json = {}): Json =>
  withFlows(append(program, scope("B", "embedded", { items: ["P"] }, { incoming: [], outgoing: [], ...env }), start("BS", null, [], "B"), activity("BU", userWork(), inside, "B"), end("BE", "none", "B")),
    flow("b1", "BS", "BU"), flow("b2", "BU", "BE"));
const cib: Json = {
  evaluator: "juel", multiInstanceBinding: "loopReferences", localValues: "activityLocals", multiInstanceCounters: "cibLocals",
  multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
};
/** The elements refused as naming an item from outside, each with the Sub-Process that declares it. */
function named(program: Json): string[] {
  const decoded = decodeProgram(wired(withOptions(program, cib)));
  assert.ok(decoded.ok, JSON.stringify(decoded));
  return admitAll(decoded.value).refusals.filter(({ code }) => code === CODE).map(({ element, related }) => `${String(element)} ${related.join()}`);
}

/** Each place outside `B`: the model that names `name` there, and the element that does. */
const places: ReadonlyArray<readonly [string, string, (name: string) => Json]> = [
  ["a gateway's condition", "T", (name) => conditionOn(choice(["f2"])(base()), "f2", reads(name))],
  ["a gateway's Simple Boolean condition", "T", (name) => conditionOn(choice(["f2"])(base()), "f2", present(name))],
  ["a Task's conditional flow", "T", (name) => conditionOn(task(user({}))(base()), "f2", reads(name))],
  ["an input parameter's source", "T", (name) => task(user({}, { inputs: [mapping("x", reads(name))] }))(base())],
  ["a leaf of a structured input parameter", "T", (name) => task(user({}, { inputs: [structuredMapping("x", [{ value: { body: reads(name) } }])] }))(base())],
  ["an input parameter's own name", "T", (name) => task(user({}, { inputs: [mapping(name, one)] }))(base())],
  ["an output parameter's source", "T", (name) => task(user({}, { outputs: [mapping("x", reads(name))] }))(base())],
  ["an output parameter's target", "T", (name) => task(user({}, { outputs: [mapping(name, one)] }))(base())],
  ["a User Task's form field", "T", (name) => task(user({ form: form({ fields: [[name, "string"]] }) }))(base())],
  ["a User Task's assignee", "T", (name) => task(user({ assignee: computed(reads(name)) }))(base())],
  ["the start form's field", "S", (name) => {
    const begun = start("S") as { start: { payload: Json } };
    begun.start.payload.form = form({ fields: [[name, "string"]] });
    return replace(base(), "S", begun);
  }],
  ["the start's initiator", "S", (name) => {
    const begun = start("S") as { start: { payload: Json } };
    begun.start.payload.initiator = name;
    return replace(base(), "S", begun);
  }],
  ["a Service Task's result variable", "T", (name) => task(service(name))(base())],
  ["a script's result variable", "T", (name) => task(activity("T", scriptWork({ resultVariable: name })))(base())],
  ["a decision's result variable", "T", (name) => task(activity("T", ruleWork({ resultVariable: name })))(base())],
  ["an external task's Error expression", "T", (name) => task(activity("T", externalWork([
    { errorRef: "E", code: "E", expression: reads(name), codeVariable: null, messageVariable: null }])))(base())],
  ["a variable a Call passes in", "T", (name) => task(calls({ inputs: [mapping("x", reads(name), "callVariable")] }))(base())],
  ["the called variable a Call sets", "T", (name) => task(calls({ inputs: [mapping(name, one, "callVariable")] }))(base())],
  ["the called variable a Call reads back", "T", (name) => task(calls({ outputs: [mapping("x", variable(name), "callVariable")] }))(base())],
  ["a variable a Call writes back", "T", (name) => task(calls({ outputs: [mapping(name, one, "callVariable")] }))(base())],
  ["a Call's business key", "T", (name) => task(calls({ businessKeys: [reads(name)] }))(base())],
  ["a loop's collection", "T", (name) => task(user({}, { multiInstance: loop({ count: { collection: { items: variable(name) } } }) }))(base())],
  ["a loop's cardinality", "T", (name) => task(user({}, { multiInstance: loop({ count: { cardinality: { count: reads(name) } } }) }))(base())],
  ["a loop's completion condition", "T", (name) => task(user({}, { multiInstance: loop({ completionCondition: reads(name) }) }))(base())],
  ["a loop's element variable", "T", (name) => task(user({}, { multiInstance: loop({ inputDataItem: null, elementVariable: name }) }))(base())],
  ["a loop's output collection", "T", (name) => task(user({}, { multiInstance: loop({ outputCollection: name }) }))(base())],
  ["a Conditional boundary's condition", "T", (name) => task(user({}, { boundaries: [boundary("C", when(name))] }))(base())],
  ["a Conditional catch's variable filter", "T", (name) => task(catchEvent("T", when("other", name)))(base())],
  ["a Timer's value", "T", (name) => task(catchEvent("T", timer({ duration: { value: computed(reads(name)) } })))(base())],
  ["a Message's name", "T", (name) => task(catchEvent("T", message({ messageRef: "M", name: computed(reads(name)) })))(base())],
  ["a correlation key's value", "T", (name) => task(catchEvent("T", message({ messageRef: "M", name: text("M"), correlation: [criterion("K", variable(name))] })))(base())],
  ["a catch's output", "T", (name) => task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [mapping(name, one)]))(base())],
  ["a boundary's output", "T", (name) => task(user({}, { boundaries: [boundary("C", message({ messageRef: "M", name: text("M") }), {}, [mapping(name, one)])] }))(base())],
  ["a Signal's payload source", "T", (name) => task(throwing("T", { signal: { payload: {
    ...(signalThrow as { signal: { payload: Json } }).signal.payload, payload: copies([mapping("x", variable(name), "callVariable")]) } } }))(base())],
];

for (const [place, element, model] of places) {
  test(`${place} naming a Sub-Process's item from outside is refused`, () => {
    assert.deepEqual(named(beside(model("P"))), [`${element} B`]);
    assert.deepEqual(named(beside(model("Q"))), []);
  });
}

test("a text that only mentions the item's name, as a text literal or as a property, names no item", () => {
  const admitted: ReadonlyArray<readonly [string, Json]> = [
    ["a text literal", juel({ identifier: { name: "Q" } }, { stringLiteral: { value: "P" } }, { binary: { payload: { op: "eq", left: 0, right: 1 } } })],
    ["a property after a dot", juel({ identifier: { name: "Q" } }, { dot: { base: 0, property: "P" } })],
    ["unquoted text", juel({ text: { value: "P" } })],
  ];
  for (const [form, source] of admitted) {
    const program = beside(task(user({}, { inputs: [mapping("x", source)] }))(base()));
    assert.deepEqual(named(program), [], form);
  }
  const before = juel({ identifier: { name: "P" } }, { dot: { base: 0, property: "Q" } });
  assert.deepEqual(named(beside(task(user({}, { inputs: [mapping("x", before)] }))(base()))), ["T B"], "the base before the dot");
});

test("inside the Sub-Process every one of its elements may name the item", () => {
  assert.deepEqual(named(beside(base(), {}, {
    inputs: [mapping("x", reads("P"))], outputs: [mapping("P", one)], boundaries: [boundary("C", when("P"))],
    multiInstance: loop({ completionCondition: reads("P") }),
  })), []);
});

test("the declaring Sub-Process itself names its item from outside where it reads and writes around itself, and from inside elsewhere", () => {
  const outside: ReadonlyArray<readonly [string, Json]> = [
    ["its input's source", { inputs: [mapping("x", reads("P"))] }],
    ["its output's target", { outputs: [mapping("P", one)] }],
    ["its loop's cardinality", { multiInstance: loop({ count: { cardinality: { count: reads("P") } } }) }],
    ["its loop's output collection", { multiInstance: loop({ outputCollection: "P" }) }],
    ["its boundary's output", { boundaries: [boundary("C", message({ messageRef: "M", name: text("M") }), {}, [mapping("P", one)])] }],
    ["its boundary's Message name", { boundaries: [boundary("C", message({ messageRef: "M", name: computed(reads("P")) }))] }],
  ];
  for (const [place, env] of outside) assert.deepEqual(named(beside(base(), env)), ["B B"], place);
  assert.deepEqual(named(conditionOn(withFlows(beside(base(), { outgoing: ["o"] }), flow("o", "B", "E")), "o", reads("P"))), ["B B"], "its outgoing condition");
  const inside: ReadonlyArray<readonly [string, Json]> = [
    ["its input's target", { inputs: [mapping("P", one)] }],
    ["its output's source", { outputs: [mapping("x", reads("P"))] }],
    ["its loop's completion condition", { multiInstance: loop({ completionCondition: reads("P") }) }],
    ["its boundary's condition", { boundaries: [boundary("C", when("P"))] }],
    ["its boundary's Timer", { boundaries: [boundary("C", timer({ duration: { value: computed(reads("P")) } }))] }],
  ];
  for (const [place, env] of inside) assert.deepEqual(named(beside(base(), env)), [], place);
});

test("an Event Sub-Process waits for its start outside itself, and the start writes inside it", () => {
  const handling = (trigger: Json, outputs: Json[] = []): Json => {
    const kind = eventSubProcess(trigger, false) as { eventSubProcess: { start: Json } };
    kind.eventSubProcess.start = { ...kind.eventSubProcess.start, outputs };
    return append(base(), scope("H", kind, { items: ["P"] }, { incoming: [], outgoing: [] }), start("HS", trigger, outputs, "H"), end("HE", "none", "H"));
  };
  assert.deepEqual(named(handling(when("P"))), ["H H"]);
  assert.deepEqual(named(handling(when("other", "P"))), ["H H"]);
  assert.deepEqual(named(handling(message({ messageRef: "M", name: text("M") }), [mapping("P", one)])), []);
});

test("a Call inside the Sub-Process still names the called instance's variables, which the item hides there", () => {
  const inner = (over: Json): Json => replace(beside(base()), "BU", activity("BU", callWork({ calledElement: text("C"), ...over }), {}, "B"));
  assert.deepEqual(named(inner({ inputs: [mapping("P", variable("P"), "callVariable")] })), ["BU B"]);
  assert.deepEqual(named(inner({ inputs: [mapping("x", variable("P"), "callVariable")], outputs: [mapping("P", variable("x"), "callVariable")] })), []);
});

test("another process of the program counts as outside, since an item is told by its identifier alone", () => {
  const program: Json = {
    ...append(beside(base()), start("CS"), activity("CU", userWork(), { outputs: [mapping("P", one)] }), end("CE")),
    processes: [{ definition: definitionRef("C"), children: ["CS", "CU", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
  assert.deepEqual(named(program), ["CU B"]);
});

test("what names no variable is no such refusal: a Receive Task's Data Output, and a copy of every variable", () => {
  const received = activity("T", receiveWork({ messageRef: "M", name: text("M") }, false, { dataOutputs: [itemDecl("Out", null, false, "P")], outputSets: 1 }),
    { outputs: [mapping("x", variable("P"), "dataAssociation")] });
  assert.deepEqual(named(beside(task(received)(base()))), []);
  assert.deepEqual(named(beside(task(calls({ inputs: [allVariables()] }))(base()))), []);
});
