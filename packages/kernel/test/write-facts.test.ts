/**
 * The journal holds every variable write (R-33): the scope it lands in by published identities, its kind, its value and
 * its writer, as CIB's history records them (`DefaultHistoryEventProducer.java:395-465`). A scope's entry writes too: the
 * start variables, an Activity's or a Sub-Process's inputs, a Multi-Instance's counters and item, a called instance's
 * inputs and a restored compensation snapshot. The runner shows them as `writes` beside each host view; the host's
 * journal does not carry them (`Host.publishedWrites`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runStimuli } from "./lean-paired.ts";

import {
  activity, append, base, callWork, definitionRef, end, flow, literalValue, loop, mapping, scope, start, task,
  userWork, variable, wired, withFlows,
} from "./admission-refusal-support.ts";
import { chain, compensateAll, complete, handlerScope, instance, parts, userTask } from "./compensation-support.ts";

type Json = Record<string, any>;

const str = (value: string): Json => ({ kind: "string", value });
const input = (target: string, value: string): Json => mapping(target, literalValue(str(value)));
const undeclared = { undeclaredWrite: "atInstanceRoot" };

/** A scope, or a writer, as one word: `A#1` an occurrence, `body(A#1)[0]` an instance, `undo(A#1)` a context. */
function name(json: Json): string {
  const key = (held: Json): string => `${held.role === "multiInstanceBody" ? "body:" : ""}${held.elementId}#${held.activation}`;
  switch (json.kind) {
    case "occurrence": return key(json.occurrence);
    case "item": return `${key(json.body)}[${json.index}]`;
    case "context": return `undo(${key(json.subject)})`;
    case "instance": return json.processInstanceId;
    default: return json.kind;
  }
}

const shown = (value: Json | undefined): string => value === undefined ? "" : `=${typeof value.value === "object" ? JSON.stringify(value.value) : value.value}`;

/** Each input's writes as `scope kind name=value by writer`. */
function writes(program: Json, variables: Json[], ...stimuli: Json[]): string[][] {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const all = [{ kind: "start", instanceId: instance, variables }, ...stimuli].map((stimulus, index) => ({ commandId: `c${index}`, ...stimulus }));
  const run = runStimuli(decoded.value, all) as Json;
  const views = run.hostViews as Json[];
  assert.equal(views.length, all.length, JSON.stringify(run.outcome ?? run.result));
  for (const view of views) for (const transition of view.journal as Json[]) assert.equal(transition.writes, undefined);
  return views.map((view) => ((view.writes ?? []) as Json[]).map((fact) =>
    `${name(fact.scope)} ${fact.kind} ${fact.name}${shown(fact.value)} by ${name(fact.source)}`));
}

test("a start variable is written by the process instance, in its own scope", () => {
  assert.deepEqual(writes(chain([userTask("A")], "none"), [{ name: "a", value: str("1") }, { name: "b", value: str("2") }]),
    [["I create a=1 by I", "I create b=2 by I"]]);
});

test("an Activity's inputs are written by the Activity, in its own scope", () => {
  const program = chain([activity("A", userWork(), { inputs: [input("i", "x")] })], "none", parts(), { localValues: "activityLocals" });
  assert.deepEqual(writes(program, []), [["A#1 create i=x by A#1"]]);
});

test("a Sub-Process's inputs are written by the Sub-Process, in its own scope", () => {
  const program = chain([scope("O", "embedded", {}, { inputs: [input("i", "x")] })], "none",
    parts({ elements: [start("OS", null, [], "O"), userTask("T", null, "O"), end("OE", "none", "O")], flows: [flow("o0", "OS", "T"), flow("o1", "T", "OE")] }));
  assert.deepEqual(writes(program, []), [["O#1 create i=x by O#1"]]);
});

test("a same-value write, an update and a removal are each recorded", () => {
  const command = (action: Json): Json => ({ kind: "command", occurrence: { processInstanceId: instance, elementId: "A", activation: 1 }, action });
  const program = chain([userTask("A")], "none", parts(), undeclared);
  const set = command({ kind: "setVariables", values: [{ name: "v", value: str("1") }], local: false });
  assert.deepEqual(writes(program, [{ name: "v", value: str("1") }], set, command({ kind: "removeVariables", names: ["v"], local: false })),
    [["I create v=1 by I"], ["I update v=1 by command"], ["I delete v by command"]]);
});

for (const mode of ["parallel", "sequential"]) {
  test(`a ${mode} Multi-Instance body and its first instance have different names`, () => {
    const looping = activity("A", userWork(), { multiInstance: loop({ mode, inputDataItem: "D", inputDataItemName: "item",
      count: { collection: { items: variable("items") } } }) });
    const program = chain([looping], "none", parts(), {
      multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", evaluator: "juel",
      multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
    });
    const items = { name: "items", value: { kind: "stringList", value: ["a", "b"] } };
    const entered = (index: number, item: string): string[] =>
      [`body:A#1[${index}] create item=${item} by body:A#1`, `body:A#1[${index}] create loopCounter=${index} by body:A#1`];
    const [begun] = writes(program, [items]);
    assert.deepEqual(begun!.slice(1), [
      "body:A#1 create nrOfInstances=2 by body:A#1", `body:A#1 create nrOfActiveInstances=${mode === "parallel" ? 2 : 1} by body:A#1`,
      "body:A#1 create nrOfCompletedInstances=0 by body:A#1",
      ...entered(0, "a"), ...(mode === "parallel" ? entered(1, "b") : [])]);
  });
}

test("a restored snapshot is written by its subject, in the compensation context", () => {
  const scoped = chain([scope("O", "embedded", {}, { inputs: [input("i", "x")], compensationHandlers: ["H"] })], compensateAll, parts({
    elements: [start("OS", null, [], "O"), userTask("T", null, "O"), end("OE", "none", "O")], flows: [flow("o0", "OS", "T"), flow("o1", "T", "OE")],
  }, handlerScope("H", [userTask("HT", null, "H")], "none", "O")));
  assert.deepEqual(writes(scoped, [], complete("T")), [["O#1 create i=x by O#1"], ["undo(O#1) create i=x by O#1"]]);
});

test("a called instance's inputs are written by the called instance, in its own scope", () => {
  const called = withFlows(append(task(activity("T", callWork({ inputs: [mapping("i", variable("v"), "dataAssociation")] })))(base()),
    start("CS"), activity("CT", userWork(), { incoming: [], outgoing: [] }), end("CE")), flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const program = wired({ ...called, processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true,
    declarations: [], priorities: { job: null, task: null }, listeners: [] }] });
  assert.deepEqual(writes(program, [{ name: "v", value: str("x") }]), [["I create v=x by I", "call:1:I:1:T:1 create i=x by call:1:I:1:T:1"]]);
});
