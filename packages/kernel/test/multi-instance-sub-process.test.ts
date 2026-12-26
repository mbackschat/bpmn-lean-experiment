/**
 * An embedded Sub-Process with Multi-Instance loop characteristics
 * runs one Sub-Process instance per item, each an ordinary occurrence of the Scope in a scope occurrence of its own
 * holding the item (BPMN 2.0.2 §10.3.8, §13.3.7; CIB makes the Sub-Process a scope under the body,
 * `BpmnParse.java:3887`, `:1808-1811`); the body completes once every instance's Sub-Process is quiescent. A
 * Transaction loops alike (PC-TX-03), and a Sub-Process loop naming an output data item, which no instance fills, is
 * `multiInstance.instanceResult` (PC-MI-10). The oracle is the open inner tasks per step.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { runScenario } from "./lean-paired.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;
const header = (id: string, sourceType: string, parent: string | null = null): Json =>
  ({ id, origin: { definition: null, sourceId: id }, sourceType, parent });
const envelope = (incoming: string[], outgoing: string[], over: Json = {}): Json => ({
  incoming, outgoing, inputs: [], outputs: [], boundaries: [], multiInstance: null, compensationHandlers: [], compensationAssociations: [], forCompensation: false,
  defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [], ...over,
});
const user = { user: { payload: { name: null, assignee: null, candidateUsers: [], candidateGroups: [], form: { key: null, fields: [], ref: null },
  dueDate: null, followUpDate: null, priority: null, description: null, taskListeners: [], properties: [] } } };

/** `Start → S → End`; `S` loops over `items` and runs `Inner → Review → InnerEnd`. */
function program(mode: string, kind: Json | string = "embedded", loop: Json = {}, options: Json = {}): Json {
  return {
    ...slice,
    options: { ...(slice["options"] as Json), evaluator: "juel", multiInstanceBinding: "loopReferences",
      multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
      ...options },
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: ["To_S"], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      { scope: { header: header("S", "subProcess"), payload: { kind, children: ["Inner", "Review", "InnerEnd"],
        localVariables: [], items: [], envelope: envelope(["To_S"], ["To_End"], { multiInstance: {
          mode, count: { collection: { items: { variable: { name: "items" } } } }, elementVariable: "item",
          completionCondition: null, inputDataItem: null, outputDataItem: null, outputCollection: null,
          asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], loopDataInputRef: null,
          inputDataItemName: null, associations: [],
          behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [], ...loop,
        } }) } } },
      { start: { header: header("Inner", "startEvent", "S"), payload: { subscription: null, outgoing: ["To_Review"], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      { activity: { header: header("Review", "userTask", "S"), payload: { work: user, envelope: envelope(["To_Review"], ["To_InnerEnd"]) } } },
      { event: { header: header("InnerEnd", "endEvent", "S"), payload: { role: { throw: { record: "none" } }, placement: "finish",
        incoming: ["To_InnerEnd"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish",
        incoming: ["To_End"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
    ],
    flows: [
      { id: "To_S", source: "Start", target: "S", condition: null, immediate: true, listeners: [] },
      { id: "To_Review", source: "Inner", target: "Review", condition: null, immediate: true, listeners: [] },
      { id: "To_InnerEnd", source: "Review", target: "InnerEnd", condition: null, immediate: true, listeners: [] },
      { id: "To_End", source: "S", target: "End", condition: null, immediate: true, listeners: [] },
    ],
  };
}

const complete = (activation: number): Json => ({
  kind: "command", commandId: `complete-${String(activation)}`, occurrence: { processInstanceId: "I", elementId: "Review", activation },
  action: { kind: "completeUserTask", values: [] },
});
const start: Json = { kind: "start", commandId: "start", instanceId: "I",
  variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] };

/** Per step: its outcome or the refusal code, the open `Review` activations and the instance status. */
function journey(json: Json, stimuli: Json[]): unknown[] {
  const trace = (runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli }) as { trace: Json[] }).trace;
  return trace.flatMap((entry, index) => {
    if (entry["kind"] === "deployment") return entry["outcome"] === "committed" ? [] : [[entry["outcome"], entry["code"]]];
    if (entry["kind"] !== "command") return [];
    const state = trace[index + 1];
    const waits = state?.["kind"] === "state" ? state["openWaits"] as Json[] : [];
    return [[entry["commandId"], entry["outcome"], waits.map((wait) => (wait["id"] as Json)["activation"]), state?.["status"]]];
  });
}

test("a parallel Multi-Instance Sub-Process opens every instance's inner task and completes after the last in any order", () => {
  assert.deepEqual(journey(program("parallel"), [start, complete(2), complete(1)]), [
    ["start", "committed", [1, 2], "running"], ["complete-2", "committed", [1], "running"], ["complete-1", "committed", [], "completed"],
  ]);
});

test("a sequential Multi-Instance Sub-Process opens the next instance only after the previous one is quiescent", () => {
  assert.deepEqual(journey(program("sequential"), [start, complete(2), complete(1), complete(2)]), [
    ["start", "committed", [1], "running"], ["complete-2", "rejected", [1], "running"],
    ["complete-1", "committed", [2], "running"], ["complete-2", "committed", [], "completed"],
  ]);
});

test("a Transaction loop runs its instances as a Sub-Process loop does", () => {
  assert.deepEqual(journey(program("parallel", { transaction: { payload: { method: "compensate" } } }), [start, complete(2), complete(1)]), [
    ["start", "committed", [1, 2], "running"], ["complete-2", "committed", [1], "running"], ["complete-1", "committed", [], "completed"],
  ]);
});

test("a Sub-Process loop naming an output data item no instance fills is refused", () => {
  assert.deepEqual(journey(program("parallel", "embedded", { outputDataItem: "result" }), [start]),
    [["unsupported", "multiInstance.instanceResult"]]);
});

test("a submission that rewrites an instance's loopCounter with its value continues only as a Java Integer, in both modes", () => {
  // The submission reaches the instance's own `loopCounter` (CIB-EXT-0005). CIB's sequential body reads it back as an
  // `Integer` (`SequentialMultiInstanceActivityBehavior.java:48`), so another class fails there; the kernel claims no
  // value but the one it wrote (CIB-LIM-0020).
  const installs = { submission: "installsVariables", undeclaredWrite: "atInstanceRoot" };
  const rewrite = (carrier: Json): Json => ({ ...complete(1), action: { kind: "completeUserTask",
    values: [{ name: "loopCounter", value: { kind: "integer", value: 0, ...carrier } }] } });
  const outcome = (json: Json, carrier: Json): unknown => {
    const trace = (runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli: [start, rewrite(carrier)] }) as { trace: Json[] }).trace;
    const command = trace.filter((entry) => entry["kind"] === "command").at(-1);
    return [command?.["outcome"], command?.["code"] ?? null];
  };
  for (const mode of ["parallel", "sequential"]) {
    const json = program(mode, "embedded", {}, installs);
    assert.deepEqual(outcome(json, {}), ["unsupported", "multiInstance.resultShadowsInstance"], mode);
    assert.deepEqual(outcome(json, { carrier: "long" }), ["unsupported", "multiInstance.resultShadowsInstance"], mode);
    assert.deepEqual(outcome(json, { carrier: "integer" }), ["committed", null], mode);
  }
});
