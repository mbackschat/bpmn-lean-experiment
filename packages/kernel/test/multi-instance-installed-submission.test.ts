/**
 * Under `SubmissionRule.installsVariables` and `UndeclaredWrite.atInstanceRoot` (CIB-EXT-0005) a Multi-Instance User
 * Task instance's submission is set through the instance's task execution, as for any task: CIB reads no `outputDataItem` (CIB-LIM-0001, `BpmnParse.java:1797-1890`), so `TaskService.complete` sets the submitted
 * name where `AbstractVariableScope#setVariable` finds it, here the root. The oracle is the instance root's variables
 * after the first completion, which the retained `multi-instance-completion-failures/user-*-final` CIB results show.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { runScenario } from "./lean-paired.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;
const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });

function program(submission: string, mode: string): Json {
  return {
    ...slice,
    options: { ...(slice["options"] as Json), submission, multiInstanceOutputs: submission === "installsVariables" ? "none" : "aggregates", undeclaredWrite: "atInstanceRoot", evaluator: "juel", multiInstanceBinding: "loopReferences",
      multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt" },
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: ["To_T"], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      { activity: { header: header("T", "userTask"), payload: {
        work: { user: { payload: { name: null, assignee: null, candidateUsers: [], candidateGroups: [], form: { key: null, fields: [], ref: null },
          dueDate: null, followUpDate: null, priority: null, description: null, taskListeners: [], properties: [] } } },
        envelope: { incoming: ["To_T"], outgoing: ["To_End"], inputs: [], outputs: [], boundaries: [], multiInstance: {
          mode, count: { collection: { items: { variable: { name: "items" } } } }, elementVariable: null,
          completionCondition: null, inputDataItem: "DataInput_Item", outputDataItem: "DataOutput_Result",
          outputCollection: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [],
          loopDataInputRef: "items", inputDataItemName: "item", associations: [],
          behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [],
        }, compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [] } } } },
      { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish",
        incoming: ["To_End"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
    ],
    flows: [{ id: "To_T", source: "Start", target: "T", condition: null, immediate: true, listeners: [] }, { id: "To_End", source: "T", target: "End", condition: null, immediate: true, listeners: [] }],
  };
}

const stimuli: Json[] = [
  { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] },
  { kind: "command", commandId: "complete-1", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
    action: { kind: "completeUserTask", values: [{ name: "DataOutput_Result", value: { kind: "string", value: "ok-1" } }] } },
];

/** The instance root's variable names after the first completion, with its outcome. */
function afterFirst(json: Json): unknown {
  const trace = (runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli }) as { trace: Json[] }).trace;
  const index = trace.findIndex((entry) => entry["commandId"] === "complete-1");
  const state = trace[index + 1]!;
  return [trace[index]!["outcome"], (state["variables"] as Json[]).map((variable) => variable["name"])];
}

test("an installed instance submission reaches the root in both modes, and the OutputSet reading keeps it in the slot", () => {
  for (const mode of ["parallel", "sequential"]) {
    assert.deepEqual(afterFirst(program("installsVariables", mode)), ["committed", ["DataOutput_Result", "items"]], mode);
    assert.deepEqual(afterFirst(program("outputSet", mode)), ["committed", ["items"]], mode);
  }
});
