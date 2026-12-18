/**
 * PC-MI-02: Multi-Instance Service Task bodies. Each instance opens its own effect, numbered in generation order, and
 * an effect result reaches only the instance it names. Under `MultiInstanceBinding.loopReferences` (CIB-INT-0014 in
 * docs/CIB-BPMN-RELATION-REGISTER.md) the collection is the variable the loop's `loopDataInputRef` names and the item
 * local is the `inputDataItem`'s name; the standards reading takes both from the Data Associations. The loop's own
 * `asyncBefore`/`asyncAfter` mark each instance and the envelope's mark the body (CIB-EXT-0027), which `crossed`
 * (`Kernel.State`) tells apart by the occurrence's role: a closure that fails after a crossing is `unsupported`.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { admit, decodeProgram, rootScope, runScenario, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;

const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });

type Shape = Readonly<{
  mode?: "parallel" | "sequential";
  binding?: "dataAssociations" | "loopReferences";
  resultValues?: "outputSet" | "activityLocals";
  loop?: Json;
  envelope?: Json;
  /** A Parallel Gateway forks the start into the loop and an Exclusive Gateway whose two conditions are false. */
  failingSibling?: boolean;
  /** An Exclusive Gateway whose two conditions are false follows the loop. */
  failingAfter?: boolean;
  /** `T` has no loop characteristics. */
  plain?: boolean;
}>;

/**
 * `Start → T → End`, `T` a Service Task looping over `DataInput_Items` the way the reader writes the standard form:
 * the associations read the collection from the Data Object `DataObject_Items`, which a Data Object Reference names, and
 * the item from `DataInput_Item`.
 */
function program(shape: Shape = {}): Json {
  const loop = {
    mode: shape.mode ?? "parallel",
    count: { collection: { items: { variable: { name: "DataObject_Items" } } } },
    elementVariable: null, completionCondition: null, inputDataItem: "DataInput_Item", outputDataItem: null,
    outputCollection: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [],
    loopDataInputRef: "DataInput_Items", inputDataItemName: "item", associations: [],
    behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [], ...shape.loop,
  };
  const into = shape.failingSibling === true ? "To_Fork" : "To_T";
  const outOf = shape.failingAfter === true ? "To_Choice" : "To_End";
  const task = {
    activity: {
      header: header("T", "serviceTask"),
      payload: {
        work: { service: { payload: { protocol: "urn:p", operation: "urn:o", keyed: false, declared: null, delegateRoot: null, resultVariable: null, fields: [], taskDefinition: false, properties: [], connector: null } } },
        envelope: {
          incoming: ["To_T"], outgoing: [outOf], inputs: [], outputs: [], boundaries: [], multiInstance: shape.plain === true ? null : loop,
          compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [], ...shape.envelope,
        },
      },
    },
  };
  const choice = (incoming: string): Json => ({
    gateway: {
      header: header("Choice", "exclusiveGateway"),
      payload: { kind: { exclusive: { candidates: ["Never", "Nor"], default: null } }, incoming: [incoming], outgoing: ["Never", "Nor"], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } },
    },
  });
  const never = { simpleBoolean: { body: { literal: { value: false } } } };
  const elements: Json[] = [
    { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: [into], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
    task,
    { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish",
      incoming: [...(shape.failingAfter === true ? [] : [outOf]), ...(shape.failingSibling === true || shape.failingAfter === true ? ["Never", "Nor"] : [])],
      outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
  ];
  const flows: Json[] = [{ id: outOf, source: "T", target: shape.failingAfter === true ? "Choice" : "End", condition: null, immediate: true, listeners: [] }];
  if (shape.failingSibling === true) {
    elements.push(
      { gateway: { header: header("Fork", "parallelGateway"), payload: { kind: "parallel", incoming: ["To_Fork"], outgoing: ["To_T", "To_Z"], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      choice("To_Z"));
    flows.push({ id: "To_Fork", source: "Start", target: "Fork", condition: null, immediate: true, listeners: [] },
      { id: "To_T", source: "Fork", target: "T", condition: null, immediate: true, listeners: [] },
      { id: "To_Z", source: "Fork", target: "Choice", condition: null, immediate: true, listeners: [] });
  } else {
    flows.push({ id: "To_T", source: "Start", target: "T", condition: null, immediate: true, listeners: [] });
  }
  if (shape.failingAfter === true) elements.push(choice("To_Choice"));
  if (shape.failingSibling === true || shape.failingAfter === true) {
    flows.push({ id: "Never", source: "Choice", target: "End", condition: never, immediate: true, listeners: [] }, { id: "Nor", source: "Choice", target: "End", condition: never, immediate: true, listeners: [] });
  }
  return {
    ...slice,
    options: {
      ...(slice["options"] as Json), branchSchedule: "declarationDepthFirst", multiInstanceBinding: shape.binding ?? "loopReferences",
      localValues: shape.resultValues ?? "outputSet",
    },
    elements,
    flows,
  };
}

const items = (...values: string[]): Json => ({ kind: "stringList", value: values });
const start = (collection: Json): Json => ({
  kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "DataInput_Items", value: collection }],
});
const result = (activation: number, commandId = `result-${String(activation)}`): Json => ({
  kind: "effectResult", commandId, occurrence: { processInstanceId: "I", elementId: "T", activation },
  outcome: { kind: "success", outputs: [] },
});

type Trace = ReadonlyArray<Json>;
const run = (json: Json, stimuli: Json[]): Trace =>
  (runScenario(json, { kind: "scenario", id: "mi", profile: "p", stimuli }) as { trace: Trace }).trace;

/** Per command, its outcome and the activations of `T` it leaves open. */
function journey(trace: Trace): Array<[string, unknown, number[]]> {
  const rows: Array<[string, unknown, number[]]> = [];
  for (const [index, entry] of trace.entries()) {
    if (entry["kind"] !== "command") continue;
    const state = trace[index + 1];
    const waits = state?.["kind"] === "state" ? (state["openWaits"] as Json[]) : [];
    const open = waits.map((wait) => wait["id"] as Json).filter((id) => id["elementId"] === "T").map((id) => id["activation"] as number);
    rows.push([entry["commandId"] as string, entry["outcome"], open]);
  }
  return rows;
}

const statusAfterLast = (trace: Trace): unknown => [...trace].reverse().find((entry) => entry["kind"] === "state")?.["status"];

test("a parallel Service Task body opens one effect per item in generation order and each result ends only its own", () => {
  const trace = run(program(), [start(items("same", "same", "other")), result(3), result(2), result(3, "stale-3"), result(1)]);
  assert.equal(trace[0]?.["outcome"], "committed", JSON.stringify(trace[0]));
  assert.deepEqual(journey(trace), [
    ["start", "committed", [1, 2, 3]],
    ["result-3", "committed", [1, 2]],
    ["result-2", "committed", [1]],
    ["stale-3", "rejected", [1]],
    ["result-1", "committed", []],
  ]);
  assert.equal(statusAfterLast(trace), "completed");
});

test("a sequential Service Task body opens the next effect only after the current one ended", () => {
  const trace = run(program({ mode: "sequential" }), [start(items("same", "same")), result(2, "premature-2"), result(1), result(1, "stale-1"), result(2)]);
  assert.deepEqual(journey(trace), [
    ["start", "committed", [1]],
    ["premature-2", "rejected", [1]],
    ["result-1", "committed", [2]],
    ["stale-1", "rejected", [2]],
    ["result-2", "committed", []],
  ]);
});

const patched = { ...result(1), outcome: { kind: "success", outputs: [{ name: "receipt", value: { kind: "string", value: "r1" } }] } };

test("an effect result carrying a value the empty instance OutputSet does not declare is rejected", () => {
  assert.deepEqual(journey(run(program({ mode: "sequential" }), [start(items("a")), patched])),
    [["start", "committed", [1]], ["result-1", "rejected", [1]]]);
});

test("under activity-local results a Service Task that is no instance leaves a value no mapping consumes in the process", () => {
  // CIB makes such a task no scope, so its delegate's local reaches the continuing flow execution (CIB-EXT-0015, R-49).
  const trace = run(program({ plain: true, resultValues: "activityLocals" }), [start(items("a")), patched]);
  assert.deepEqual(journey(trace), [["start", "committed", [1]], ["result-1", "committed", []]]);
  const variables = [...trace].reverse().find((entry) => entry["kind"] === "state")?.["variables"] as Json[];
  assert.ok(variables.some((entry) => entry["name"] === "receipt"));
});

test("under activity-local results an effect result value no mapping consumes ends with its instance", () => {
  const trace = run(program({ mode: "sequential", resultValues: "activityLocals" }), [start(items("a")), patched]);
  assert.deepEqual(journey(trace), [["start", "committed", [1]], ["result-1", "committed", []]]);
  const variables = [...trace].reverse().find((entry) => entry["kind"] === "state")?.["variables"] as Json[];
  assert.deepEqual(variables.map((entry) => entry["name"]), ["DataInput_Items"]);
});

function stateAfterStart(json: Json, collection: Json): State {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const input = stimulusFromJson(start(collection));
  assert.ok(input.ok);
  const outcome = step(decoded.value, null, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const locals = (state: State): unknown[] =>
  variablesOf(state.variables).filter(([scope]) => scope !== rootScope).map(([, entries]) => entries).filter((entries) => entries.length > 0);

test("the loop-reference binding reads the loop's collection variable and gives each instance its item by name", () => {
  const state = stateAfterStart(program(), items("same", "other"));
  assert.deepEqual(locals(state), [[["item", { tag: "string", value: "same" }]], [["item", { tag: "string", value: "other" }]]]);
});

test("the Data Association binding reads the associated collection, which the start does not set, and holds the token", () => {
  const trace = run(program({ binding: "dataAssociations" }), [start(items("same", "other"))]);
  assert.deepEqual(journey(trace), [["start", "committed", []]]);
  const held = stateAfterStart(program({ binding: "dataAssociations" }), items("same", "other"));
  assert.equal(valuesOf(held.slots.multiInstances).length, 0);
  assert.equal(valuesOf(held.slots.held).length, 1);
});

function startOutcome(json: Json, collection: Json): unknown {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const input = stimulusFromJson(start(collection));
  assert.ok(input.ok);
  const outcome = step(decoded.value, null, input.value[1]);
  return outcome.ok ? "committed" : outcome.failure;
}

const asyncFailure = { tag: "unsupported", code: "async-boundary-failure" };

/** The outcome of the body's job's run once the start of `collection` committed. */
function bodyJobOutcome(json: Json, collection: Json): unknown {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const input = stimulusFromJson(start(collection));
  assert.ok(input.ok);
  const started = step(decoded.value, null, input.value[1]);
  assert.ok(started.ok, JSON.stringify(started));
  const job = stimulusFromJson({ kind: "timerFire", commandId: "body-job", logicalTimeMs: 0,
    occurrence: { processInstanceId: "I", elementId: "T", activation: 1, role: "job" } });
  assert.ok(job.ok, job.ok ? "" : job.refusal);
  const ran = step(decoded.value, started.value, job.value[1]);
  return ran.ok ? "committed" : ran.failure;
}

test("an instance's begin crosses the loop's asyncBefore mark, not the envelope's asyncAfter mark", () => {
  const rolledBack = { tag: "rolledBack", code: "exclusive-gateway-no-outgoing-flow" };
  assert.deepEqual(startOutcome(program({ failingSibling: true }), items("a")), rolledBack);
  assert.deepEqual(startOutcome(program({ failingSibling: true, loop: { asyncBefore: true } }), items("a")), asyncFailure);
  assert.deepEqual(startOutcome(program({ failingSibling: true, envelope: { asyncAfter: true } }), items("a")), rolledBack);
});

test("the body's begin waits for the envelope's asyncBefore job, so its failure is the job's run's, not the loop's", () => {
  const notAList = { kind: "string", value: "a" };
  assert.deepEqual(startOutcome(program({ envelope: { asyncBefore: true } }), notAList), "committed");
  assert.deepEqual(bodyJobOutcome(program({ envelope: { asyncBefore: true } }), notAList),
    { tag: "semanticFailure", code: "multi-instance-collection", cause: "model" });
  assert.deepEqual(startOutcome(program({ loop: { asyncBefore: true } }), notAList),
    { tag: "semanticFailure", code: "multi-instance-collection", cause: "model" });
});

/** `json` under `BranchSchedule.declarationDepthFirst`, the schedule that admits an effect host's instance marks (DC8). */
const depthFirst = (json: Json): Json => ({ ...json, options: { ...(json["options"] as Json), branchSchedule: "declarationDepthFirst" } });

/** The first refusal of `json` under the depth-first schedule. */
function refusedDepthFirst(json: Json): string | null {
  const decoded = decodeProgram(depthFirst(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return admit(decoded.value);
}

test("a looping Service Task's instances' asyncAfter and its body's each stand their jobs under the depth-first schedule", () => {
  // CIB stands both as jobs: the instances' on the instance's anchor, which counts the instance when it runs (R-04), the
  // body's as the element's job on the flow the body leaves by (R-02).
  assert.equal(refusedDepthFirst(program({ loop: { asyncAfter: true } })), null);
  assert.equal(refusedDepthFirst(program({ envelope: { asyncAfter: true } })), null);
  assert.equal(refusedDepthFirst(program({})), null);
});

/** The sequential program under `CollectionRead.sequentialReread`, which the profile admits only without aggregation. */
function reread(shape: Shape = {}): Json {
  const json = program({ ...shape, mode: "sequential" });
  return { ...json, options: { ...(json["options"] as Json), multiInstanceCollection: "sequentialReread", multiInstanceOutputs: "none" } };
}

const replace = (commandId: string, collection: Json): Json => ({
  kind: "command", commandId, occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  action: { kind: "setVariables", values: [{ name: "DataInput_Items", value: collection }] },
});

test("a sequential re-read gives the next instance the item at its index in the current collection", () => {
  const trace = run(reread(), [start(items("a", "b")), replace("grow", items("a", "c", "d")), result(1)]);
  assert.deepEqual(journey(trace).at(-1), ["result-1", "committed", [2]]);
  const decoded = decodeProgram(reread());
  assert.ok(decoded.ok);
  let state: State | null = null;
  for (const stimulus of [start(items("a", "b")), replace("grow", items("a", "c", "d")), result(1)]) {
    const input = stimulusFromJson(stimulus);
    assert.ok(input.ok);
    const outcome = step(decoded.value, state, input.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
  }
  assert.ok(state !== null);
  assert.deepEqual(locals(state), [[["item", { tag: "string", value: "c" }]]]);
});

test("a re-read shorter than the next index fails the completion", () => {
  // CIB's iterator throws past the end (`MultiInstanceActivityBehavior.getElementAtIndex`).
  const stimuli = [start(items("a", "b")), replace("shorten", items("a")), result(1)];
  assert.deepEqual(journey(run(reread(), stimuli)).at(-1), ["result-1", "rolledBack", [1]]);
  assert.deepEqual(journey(run(program({ mode: "sequential" }), stimuli)).at(-1), ["result-1", "committed", [2]]);
});
