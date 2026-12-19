/**
 * An occurrence's public identity names the counter that numbered it (`OccurrenceRef.role`), because a Multi-Instance
 * body and its first instance share element and activation (CIB gives the body an activity of its own,
 * `BpmnParse.java:185`). On the wire the role is optional and absent for the element's own counter, so every identity
 * of an instance keeps its bytes; the body's is `"role": "multiInstanceBody"`. An input addressed to the body's
 * identity never reaches an instance's effect or incident, and one addressed to an instance never reaches the body.
 *
 * `Start → T → End`, `T` a parallel Multi-Instance Service Task over `items` under CIB's counter locals
 * (CIB-INT-0018), whose body holds `nrOfInstances` and each instance its `loopCounter`.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { fixture, runScenario, stimulusFromJson } from "./lean-paired.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;
const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });
const envelope: Json = { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] };

const program: Json = {
  ...slice,
  options: {
    ...(slice["options"] as Json), evaluator: "juel", multiInstanceBinding: "loopReferences", localValues: "activityLocals",
    multiInstanceCounters: "cibLocals", branchSchedule: "declarationDepthFirst", multiInstanceInputFailure: "rollback",
    multiInstanceCount: "javaInt", technicalFailure: "incident", undeclaredWrite: "atInstanceRoot",
  },
  elements: [
    { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: ["To_T"], initiator: null, form: { key: null, fields: [], ref: null }, envelope } } },
    { activity: { header: header("T", "serviceTask"), payload: {
      work: { service: { payload: { protocol: "urn:p", operation: "urn:o", keyed: false, declared: null, delegateRoot: null, resultVariable: null, fields: [], taskDefinition: false, properties: [], connector: null } } },
      envelope: { incoming: ["To_T"], outgoing: ["To_End"], inputs: [], outputs: [], boundaries: [], multiInstance: {
        mode: "parallel", count: { collection: { items: { variable: { name: "items" } } } }, elementVariable: null,
        completionCondition: null, inputDataItem: "DataInput_Item", outputDataItem: null, outputCollection: null,
        asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], loopDataInputRef: null,
        inputDataItemName: "item", associations: [],
        behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [],
      }, compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [] } } } },
    { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish",
      incoming: ["To_End"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope } } },
  ],
  flows: [{ id: "To_T", source: "Start", target: "T", condition: null, immediate: true, listeners: [] }, { id: "To_End", source: "T", target: "End", condition: null, immediate: true, listeners: [] }],
};

const instance: Json = { processInstanceId: "I", elementId: "T", activation: 1 };
const body: Json = { ...instance, role: "multiInstanceBody" };

const start: Json = { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] };
const fail = (commandId: string, occurrence: Json): Json => ({ kind: "effectResult", commandId, occurrence, outcome: { kind: "technicalFailure" } });
const succeed = (commandId: string, occurrence: Json): Json =>
  ({ kind: "effectResult", commandId, occurrence, outcome: { kind: "success", outputs: [] } });
const retry = (commandId: string, occurrence: Json): Json =>
  ({ kind: "command", commandId, occurrence, action: { kind: "retryIncident", generation: 1 } });
const setLoopCounter = (commandId: string, occurrence: Json): Json => ({
  kind: "command", commandId, occurrence, action: { kind: "setVariables", values: [{ name: "loopCounter", value: { kind: "integer", value: 7 } }] },
});

type Trace = ReadonlyArray<Json>;
const run = (stimuli: Json[]): Trace => (runScenario(program, { kind: "scenario", id: "role", profile: "p", stimuli }) as { trace: Trace }).trace;

/** Per command, its outcome and, for a rejection, its code. */
const outcomes = (trace: Trace): string[] => trace.filter((entry) => entry["kind"] === "command")
  .map((entry) => `${String(entry["commandId"])}:${String(entry["outcome"])}${entry["code"] === undefined ? "" : `:${String(entry["code"])}`}`);

const lastState = (trace: Trace): Json => [...trace].reverse().find((entry) => entry["kind"] === "state")!;

/** The published waits of the last state as `kind:id`, the identity as the wire writes it. */
const waits = (trace: Trace): string[] =>
  (lastState(trace)["openWaits"] as Json[]).map((wait) => `${String((wait["detail"] as Json)["kind"])}:${JSON.stringify(wait["id"])}`);

/** The process instance's own variables in the last state as `name=value`. */
const rootVariables = (trace: Trace): string[] => (lastState(trace)["variables"] as Json[])
  .map((variable) => `${String(variable["name"])}=${String((variable["value"] as Json)["value"])}`);

/** The published scopes of the last state as `role:activation` with their variables `name=value`. */
const scopes = (trace: Trace): string[] => (lastState(trace)["scopes"] as Json[]).map((entry) => {
  const scope = entry["scope"] as Json;
  const variables = (entry["variables"] as Json[]).map((variable) => `${String(variable["name"])}=${String((variable["value"] as Json)["value"])}`);
  return `${String(scope["role"])}:${String(scope["activation"])} ${variables.join(" ")}`;
});

test("an instance's published wait carries no role, so its identity keeps the bytes it had", () => {
  assert.deepEqual(waits(run([start])), [
    `effect:${JSON.stringify(instance)}`, `effect:${JSON.stringify({ ...instance, activation: 2 })}`,
  ]);
});

test("an effect result addressed to the body's identity reaches no instance's effect", () => {
  const trace = run([start, succeed("to-body", body), succeed("to-instance", instance)]);
  assert.deepEqual(outcomes(trace), ["start:committed", "to-body:rejected:unknown-effect", "to-instance:committed"]);
});

test("an instance's incident is retried by the instance's identity and never by the body's", () => {
  // The effect's job runs three times before its incident opens.
  const failing = [fail("fail-1", instance), fail("fail-2", instance), fail("fail", instance)];
  const trace = run([start, ...failing, retry("retry-body", body), retry("retry-instance", instance)]);
  assert.deepEqual(outcomes(trace), ["start:committed", "fail-1:committed", "fail-2:committed", "fail:committed",
    "retry-body:rejected:unknown-incident", "retry-instance:committed"]);
  assert.deepEqual(waits(run([start, ...failing])), [
    `incident:${JSON.stringify(instance)}`, `effect:${JSON.stringify({ ...instance, activation: 2 })}`,
  ]);
});

test("a variable command addressed to the body acts from the body's scope, one addressed to an instance from the instance's", () => {
  const toInstance = run([start, setLoopCounter("to-instance", instance)]);
  assert.deepEqual(rootVariables(toInstance), ["items=a,b"]);
  assert.deepEqual(scopes(toInstance), [
    "multiInstanceBody:1 nrOfActiveInstances=2 nrOfCompletedInstances=0 nrOfInstances=2",
    "multiInstanceInstance:1 item=a loopCounter=7",
    "multiInstanceInstance:2 item=b loopCounter=1",
  ]);
  const toBody = run([start, setLoopCounter("to-body", body)]);
  assert.deepEqual(outcomes(toBody), ["start:committed", "to-body:committed"]);
  // The body's scope holds no `loopCounter`, so the write goes outward to the instance root (`undeclaredWrite =
  // atInstanceRoot`, `cibseven-2.2.0`'s reading), and no instance's own counter changes.
  assert.deepEqual(rootVariables(toBody), ["items=a,b", "loopCounter=7"]);
  assert.deepEqual(scopes(toBody), [
    "multiInstanceBody:1 nrOfActiveInstances=2 nrOfCompletedInstances=0 nrOfInstances=2",
    "multiInstanceInstance:1 item=a loopCounter=0",
    "multiInstanceInstance:2 item=b loopCounter=1",
  ]);
});

const stimulusCode = (occurrence: unknown): string => {
  const decoded = stimulusFromJson(succeed("c", occurrence as Json));
  return decoded.ok ? "accepted" : decoded.refusal.split(":")[0] ?? decoded.refusal;
};

test("the role is decoded when it names the body or a job, and the element's own counter is spelled by absence only", () => {
  assert.equal(stimulusCode(instance), "accepted");
  assert.equal(stimulusCode(body), "accepted");
  assert.equal(stimulusCode({ ...instance, role: "element" }), "codec.malformed");
  assert.equal(stimulusCode({ ...instance, role: "job" }), "accepted");
  assert.equal(stimulusCode({ ...instance, role: 1 }), "codec.malformed");
});

test("an Error exit's counter is refused by name, since it numbers a compensation run's trigger and no occurrence", () => {
  const decoded = stimulusFromJson(succeed("c", { ...instance, role: "errorExit" } as Json));
  assert.equal(decoded.ok, false);
  assert.match(decoded.ok ? "" : decoded.refusal, /unknown occurrence role errorExit/u);
});

// The Temporal host stores committed state in its in-memory form, so an always-present element role would cost state
// bytes under the ratified bound (PC-QUALIFY-10); the guard is the decoded input's own members.
test("a decoded identity holds the element's own counter by absence and the body's by its name", () => {
  const held = (occurrence: Json): Readonly<Record<string, unknown>> => {
    const decoded = stimulusFromJson(succeed("c", occurrence));
    assert.ok(decoded.ok);
    return (decoded.value[1] as unknown as { readonly payload: { readonly occurrence: Readonly<Record<string, unknown>> } }).payload.occurrence;
  };
  assert.equal(Object.hasOwn(held(instance), "role"), false);
  assert.equal(held(body)["role"], "multiInstanceBody");
});

test("an occurrence identity round-trips through the wire with its role, an absent role read and written as the element's", () => {
  const linearized = fixture("linearizeReceivers", [], { waiting: [{ processInstanceId: "I", occurrences: [instance, body] }], starts: [] });
  assert.deepEqual(linearized, [{ kind: "occurrence", occurrence: instance }, { kind: "occurrence", occurrence: body }]);
});

test("two cascade instances started from a body's and an instance's identity are distinct", () => {
  const id = (emitter: Json): unknown => fixture("instanceId", [], { commandId: "c", deploymentId: 1, startEvent: "S", emitter });
  assert.notEqual(id(instance), id(body));
  assert.equal(id(instance), "start:1:c:1:1:1:S:9:1:I:1:T:1");
});
