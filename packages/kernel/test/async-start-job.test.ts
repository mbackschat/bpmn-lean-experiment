/**
 * R-37: a process start's `asyncBefore` stands a job in place of the start's begin (`programStandingStart`), after what
 * CIB runs before it makes `PROCESS_START` a job (`PvmExecutionImpl.java:278-295`): the instance's variables, the values
 * its trigger carried, and the subscriptions and Timers of the process-level Event Sub-Processes. The job's run evaluates
 * their Conditionals (`PvmAtomicOperationProcessStart.java:62-77`) and begins the start. Admission admits the
 * `asyncBefore` mark but on a called process's start (`job.asynchronous.calledStart`) and refuses every `asyncAfter`
 * (`job.asynchronous.start`), whose runs here are past it; each run goes through lean-paired.ts, so the Lean kernel
 * answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, definitionCapabilities, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, callWork, definitionRef, duration, end, eventSubProcess, flow, mapping, message, replace, scope, signal,
  start, text, userWork, variable, withEventEnvelope, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const options = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot", signalPayload: "variables", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };

/** `S -> T -> E`, `S` marked `asyncBefore` (or as `marks` says) and fired by `trigger`, `T` a User Task, beside `handlers`. */
function started(trigger: Json | null, outputs: Json[] = [], handlers: Json[] = [], marked: boolean | Json = true): Program {
  const begins = withEventEnvelope(start("S", trigger, outputs), typeof marked === "boolean" ? { asyncBefore: marked } : marked);
  const json = withFlows(append(replace(replace(base(), "S", begins), "T", activity("T", userWork())), ...handlers),
    flow("h1", "HS", "HT"), flow("h2", "HT", "HE"));
  const decoded = decodeProgram(wired({ ...withOptions(json, options), variables: ["received", "hit"] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

/** The process-level Event Sub-Process `H` on `trigger`: `HS -> HT -> HE`, `HT` a User Task. */
const handler = (trigger: Json, interrupting: boolean): Json[] => [
  scope("H", eventSubProcess(trigger, interrupting)), start("HS", trigger, [], "H"), activity("HT", userWork(), {}, "H"), end("HE", "none", "H"),
];

function run(program: Program, ...raws: readonly Json[]): Outcome {
  let state: State | null = null;
  let outcome: Outcome | null = null;
  for (const [index, raw] of raws.entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    outcome = step(program, state, input.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  assert.ok(outcome !== null);
  return outcome;
}

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const waits = (state: State): string[] => valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
const root = (state: State, name: string): unknown =>
  variablesOf(state.variables).flatMap(([, entries]) => entries.filter(([key]) => key === name).map(([, value]) => value));

const begin = (trigger?: Json, variables: Json[] = []): Json =>
  ({ kind: "start", instanceId: "I", variables, ...(trigger === undefined ? {} : { trigger }) });
const at = (elementId: string, over: Json = {}): Json => ({ processInstanceId: "I", elementId, activation: 1, ...over });
const fire = (over: Json = {}): Json => ({ kind: "timerFire", logicalTimeMs: 0, occurrence: at("S", { role: "job" }), ...over });
const order = message({ messageRef: "M", name: text("M") });
const channel = { kind: "directMessage", messageId: "M" };
const deliver: Json = { kind: "deliver", occurrence: at("HS"), trigger: { kind: "message", channel } };
const complete = (element: string, values: Json[] = []): Json =>
  ({ kind: "command", occurrence: at(element), action: { kind: "completeUserTask", values } });

/** A Condition true once `hit` is `yes`. */
const hit: Json = {
  condition: { payload: { condition: { simpleBoolean: { body: { stringEquals: { name: "hit", value: "yes" } } } }, variableName: null, variableEvents: [] } },
};
const yes = [{ name: "hit", value: str("yes") }];

test("a start marked asyncBefore stands its job with the instance's variables set, and the job's run begins it", () => {
  const program = started(null);
  const stood = committed(run(program, begin(undefined, yes)));
  assert.deepEqual(waits(stood), ["S:job"]);
  assert.equal(stood.status, "running");
  assert.deepEqual(root(stood, "hit"), [{ tag: "string", value: "yes" }]);
  const ran = committed(run(program, begin(undefined, yes), fire()));
  assert.deepEqual(waits(ran), ["T:userTask"]);
  assert.equal(committed(run(program, begin(undefined, yes), fire(), complete("T"))).status, "completed");
});

test("a Message start writes its payload at the firing, before its job stands, and the job's run writes nothing", () => {
  const program = started(order, [mapping("received", variable("Out"), "dataAssociation")]);
  const fired = begin({ kind: "message", channel, payload: str("p") });
  const stood = committed(run(program, fired));
  assert.deepEqual(waits(stood), ["S:job"]);
  assert.deepEqual(root(stood, "received"), [{ tag: "string", value: "p" }]);
  const ran = committed(run(program, fired, fire()));
  assert.deepEqual(waits(ran), ["T:userTask"]);
  assert.deepEqual(root(ran, "received"), [{ tag: "string", value: "p" }]);
  assert.deepEqual(ran.writes, []);
});

test("a Signal start writes its variables at the firing, before its job stands", () => {
  const program = started(signal());
  const fired = begin({ kind: "signal", signalRef: { id: "Sig" }, variables: yes });
  const stood = committed(run(program, fired));
  assert.deepEqual(waits(stood), ["S:job"]);
  assert.deepEqual(root(stood, "hit"), [{ tag: "string", value: "yes" }]);
  assert.deepEqual(committed(run(program, fired, fire())).writes, []);
});

test("a Timer start's job is due at the time the Timer fired", () => {
  const program = started(duration("PT5S"));
  const fired = begin({ kind: "timer", logicalTimeMs: 5000 });
  const stood = committed(run(program, fired));
  assert.deepEqual(waits(stood), ["S:job"]);
  assert.equal(stood.logicalTimeMs, 5000);
  assert.deepEqual(valuesOf(stood.openItems).flatMap((item) => item.kind.tag === "job" ? [item.kind.detail.dueMs] : []), [5000]);
  assert.deepEqual(waits(committed(run(program, fired, fire({ logicalTimeMs: 5000 })))), ["T:userTask"]);
});

test("a process-level Event Sub-Process is open while the start's job waits: a non-interrupting one runs beside it", () => {
  const program = started(null, [], handler(order, false));
  assert.deepEqual(waits(committed(run(program, begin()))), ["HS:message", "S:job"]);
  assert.deepEqual(waits(committed(run(program, begin(), deliver))), ["HS:message", "HT:userTask", "S:job"]);
  assert.deepEqual(waits(committed(run(program, begin(), deliver, fire()))), ["HS:message", "HT:userTask", "T:userTask"]);
});

test("an interrupting process-level Event Sub-Process that fires while the start's job waits deletes the job", () => {
  const program = started(null, [], handler(order, true));
  assert.deepEqual(waits(committed(run(program, begin()))), ["HS:message", "S:job"]);
  assert.deepEqual(waits(committed(run(program, begin(), deliver))), ["HT:userTask"]);
  assert.equal(run(program, begin(), deliver, fire()).ok, false);
  assert.equal(committed(run(program, begin(), deliver, complete("HT"))).status, "completed");
});

test("an Event Sub-Process's Timer runs from the firing, not from the job's run", () => {
  const program = started(null, [], handler(duration("PT10S"), false));
  const due = (state: State): unknown => valuesOf(state.openItems).flatMap((item) => item.kind.tag === "timer" ? [item.kind.detail.deadlineMs] : []);
  assert.deepEqual(due(committed(run(program, begin()))), [10000]);
  assert.deepEqual(due(committed(run(program, begin(), fire({ at: 4000 })))), [10000]);
});

test("a Conditional Event Sub-Process is evaluated in the start job's run, not at the firing", () => {
  const beside = started(null, [], handler(hit, false));
  assert.deepEqual(waits(committed(run(beside, begin(undefined, yes)))), ["HS:conditional", "S:job"]);
  assert.deepEqual(waits(committed(run(beside, begin(undefined, yes), fire()))), ["HS:conditional", "HT:userTask", "T:userTask"]);
  const interrupting = started(null, [], handler(hit, true));
  assert.deepEqual(waits(committed(run(interrupting, begin(undefined, yes), fire()))), ["HT:userTask"]);
  assert.deepEqual(waits(committed(run(interrupting, begin(), fire()))), ["HS:conditional", "T:userTask"]);
});

test("a Signal start's variables are offered to no Conditional Event Sub-Process at the firing", () => {
  const program = started(signal(), [], handler(hit, true));
  const fired = begin({ kind: "signal", signalRef: { id: "Sig" }, variables: yes });
  assert.deepEqual(waits(committed(run(program, fired))), ["HS:conditional", "S:job"]);
  assert.deepEqual(waits(committed(run(program, fired, fire()))), ["HT:userTask"]);
});

test("a start Event that stands no job begins as before, and a root start's mark is a job definition", () => {
  assert.deepEqual(waits(committed(run(started(null, [], [], false), begin()))), ["T:userTask"]);
  const definitions = (program: Program): unknown => (definitionCapabilities(program) as unknown as Json)["jobDefinitions"];
  assert.deepEqual(definitions(started(null)), [{ elementId: "S", subject: "element", kind: "asyncBefore" }]);
  assert.deepEqual(definitions(started(null, [], [], false)), []);
});

const after = { asyncAfter: true };
const leave = (over: Json = {}): Json => fire(over);

test("a start marked asyncAfter begins at the instance's start and stands its job on its flow, whose run takes it", () => {
  const program = started(null, [], [], after);
  const stood = committed(run(program, begin(undefined, yes)));
  assert.deepEqual(waits(stood), ["S:job"]);
  assert.deepEqual(valuesOf(stood.openItems).flatMap((item) => item.kind.tag === "job" ? [item.kind.detail.phase] : []),
    [{ tag: "after", flow: "f1" }]);
  assert.deepEqual(waits(committed(run(program, begin(undefined, yes), leave()))), ["T:userTask"]);
  assert.equal(committed(run(program, begin(undefined, yes), leave(), complete("T"))).status, "completed");
});

test("a start marked asyncBefore and asyncAfter stands both jobs, one after the other", () => {
  const program = started(null, [], [], { asyncBefore: true, asyncAfter: true });
  assert.deepEqual(waits(committed(run(program, begin()))), ["S:job"]);
  const between = committed(run(program, begin(), fire()));
  assert.deepEqual(valuesOf(between.openItems).flatMap((item) => item.kind.tag === "job" ? [item.kind.detail.phase] : []),
    [{ tag: "after", flow: "f1" }]);
  assert.deepEqual(waits(committed(run(program, begin(), fire(), leave({ occurrence: at("S", { role: "job", activation: 2 }) })))),
    ["T:userTask"]);
});

test("an Event Sub-Process's start marked asyncAfter stands its job inside the entered scope", () => {
  const marked = [scope("H", eventSubProcess(order, false)), withEventEnvelope(start("HS", order, [], "H"), after),
    activity("HT", userWork(), {}, "H"), end("HE", "none", "H")];
  const program = started(null, [], marked, false);
  const fired = committed(run(program, begin(), deliver));
  assert.deepEqual(waits(fired), ["HS:job", "HS:message", "T:userTask"]);
  const ran = committed(run(program, begin(), deliver, { kind: "timerFire", logicalTimeMs: 0, occurrence: at("HS", { role: "job" }) }));
  assert.deepEqual(waits(ran), ["HS:message", "HT:userTask", "T:userTask"]);
});

test("a start's asyncAfter is a job definition", () => {
  const definitions = (program: Program): unknown => (definitionCapabilities(program) as unknown as Json)["jobDefinitions"];
  assert.deepEqual(definitions(started(null, [], [], after)), [{ elementId: "S", subject: "element", kind: "asyncAfter" }]);
});

/**
 * `S -> T -> E`, `T` an embedded Sub-Process `PS -> PT -> PE` whose start `PS` is marked as `marks` says, `PT` a User
 * Task, beside `inside` and its flows `h1`, `h2`.
 */
function nested(marks: Json, inside: Json[] = []): Program {
  const json = withFlows(append(replace(base(), "T", scope("T", "embedded")), withEventEnvelope(start("PS", null, [], "T"), marks),
    activity("PT", userWork(), {}, "T"), end("PE", "none", "T"), ...inside), flow("p1", "PS", "PT"), flow("p2", "PT", "PE"),
    ...(inside.length === 0 ? [] : [flow("h1", "HS", "HT"), flow("h2", "HT", "HE")]));
  const decoded = decodeProgram(wired({ ...withOptions(json, options), variables: ["hit"] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const scopes = (state: State): string[] => valuesOf(state.scopes).map((entry) => String(entry.element)).sort();
const inner = (over: Json = {}): Json => ({ kind: "timerFire", logicalTimeMs: 0, occurrence: at("PS", { role: "job" }), ...over });

test("a Sub-Process's start marked asyncBefore stands its job inside the entered Sub-Process, and the job's run begins it", () => {
  const program = nested({ asyncBefore: true });
  const stood = committed(run(program, begin()));
  assert.deepEqual(waits(stood), ["PS:job"]);
  assert.ok(scopes(stood).includes("T"), JSON.stringify(scopes(stood)));
  assert.deepEqual(waits(committed(run(program, begin(), inner()))), ["PT:userTask"]);
  assert.equal(committed(run(program, begin(), inner(), complete("PT"))).status, "completed");
});

// CIB declares a job for every activity's `asyncBefore`, a Sub-Process's and an Event Sub-Process's start Event included
// (`BpmnParse.java:953`, `:1914`, `:1942-1947`, `:1962-1971`), and its deployer creates a job definition for every
// declaration (`BpmnDeployer.java:137-140`, `:174-178`, `:216-224`).
test("a Sub-Process's and an Event Sub-Process's start marked asyncBefore are job definitions", () => {
  const definitions = (program: Program): unknown => (definitionCapabilities(program) as unknown as Json)["jobDefinitions"];
  assert.deepEqual(definitions(nested({ asyncBefore: true })), [{ elementId: "PS", subject: "element", kind: "asyncBefore" }]);
  const handled = [scope("H", eventSubProcess(order, false)), withEventEnvelope(start("HS", order, [], "H"), { asyncBefore: true }),
    activity("HT", userWork(), {}, "H"), end("HE", "none", "H")];
  assert.deepEqual(definitions(started(null, [], handled, false)), [{ elementId: "HS", subject: "element", kind: "asyncBefore" }]);
});

test("a Sub-Process's start marked asyncAfter begins at the entry and stands its job on its flow", () => {
  const program = nested({ asyncAfter: true });
  const stood = committed(run(program, begin()));
  assert.deepEqual(valuesOf(stood.openItems).flatMap((item) => item.kind.tag === "job" ? [item.kind.detail.phase] : []),
    [{ tag: "after", flow: "p1" }]);
  assert.deepEqual(waits(committed(run(program, begin(), inner()))), ["PT:userTask"]);
});

test("a Sub-Process's Conditional Event Sub-Process is evaluated at the Sub-Process's begin, before its start's job stands", () => {
  const inside = [scope("H", eventSubProcess(hit, false), {}, {}, "T"), start("HS", hit, [], "H"), activity("HT", userWork(), {}, "H"),
    end("HE", "none", "H")];
  const program = nested({ asyncBefore: true }, inside);
  assert.deepEqual(waits(committed(run(program, begin(undefined, yes)))), ["HS:conditional", "HT:userTask", "PS:job"]);
  assert.deepEqual(waits(committed(run(program, begin()))), ["HS:conditional", "PS:job"]);
});

const calledInstance = "call:1:I:1:T:1";

/**
 * `S -> T -> E`, `T` a Call of the process `Called`: `CS -> CT -> CE`, `CS` marked as `marks` says, `CT` a User Task,
 * beside the called process's non-interrupting Message Event Sub-Process `H` (`HS -> HT -> HE`) where `handled`.
 */
function calling(marks: Json, handled = false): Program {
  const handlers = handled ? [scope("H", eventSubProcess(order, false)), start("HS", order, [], "H"), activity("HT", userWork(), {}, "H"),
    end("HE", "none", "H")] : [];
  const json = withFlows(append(replace(base(), "T", activity("T", callWork())), withEventEnvelope(start("CS"), marks),
    activity("CT", userWork()), end("CE"), ...handlers), flow("c1", "CS", "CT"), flow("c2", "CT", "CE"),
    ...(handled ? [flow("h1", "HS", "HT"), flow("h2", "HT", "HE")] : []));
  const processes = [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE", ...(handled ? ["H"] : [])], variables: [], executable: true,
    declarations: [], priorities: { job: null, task: null }, listeners: [] }];
  const decoded = decodeProgram(wired({ ...withOptions({ ...json, processes }, options), variables: [] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const inCalled = (elementId: string, over: Json = {}): Json => ({ processInstanceId: calledInstance, elementId, activation: 1, ...over });
const calledJob: Json = { kind: "timerFire", logicalTimeMs: 0, occurrence: inCalled("CS", { role: "job" }) };

test("a called process's start marked asyncBefore stands its job in the called instance, whose run begins it", () => {
  const program = calling({ asyncBefore: true });
  const stood = committed(run(program, begin()));
  assert.deepEqual(waits(stood), ["CS:job"]);
  const called = valuesOf(stood.scopes).filter((entry) => entry.calledInstance === calledInstance).map((entry) => entry.id);
  assert.deepEqual(valuesOf(stood.openItems).map((item) => item.scope), called);
  assert.deepEqual(waits(committed(run(program, begin(), calledJob))), ["CT:userTask"]);
  const completing = { kind: "command", occurrence: inCalled("CT"), action: { kind: "completeUserTask", values: [] } };
  assert.equal(committed(run(program, begin(), calledJob, completing)).status, "completed");
});

test("a called process's Event Sub-Process start opens at the Call, beside the start's job, and the job's run opens it once only", () => {
  const program = calling({ asyncBefore: true }, true);
  assert.deepEqual(waits(committed(run(program, begin()))), ["CS:job", "HS:message"]);
  assert.deepEqual(waits(committed(run(program, begin(), calledJob))), ["CT:userTask", "HS:message"]);
  const delivered = { kind: "deliver", occurrence: inCalled("HS"), trigger: { kind: "message", channel } };
  assert.deepEqual(waits(committed(run(program, begin(), delivered))), ["CS:job", "HS:message", "HT:userTask"]);
});

test("a called process's start marked asyncAfter stands its job on its flow in the called instance", () => {
  const program = calling({ asyncAfter: true });
  const stood = committed(run(program, begin()));
  assert.deepEqual(valuesOf(stood.openItems).flatMap((item) => item.kind.tag === "job" ? [item.kind.detail.phase] : []),
    [{ tag: "after", flow: "c1" }]);
  assert.deepEqual(waits(committed(run(program, begin(), calledJob))), ["CT:userTask"]);
});
