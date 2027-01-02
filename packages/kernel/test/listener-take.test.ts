/**
 * The take stage of an execution listener (listener design, commit 5): a flow token carries the activation of the
 * element occurrence that left by it, and its arrival asks the host for each of the flow's take listeners before the
 * target begins or stands its `asyncBefore` job, as CIB takes a transition after the source's scope is destroyed and
 * before the target's is created (`PvmAtomicOperationTransitionDestroyScope.java:49-135`). The listeners write from the
 * token's scope occurrence, their writes are offered to the open items, and a raise is searched from that scope
 * occurrence under the leaving occurrence's name: an element occurrence's, a Multi-Instance body's, or, for a token an
 * `asyncAfter` job's anchor leaves by, the source the anchor kept. Admission refuses every listener until listener admission opens, so every step here
 * runs ungated; the expectations are the contract's, not CIB answers.
 *
 * `Start -> T -> N -> End`, `T` and `N` User Tasks under the JUEL evaluator and CIB's output context; `N`'s input reads
 * the root's `y`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostViewJson, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, duration, end, eventEnvelope, eventSubProcess, flow, gateway, juel, loop, mapping, model, scope,
  start, task, userWork, variable, wired, withEventSubProcessStart, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { driveFrom, instance } from "./compensation-support.ts";

const cibOptions = {
  evaluator: "juel", undeclaredWrite: "atInstanceRoot", outputContext: "activityScope", submission: "installsVariables", structuredParameters: "built",
};
const integer = (value: number): Json => ({ kind: "integer", value });
const kernelInt = (value: number): Json => ({ tag: "int", value });
const wireBinding = (name: string, value: Json): Json => ({ name, value });
/** A listener's `set` operation in its wire form. */
const setOp = (name: string, value: Json): Json => ({ kind: "set", name, value });
const take = (text = "${audit}"): Json =>
  ({ event: null, implementation: { handler: { payload: { family: "delegateExpression", text, delegateRoot: "audit", fields: [] } } } });

/** `S -> T -> N -> E`, the flow `f2` from `T` to `N` carrying `listeners`, `T` carrying `env`, beside `extra` elements. */
function json(listeners: Json[], env: Json = {}, extra: Json[] = [], extraFlows: Json[] = []): Json {
  const program = task(activity("T", userWork(), env))(base());
  const extended = withFlows(append({ ...program, flows: (program.flows as Json[]).filter((item) => item.id !== "f2") },
    activity("N", userWork(), { inputs: [mapping("seen", variable("y"))] }), ...extra),
  { ...flow("f2", "T", "N"), listeners }, flow("f3", "N", "E"), ...extraFlows);
  return wired(withOptions(extended, cibOptions));
}

function decoded(raw: Json): Program {
  const read = decodeProgram(raw);
  assert.ok(read.ok, read.ok ? "" : read.refusal);
  return read.value;
}

const stimulus = (raw: Json) => {
  const read = stimulusFromJson(raw);
  assert.ok(read.ok, read.ok ? "" : read.refusal);
  return read.value[1];
};

function started(keyed: Program): State {
  const outcome = step(keyed, null, stimulus({ commandId: "c", kind: "start", instanceId: "I", variables: [wireBinding("a", integer(1))] }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** The command completing `T`, with `answers` when given. */
const completeT = (answers: Json[] | null = null) => stimulus({
  commandId: "d", kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  action: { kind: "completeUserTask", values: [] }, ...(answers === null ? {} : { answers }),
});

/** The key of the take listener at `position` on `flow`, taken as `T`'s committed first occurrence left by it. */
const takeKey = (flowId: string, position: number): string => `fn1:I1:Tc1;0;${new TextEncoder().encode(flowId).length}:${flowId}t${position};`;
const takeAnswer = (flowId: string, position: number, reply: Json): Json =>
  ({ kind: "listener", request: { key: takeKey(flowId, position), holder: flowId, event: "take", position, bindings: [] }, answer: reply });
const writes = (name: string, value: Json): Json => ({ kind: "ran", operations: [setOp(name, value)] });

/** Whether the run journalled an occurrence of `element` as started. */
const began = (state: State, element: string): boolean =>
  (state as unknown as { journal: { started?: { occurrence: { element: string } }[] }[] }).journal
    .some((entry) => (entry.started ?? []).some((started) => started.occurrence.element === element));

type View = { openWaits: { userTask?: { inputs: unknown } }[] };
const openOf = (keyed: Program, state: State): View["openWaits"] => (hostViewJson(keyed, state) as View).openWaits;

test("a take listener without an answer ends the arrival in its request, keyed by the leaving occurrence and the flow", () => {
  const keyed = decoded(json([take()]));
  assert.deepEqual(step(keyed, started(keyed), completeT()), { ok: false, failure: { tag: "request", request: {
    tag: "listener", payload: { key: takeKey("f2", 0), holder: "f2", event: "take", position: 0, bindings: [["a", kernelInt(1)]] },
  } } });
});

test("a take listener's writes land in the token's scope occurrence before the target begins, which reads them", () => {
  const keyed = decoded(json([take()]));
  const outcome = step(keyed, started(keyed), completeT([takeAnswer("f2", 0, writes("y", integer(5)))]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask?.inputs), [[{ name: "seen", value: integer(5) }]]);
});

test("a take listener's local operation acts on the token's scope occurrence while its path is the last there", () => {
  // CIB takes a flow on the execution the token runs on, the scope's own while no other path stands there
  // (`PvmExecutionImpl.java:577-609`).
  const keyed = decoded(json([take()]));
  const outcome = step(keyed, started(keyed),
    completeT([takeAnswer("f2", 0, { kind: "ran", operations: [{ kind: "setLocal", name: "y", value: integer(5) }] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(openOf(keyed, outcome.value).map((wait) => wait.userTask?.inputs), [[{ name: "seen", value: integer(5) }]]);
});

test("a take listener's local operation beside another live path of its scope occurrence ends unsupported", () => {
  // CIB takes the flow on the path's concurrent execution, whose locals a join drops and the last path left merges
  // (CIB-LIM-0099, `PvmExecutionImpl.java:1042-1051`, `:577-609`), so the kernel refuses where the scope's own would not hold it.
  const forked = decoded(wired(withOptions(model([
    start("S"), gateway("G", "parallel", { outgoing: ["g1", "g2"] }), activity("T", userWork()),
    activity("N", userWork(), { inputs: [mapping("seen", variable("y"))] }), activity("W", userWork()), end("E"), end("WE"),
  ], [flow("f1", "S", "G"), flow("g1", "G", "T"), flow("g2", "G", "W"), { ...flow("f2", "T", "N"), listeners: [take()] },
    flow("f3", "N", "E"), flow("w1", "W", "WE")])(base()), cibOptions)));
  const local = { kind: "ran", operations: [{ kind: "setLocal", name: "y", value: integer(5) }] };
  assert.deepEqual(step(forked, started(forked), completeT([takeAnswer("f2", 0, local)])),
    { ok: false, failure: { tag: "unsupported", code: "local-variable-beside-path" } });
  const outward = step(forked, started(forked), completeT([takeAnswer("f2", 0, writes("y", integer(5)))]));
  assert.ok(outward.ok, JSON.stringify(outward));
});

test("a take listener's raise ends the arrival: the target never begins and the uncaught error fails the instance", () => {
  const keyed = decoded(json([take(), take("${other}")]));
  const outcome = step(keyed, started(keyed), completeT([takeAnswer("f2", 0, { kind: "raised", code: "E1", message: "m", operations: [] })]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(began(outcome.value, "N"), false);
  assert.deepEqual(openOf(keyed, outcome.value), []);
  const failure = (hostViewJson(keyed, outcome.value) as { failure?: { occurrence?: { elementId?: string; activation?: unknown } } }).failure;
  assert.equal(failure?.occurrence?.elementId, "T", JSON.stringify(failure));
});

const hitCondition: Json = { condition: { payload: { condition: juel({ identifier: { name: "hit" } }), variableName: null, variableEvents: [] } } };

test("a take listener's write that fires the root's interrupting Conditional Event Sub-Process ends the arrival", () => {
  // Listener design, witness 2: the firing removes the scope occurrence the token lies in, so the target does not begin.
  const raw = json([take()], {}, [scope("ESP", eventSubProcess(hitCondition, true))]);
  const keyed = decoded(withEventSubProcessStart(raw, "ESP"));
  const outcome = step(keyed, started(keyed), completeT([takeAnswer("f2", 0, writes("hit", { kind: "boolean", value: true }))]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(began(outcome.value, "N"), false);
  assert.equal(began(outcome.value, "ESP"), true);
});

test("a fork into a plain and an asyncBefore target runs each flow's take listeners at its own arrival, before its target", () => {
  // Listener design, witness 2: `T` leaves by `f2` to `N` and by `f4` to the `asyncBefore` Task `M`; both flows write.
  const raw = json([take()], { outgoing: ["f2", "f4"] }, [activity("M", userWork(), { incoming: ["f4"], outgoing: ["f5"], asyncBefore: true }), end("ME")],
    [{ ...flow("f4", "T", "M"), listeners: [take()] }, flow("f5", "M", "ME")]);
  const keyed = decoded(raw);
  const outcome = step(keyed, started(keyed),
    completeT([takeAnswer("f2", 0, writes("y", integer(5))), takeAnswer("f4", 0, writes("z", integer(7)))]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort(), ["M:job", "N:userTask"]);
  assert.deepEqual(openOf(keyed, outcome.value).flatMap((wait) => wait.userTask === undefined ? [] : [wait.userTask.inputs]),
    [[{ name: "seen", value: integer(5) }]]);
  assert.equal(began(outcome.value, "M"), false);
});

test("a take listener behind its source's asyncAfter job runs in the job's run, and its raise names the source", () => {
  // CIB takes the transition inside the job (`PvmAtomicOperationTransitionNotifyListenerTake` is async on `asyncAfter`),
  // under the source activity's execution, so the job's anchor keeps the source (`Occurrence.released`, R-18's A1).
  const raw = json([take()], { asyncAfter: true });
  const fire = (answers: Json[] = []): Json => ({ kind: "timerFire", logicalTimeMs: 0,
    occurrence: { processInstanceId: instance, elementId: "T", activation: 1, role: "job" }, answers });
  const complete: Json = { kind: "command", occurrence: { processInstanceId: instance, elementId: "T", activation: 1 },
    action: { kind: "completeUserTask", values: [] } };
  assert.ok(driveFrom(raw, [], complete).ok);
  const asked = driveFrom(raw, [], complete, fire());
  assert.ok(!asked.ok && asked.failure.tag === "request", JSON.stringify(asked));
  const payload = (asked.failure as unknown as { request: { payload: { key: string; holder: string; event: string; position: number } } })
    .request.payload;
  assert.deepEqual([payload.holder, payload.event, payload.position], ["f2", "take", 0]);
  const answered = (reply: Json) => driveFrom(raw, [], complete, fire([{ kind: "listener",
    request: { key: payload.key, holder: "f2", event: "take", position: 0, bindings: [] }, answer: reply }]));
  const ran = answered(writes("y", integer(5)));
  assert.ok(ran.ok, JSON.stringify(ran));
  const keyed = decoded(raw);
  assert.deepEqual(openOf(keyed, ran.value).map((wait) => wait.userTask?.inputs), [[{ name: "seen", value: integer(5) }]]);
  const raised = answered({ kind: "raised", code: "E1", message: "m", operations: [] });
  assert.ok(raised.ok, JSON.stringify(raised));
  const failure = (hostViewJson(keyed, raised.value) as { failure?: { occurrence?: unknown } }).failure;
  assert.deepEqual(failure?.occurrence, { processInstanceId: instance, elementId: "T", activation: 1 });
});

test("a take listener behind a boundary Event's asyncAfter job runs in the job's run, and its raise names the boundary", () => {
  // CIB creates the boundary's job per transition as an Activity's (`PvmAtomicOperationTransitionDestroyScope.java:96-135`),
  // so its take runs in the job under the boundary's execution, kept on the anchor as an element's is.
  const raw = json([], { boundaries: [boundary("B", duration("PT5S"), { outgoing: ["f4"], envelope: eventEnvelope({ asyncAfter: true }) })] },
    [activity("M", userWork(), { incoming: ["f4"], outgoing: ["f5"] }), end("ME")],
    [{ ...flow("f4", "B", "M"), listeners: [take()] }, flow("f5", "M", "ME")]);
  const fired: Json = { kind: "timerFire", logicalTimeMs: 5000, occurrence: { processInstanceId: instance, elementId: "B", activation: 1 } };
  const runJob = (answers: Json[] = []): Json => ({ kind: "timerFire", logicalTimeMs: 5000,
    occurrence: { processInstanceId: instance, elementId: "B", activation: 1, role: "job" }, answers });
  assert.ok(driveFrom(raw, [], fired).ok);
  const asked = driveFrom(raw, [], fired, runJob());
  assert.ok(!asked.ok && asked.failure.tag === "request", JSON.stringify(asked));
  const payload = (asked.failure as unknown as { request: { payload: { key: string; holder: string; event: string; position: number } } })
    .request.payload;
  assert.deepEqual([payload.holder, payload.event, payload.position], ["f4", "take", 0]);
  const raised = driveFrom(raw, [], fired, runJob([{ kind: "listener",
    request: { key: payload.key, holder: "f4", event: "take", position: 0, bindings: [] },
    answer: { kind: "raised", code: "E1", message: "m", operations: [] } }]));
  assert.ok(raised.ok, JSON.stringify(raised));
  const failure = (hostViewJson(decoded(raw), raised.value) as { failure?: { occurrence?: unknown } }).failure;
  assert.deepEqual(failure?.occurrence, { processInstanceId: instance, elementId: "B", activation: 1 });
});

test("a take listener on a flow a Multi-Instance element leaves by runs once, after its last instance, under the body's name", () => {
  // CIB leaves a Multi-Instance activity by its body's execution once the instances are done
  // (`MultiInstanceActivityBehavior.java`, `leave`), so the take runs once and its raise names the body (R-18).
  const raw = json([take()], { multiInstance: loop({ mode: "sequential", outputDataItem: null }) });
  const complete = (activation: number, answers: Json[] = []): Json => ({ kind: "command",
    occurrence: { processInstanceId: instance, elementId: "T", activation }, action: { kind: "completeUserTask", values: [] }, answers });
  const items = [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }];
  assert.ok(driveFrom(raw, items, complete(1)).ok);
  const asked = driveFrom(raw, items, complete(1), complete(2));
  assert.ok(!asked.ok && asked.failure.tag === "request", JSON.stringify(asked));
  const payload = (asked.failure as unknown as { request: { payload: { key: string; holder: string; event: string; position: number } } })
    .request.payload;
  assert.deepEqual([payload.holder, payload.event, payload.position], ["f2", "take", 0]);
  const answered = (reply: Json) => driveFrom(raw, items, complete(1), complete(2, [{ kind: "listener",
    request: { key: payload.key, holder: "f2", event: "take", position: 0, bindings: [] }, answer: reply }]));
  const ran = answered(writes("y", integer(5)));
  assert.ok(ran.ok, JSON.stringify(ran));
  const keyed = decoded(raw);
  assert.deepEqual(openOf(keyed, ran.value).map((wait) => wait.userTask?.inputs), [[{ name: "seen", value: integer(5) }]]);
  const raised = answered({ kind: "raised", code: "E1", message: "m", operations: [] });
  assert.ok(raised.ok, JSON.stringify(raised));
  const failure = (hostViewJson(keyed, raised.value) as { failure?: { occurrence?: unknown } }).failure;
  assert.deepEqual(failure?.occurrence, { processInstanceId: instance, elementId: "T", activation: 1, role: "multiInstanceBody" });
});
