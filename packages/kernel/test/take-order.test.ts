/**
 * CIB-EXT-0027 and CIB-OP-0016: under `declarationDepthFirst` a split takes its flows last first where CIB's leave runs at a
 * command's top (`PvmAtomicOperationTransitionDestroyScope` reverses the flows into a LIFO queue, and a take made outside
 * any operation chain runs its branch before the next take), in flow order where the leave runs inside a chain, and refuses
 * a leave whose origin the input does not tell (`take-order-undecided`). `Ctx.takeOrder` carries the verdict, which
 * `Step` derives from the input's resumption. Every program splits into two writers of `outcome` (`a` first declared, `b`
 * second), so the branch that runs last leaves its value; or into two User Tasks, so the `after` jobs show the order they
 * were opened in. The programs run through `step` without admission.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Outcome } from "@bpmn-lean/kernel";

import { valuesOf, variablesOf } from "./lean-paired.ts";
import {
  activity, base, boundary, catchEvent, duration, end, eventBased, flow, gateway, mapping, scope, serviceWork, signal, signalThrow, start,
  terminateThrow, throwing, userWork, wired, withOptions, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, complete, driveFrom, instance } from "./compensation-support.ts";
import { begin, model, occurrence, populator, resolutions, send } from "./population-support.ts";

const populate = populator("take-order");

const cib = {
  unhandledError: "endsThrowingPath", rootOutputsRerun: "rollsBack", branchSchedule: "declarationDepthFirst",
  errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot", levelEnd: "implicit", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
  conditionOrder: "beforeOutputs", signalDelivery: "occurrenceTargeted", submission: "installsVariables",
};

const program = (elements: Json[], flows: Json[], options: Json = {}): Json =>
  withOptions(wired({ ...base(), elements, flows }), { ...cib, ...options });

/** `from` splits by `fa` to the writer `WA` of `outcome = a` and by `fb` to `WB` of `b`, each then waiting in a User Task. */
function writers(from: string): { elements: Json[]; flows: Json[] } {
  const [wa, sa] = writer("WA", "outcome", "a");
  const [wb, sb] = writer("WB", "outcome", "b");
  return {
    elements: [...wa, ...wb, activity("UA", userWork()), activity("UB", userWork())],
    flows: [flow("fa", from, "WA"), flow("fb", from, "WB"), flow("ga", "WA", "UA"), flow("gb", "WB", "UB"), ...sa, ...sb],
  };
}

/** `from` splits by `fa` to the User Task `UA` and by `fb` to `UB`. */
const tasks = (from: string): { elements: Json[]; flows: Json[] } => ({
  elements: [activity("UA", userWork()), activity("UB", userWork())], flows: [flow("fa", from, "UA"), flow("fb", from, "UB")],
});

const outcomeOf = (outcome: Outcome): unknown => {
  const found = variablesOf(committedState(outcome).variables).flatMap(([, entries]) => entries).find(([name]) => name === "outcome");
  return (found?.[1] as { value?: unknown } | undefined)?.value;
};

/** The flows of the `after` jobs open, in the order they were opened (an open item's `position` is its opening's). */
function afterJobs(outcome: Outcome): string[] {
  return valuesOf(committedState(outcome).openItems).flatMap((item) => {
    const kind = item.kind as { tag: string; detail?: { phase?: { tag: string; flow?: string } } };
    return kind.tag === "job" && kind.detail?.phase?.tag === "after" ? [[Number(item.position), kind.detail.phase.flow] as const] : [];
  }).sort(([left], [right]) => left - right).map(([, flowId]) => flowId as string);
}

const at = (elementId: string, activation = 1): Json => ({ processInstanceId: instance, elementId, activation });
const deliverSignal = (elementId: string): Json => ({ kind: "deliver", occurrence: at(elementId), trigger: { kind: "signal", signalRef: { id: "Sig" } } });
const fireJob = (elementId: string, activation: number): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, occurrence: { ...at(elementId, activation), role: "job" } });
const effectResult = (elementId: string, outputs: Json[] = []): Json =>
  ({ kind: "effectResult", occurrence: at(elementId), outcome: { kind: "success", outputs } });
const flag = (value: boolean): Json => ({ kind: "boolean", value });
const waitingForGo = { condition: { payload: { condition: { simpleBoolean: { body: { isPresent: { name: "go" } } } }, variableName: null, variableEvents: [] } } };


const lastFirst = "a";
const inFlowOrder = "b";
const undecided = { ok: false, failure: { tag: "unsupported", code: "take-order-undecided" } };

/** `S -> split -> {WA, WB}`, `split` the element `work` of `env`, reached on the first command the test drives. */
const splitting = (split: Json, options: Json = {}): Json => {
  const tail = writers("X");
  return program([start("S"), split, ...tail.elements], [flow("f1", "S", "X"), ...tail.flows], options);
};

// 1, 9.
test("a User Task completed by command takes its flows last first", () => {
  const json = splitting(activity("X", userWork()));
  assert.equal(outcomeOf(driveFrom(json, [], complete("X"))), lastFirst);
});

test("under orderInvariant the same completion takes its flows in flow order", () => {
  const json = splitting(activity("X", userWork()), { branchSchedule: "orderInvariant" });
  assert.equal(outcomeOf(driveFrom(json, [], complete("X"))), inFlowOrder);
});

// 2, 3.
const signalCatch = (): Json => splitting(catchEvent("X", signal()));

test("a targeted Signal delivery to a begun catch takes its flows last first", () => {
  assert.equal(outcomeOf(driveFrom(signalCatch(), [], deliverSignal("X"))), lastFirst);
});

test("a broadcast Signal delivery to the same catch leaves its split undecided", () => {
  const tail = writers("X");
  const receiver = model("Receiver", [start("S"), catchEvent("X", signal()), ...tail.elements], [flow("f1", "S", "X"), ...tail.flows], cib);
  const result = populate([receiver], [begin("d1", "W1"), send("b1")]);
  assert.deepEqual(resolutions(result), [{
    kind: "fanOut",
    entries: [{ kind: "failed", target: { kind: "occurrence", occurrence: occurrence("W1", "X") }, outcome: "unsupported", code: "take-order-undecided" }],
  }]);
});

// 4.
test("an effect result takes the flows of a delegate's asyncAfter in flow order", () => {
  const split = tasks("X");
  const json = program([start("S"), activity("X", serviceWork(), { asyncAfter: true }), ...split.elements], [flow("f1", "S", "X"), ...split.flows]);
  assert.deepEqual(afterJobs(driveFrom(json, [], effectResult("X"))), ["fa", "fb"]);
});

// 5, 6: the Conditional catch `X` waits on `go` beside the branch `U` that writes it, and splits into the writers.
const goWrittenBy = (writing: Json): Json => {
  const tail = writers("X");
  return program([
    start("S"), gateway("F", "parallel"), catchEvent("X", waitingForGo), writing, end("E"), ...tail.elements,
  ], [flow("s", "S", "F"), flow("c", "F", "X"), flow("u", "F", "U"), flow("e", "U", "E"), ...tail.flows]);
};
const withoutGo: Json[] = [];

test("a User Task completion whose write fires a waiting Conditional catch leaves its split undecided", () => {
  const json = goWrittenBy(activity("U", userWork()));
  assert.deepEqual(driveFrom(json, withoutGo, complete("U", 1, [["go", flag(true)]])), undecided);
});

test("an effect result whose write fires a waiting Conditional catch leaves its split undecided", () => {
  const json = goWrittenBy(activity("U", serviceWork(), { outputs: [mapping("go", { variable: { name: "r" } })] }));
  assert.deepEqual(driveFrom(json, withoutGo, effectResult("U", [{ name: "r", value: flag(true) }])), undecided);
});

// 7: a leave inside an operation chain of its input takes its flows in flow order.
test("an Event-Based Gateway's target catch fired by a delivery takes its flows in flow order", () => {
  const tail = writers("X");
  const json = program([
    start("S"), gateway("G", eventBased()), catchEvent("X", signal()), catchEvent("Y", duration("PT1H")), end("E"), ...tail.elements,
  ], [flow("s", "S", "G"), flow("gx", "G", "X"), flow("gy", "G", "Y"), flow("ye", "Y", "E"), ...tail.flows]);
  assert.equal(outcomeOf(driveFrom(json, [], deliverSignal("X"))), inFlowOrder);
});

/** `S -> U`, a User Task with the interrupting boundary `X` of `trigger`, which splits into the writers. */
const bounded = (trigger: Json): Json => {
  const tail = writers("X");
  return program([start("S"), activity("U", userWork(), { boundaries: [boundary("X", trigger)] }), ...tail.elements],
    [flow("f1", "S", "U"), ...tail.flows]);
};

test("an interrupting boundary fired by a delivery takes its flows in flow order", () => {
  assert.equal(outcomeOf(driveFrom(bounded(signal()), [], deliverSignal("X"))), inFlowOrder);
});

test("an interrupting boundary fired by a Timer takes its flows in flow order", () => {
  const fire: Json = { kind: "timerFire", logicalTimeMs: 10_000, occurrence: at("X") };
  assert.equal(outcomeOf(driveFrom(bounded(duration("PT10S")), [], fire)), inFlowOrder);
});

test("an after job's run takes the flows of the Task it reaches in flow order", () => {
  const tail = writers("X");
  const json = program([start("S"), activity("P", "manual", { asyncAfter: true }), activity("X", "manual"), ...tail.elements],
    [flow("f1", "S", "P"), flow("f2", "P", "X"), ...tail.flows]);
  assert.equal(outcomeOf(driveFrom(json, [], fireJob("P", 1))), inFlowOrder);
});

// 8: the finish job of the inner Task ends the Sub-Process at the job's top, so its after jobs open last first.
test("a finish job that completes a Sub-Process opens the Sub-Process's after jobs last first", () => {
  const split = tasks("P");
  const json = program([
    start("S"), scope("P", "embedded", {}, { asyncAfter: true }), start("PS", null, [], "P"), activity("Inner", "manual", { asyncAfter: true }, "P"),
    ...split.elements,
  ], [flow("f1", "S", "P"), flow("pf", "PS", "Inner"), ...split.flows]);
  assert.deepEqual(afterJobs(driveFrom(json, [], fireJob("Inner", 1))), ["fb", "fa"]);
});

// R-72: a target's asyncBefore job opens when its take runs, after the branches taken before it, never at the leave.
const marked = (element: Json, over: Json): Json => {
  const [tag, body] = Object.entries(element)[0] as [string, Json];
  const payload = body.payload as Json;
  return { [tag]: { ...body, payload: { ...payload, envelope: { ...(payload.envelope as Json), ...over } } } };
};
const jobPhases = (outcome: Outcome): string[] =>
  valuesOf(committedState(outcome).openItems).flatMap((item) => {
    const kind = item.kind as { tag: string; detail?: { phase?: { tag: string } } };
    return kind.tag === "job" ? [kind.detail?.phase?.tag ?? ""] : [];
  }).sort();

/**
 * `S` forks to the Signal catch `Catch`, marked asyncBefore and asyncAfter, and to the User Task `Hold`, which leads by
 * `fb`, declared first, to `Catch` again and by `fa` to `Throw` of `Catch`'s Signal. Running `Catch`'s first job arms it;
 * completing `Hold` takes `fa` first, at the command's top, so the earlier occurrence's `after` job is created before the
 * `before` job of the take of `fb`.
 */
const signalRound = (): Json => program([
  start("S"), gateway("F", "parallel"), marked(catchEvent("Catch", signal()), { asyncBefore: true, asyncAfter: true }), end("Caught"),
  activity("Hold", userWork()), throwing("Throw", signalThrow), end("Thrown"),
], [
  flow("s", "S", "F"), flow("w", "F", "Catch"), flow("h", "F", "Hold"), flow("fb", "Hold", "Catch"), flow("fa", "Hold", "Throw"),
  flow("t", "Throw", "Thrown"), flow("o", "Catch", "Caught"),
]);

test("a take whose earlier branch completes the target's earlier occurrence numbers the target's before job after its after job", () => {
  const json = signalRound();
  const run = (activation: number): Outcome => driveFrom(json, [], fireJob("Catch", 1), complete("Hold"), fireJob("Catch", activation));
  // Activation 2 is the earlier occurrence's after job, which ends its path; 3 the new arrival's before job.
  assert.deepEqual(jobPhases(run(2)), ["before"]);
  assert.deepEqual(jobPhases(run(3)), ["after"]);
});

/**
 * `S -> M -> Round -> Again -> M`: `Round` splits in parallel by `fa`, declared first, to `Choose`, which ends `Round` by
 * the Terminate End `Stop` while `round` is `stop`, and by `fb` to the asyncBefore Task `Target`. The first round ends
 * before `fb` is taken, so the second round's job is `Target`'s first.
 */
test("a take an earlier branch ended opens no job, so it spends no activation", () => {
  const stop = { simpleBoolean: { body: { stringEquals: { name: "round", value: "stop" } } } };
  const json = program([
    start("S"), gateway("M", { exclusive: { candidates: [], default: "m" } }), scope("Round", "embedded"), activity("Again", userWork()),
    start("RS", null, [], "Round"), gateway("Split", "parallel", {}, "Round"),
    gateway("Choose", { exclusive: { candidates: ["toStop"], default: "toEnd" } }, {}, "Round"), end("Stop", terminateThrow, "Round"),
    end("Ended", "none", "Round"), activity("Target", "manual", { asyncBefore: true }, "Round"), end("Done", "none", "Round"),
  ], [
    flow("s", "S", "M"), flow("m", "M", "Round"), flow("r", "Round", "Again"), flow("back", "Again", "M"),
    flow("rs", "RS", "Split"), flow("fa", "Split", "Choose"), flow("fb", "Split", "Target"), flow("toStop", "Choose", "Stop", stop),
    flow("toEnd", "Choose", "Ended"), flow("d", "Target", "Done"),
  ]);
  const round = (value: string): Json => ({ name: "round", value: { kind: "string", value } });
  const second = driveFrom(json, [round("stop")], complete("Again", 1, [["round", { kind: "string", value: "go" }]]));
  assert.deepEqual(jobPhases(second), ["before"]);
  assert.ok(driveFrom(json, [round("stop")], complete("Again", 1, [["round", { kind: "string", value: "go" }]]), fireJob("Target", 1)).ok);
});
