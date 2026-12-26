/**
 * Where a local value of an Activity lives under `LocalValues.activityLocals` (R-49; CIB-EXT-0015, CIB-LIM-0099): in the
 * frame of an element CIB parses as a scope, which ends with the Activity; in a loop instance's own scope occurrence,
 * where its completion condition reads it; and, for an element without a frame, in the enclosing scope occurrence while no
 * other path is live there. CIB's delegate sets every result value with `setVariableLocal` on the execution it runs on
 * (`CibSevenScriptedEffect#writeLocal`), and a join drops a concurrent execution's locals while the last path left merges
 * them (`PvmExecutionImpl.java:1042-1051`, `:577-609`), so beside another path the kernel refuses the value.
 *
 * `S → T → N → E` with `T` a Service Task whose result carries `receipt`, and `N` a User Task.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { rootScope, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import {
  activity, boundary, duration, end, errorTrigger, flow, gateway, literalValue, loop, mapping, scope, serviceWork, start, text, userWork,
  variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, committedState, driveFrom, instance, parts, userTask, waiting } from "./compensation-support.ts";

const cib = {
  localValues: "activityLocals", undeclaredWrite: "atInstanceRoot", errorPathOutputs: "mapped", errorCatchVariables: "eventScope",
  unhandledError: "endsThrowingPath", branchSchedule: "declarationDepthFirst",
};

const receipt = { name: "receipt", value: { kind: "string", value: "r-1" } };

const answer = (element: string, outcome: Json, activation = 1): Json =>
  ({ kind: "effectResult", occurrence: { processInstanceId: instance, elementId: element, activation }, outcome });
const result = (element = "T", activation = 1): Json => answer(element, { kind: "success", outputs: [receipt] }, activation);
/** A worker's local, not its variable, which CIB writes outward from the task (`ExternalTaskEntity.java:509-517`). */
const workerLocal = (element = "T", activation = 1): Json => answer(element, { kind: "success", outputs: [], locals: [receipt] }, activation);
const failure = (element = "T"): Json =>
  answer(element, { kind: "businessFailure", code: "FAIL", message: "boom", outputs: [receipt] });

/** Service work run as an external task, which CIB parses as a scope (`BpmnParse.java:2556`). */
const externalWork = (): Json => {
  const { service } = serviceWork() as { service: { payload: Json } };
  return { service: { payload: { ...service.payload, declared: { family: "externalTask", text: "pack", topic: text("pack"), errorDefinitions: [] } } } };
};

const run = (program: Json, ...stimuli: Json[]): Outcome => driveFrom(withOptions(program, cib), [], ...stimuli);

/** The variables of each standing scope occurrence that holds any, by the element that declares the scope. */
function held(outcome: Outcome): Record<string, string[]> {
  const state = committedState(outcome);
  const element = new Map(valuesOf(state.scopes).map((entry) => [entry.id, entry.element ?? "process"]));
  return Object.fromEntries([...variablesOf(state.variables)].filter(([, bindings]) => bindings.length > 0)
    .map(([id, bindings]) => [id === rootScope ? "process" : element.get(id) ?? "none", bindings.map(([name]) => name)]));
}

/** `S → G`, whose branches are `T → T2` and the User Task `W`. */
const forked = (element: Json): Json => wired({
  ...chain([], "none"),
  elements: [start("S"), gateway("G", "parallel"), element, userTask("T2"), userTask("W"), end("E"), end("F")],
  flows: [flow("f1", "S", "G"), flow("f2", "G", "T"), flow("f3", "G", "W"), flow("f4", "T", "T2"), flow("f5", "T2", "E"), flow("f6", "W", "F")],
});

const refused = { ok: false, failure: { tag: "unsupported", code: "local-variable-beside-path" } };

const framed: ReadonlyArray<readonly [string, Json, Json]> = [
  ["the host of a boundary Event", activity("T", serviceWork(), { boundaries: [boundary("B", duration("PT1H"))] }), result()],
  ["an external task", activity("T", externalWork()), workerLocal()],
  ["a task with camunda:inputOutput", activity("T", serviceWork(), { inputs: [mapping("order", literalValue({ kind: "string", value: "A-17" }))] }), result()],
];

for (const [name, element, local] of framed) {
  test(`clause 5: a local of ${name} ends with its frame, beside another path too`, () => {
    const after = element === framed[0]![1] ? parts({ elements: [end("BE")], flows: [flow("fb", "B", "BE")] }) : parts();
    assert.deepEqual(held(run(chain([element, userTask("N")], "none", after), local)), {});
    const program = forked(element);
    const beside = { ...program, elements: [...program.elements as Json[], ...after.elements], flows: [...program.flows as Json[], ...after.flows] };
    const outcome = run(wired(beside), local);
    assert.deepEqual(held(outcome), {});
    assert.deepEqual(waiting(outcome), ["T2", "W"]);
  });
}

test("clause 6: a local of an element without a frame lands in the enclosing scope occurrence on its last path", () => {
  assert.deepEqual(held(run(chain([activity("T", serviceWork()), userTask("N")], "none"), result())), { process: ["receipt"] });
  const nested = {
    elements: [start("PS", null, [], "P"), activity("T", serviceWork(), {}, "P"), userTask("M", null, "P"), end("PE", "none", "P")],
    flows: [flow("p1", "PS", "T"), flow("p2", "T", "M"), flow("p3", "M", "PE")],
  };
  assert.deepEqual(held(run(chain([scope("P", "embedded"), userTask("N")], "none", nested), result())), { P: ["receipt"] });
});

test("clause 6: beside another path the local is refused, and a result without one is not", () => {
  assert.deepEqual(run(forked(activity("T", serviceWork())), result()), refused);
  assert.deepEqual(waiting(run(forked(activity("T", serviceWork())), answer("T", { kind: "success", outputs: [] }))), ["T2", "W"]);
});

test("clause 6: the same local is accepted once the other path has ended", () => {
  const done = { kind: "command", occurrence: { processInstanceId: instance, elementId: "W", activation: 1 },
    action: { kind: "completeUserTask", values: [] } };
  assert.deepEqual(held(run(forked(activity("T", serviceWork())), done, result())), { process: ["receipt"] });
});

/** Two parallel instances of `work` whose loop completes once `receipt` is present where the condition reads. */
const looping = (work: Json): Json => chain([
  activity("T", work, {
    multiInstance: loop({
      count: { cardinality: { count: { literal: { value: { kind: "integer", value: 2 } } } } }, inputDataItem: null, outputDataItem: null,
      completionCondition: { simpleBoolean: { body: { isPresent: { name: "receipt" } } } },
    }),
  }), userTask("N"),
], "none");

test("clause 3: a loop instance's local stays where the completion condition reads it, unless its work is a scope", () => {
  assert.deepEqual(waiting(run(looping(serviceWork()), result())), ["N"]);
  const first = run(looping(externalWork()), workerLocal());
  assert.deepEqual(waiting(first), ["T"]);
  assert.deepEqual(held(first), {});
  const both = run(looping(externalWork()), workerLocal(), workerLocal("T", 2));
  assert.deepEqual(waiting(both), ["N"]);
  assert.deepEqual(held(both), {});
});

test("a loop instance's worker variable is written outside the loop, where the completion condition reads it", () => {
  const first = run(looping(externalWork()), result());
  assert.deepEqual(waiting(first), ["N"]);
  assert.deepEqual(held(first), { process: ["receipt"] });
});

/** The Sub-Process `P` around `T`, whose boundary `B` catches the Error and whose output reads the local `T` left. */
const guarded = (element: Json, extra: Json[] = [], flows: Json[] = []): Json => chain([
  scope("P", "embedded", {}, { outputs: [mapping("seen", variable("receipt"))], boundaries: [boundary("B", errorTrigger({ code: "FAIL" }))] }),
], "none", {
  elements: [start("PS", null, [], "P"), element, end("PE", "none", "P"), userTask("R"), end("RE"), ...extra],
  flows: [...flows, flow("p2", "T", "PE"), flow("b1", "B", "R"), flow("b2", "R", "RE")],
});

const inner = (work: Json, env: Json = {}): Json => activity("T", work, env, "P");
const direct = [flow("p1", "PS", "T")];

test("a business Error's values are locals its scope's outputs read where the thrower has no frame", () => {
  const caught = run(guarded(inner(serviceWork()), [], direct), failure());
  assert.deepEqual(waiting(caught), ["R"]);
  assert.deepEqual(held(caught), { process: ["seen"] });
});

test("a business Error's values end with the thrower's frame", () => {
  const mapped = { inputs: [mapping("order", literalValue({ kind: "string", value: "A-17" }))] };
  assert.deepEqual(run(guarded(inner(serviceWork(), mapped), [], direct), failure()), { ok: false, failure: { tag: "rolledBack", code: "unknown-variable" } });
});

// CIB sets the variables a worker reports with a BPMN Error through `setVariables` before it looks for the catcher
// (`ExternalTaskEntity.java:424-441`; its own `ExternalTaskServiceTest#testHandleBpmnErrorPassVariablesBoundryEvent`).
test("the variables of a worker's BPMN Error outlive its task, caught there, further out or nowhere, beside another path too", () => {
  const outside = run(guarded(inner(externalWork()), [], direct), failure());
  assert.deepEqual(waiting(outside), ["R"]);
  assert.deepEqual(held(outside), { process: ["receipt", "seen"] });
  const own = run(chain([activity("T", externalWork(), { boundaries: [boundary("B", errorTrigger({ code: "FAIL" }))] }), userTask("N")], "none",
    parts({ elements: [userTask("R"), end("RE")], flows: [flow("b1", "B", "R"), flow("b2", "R", "RE")] })), failure());
  assert.deepEqual(waiting(own), ["R"]);
  assert.deepEqual(held(own), { process: ["receipt"] });
  assert.deepEqual(held(run(chain([activity("T", externalWork())], "none"), failure())), { process: ["receipt"] });
  const beside = run(forked(activity("T", externalWork())), failure());
  assert.deepEqual(waiting(beside), ["W"]);
  assert.deepEqual(held(beside), { process: ["receipt"] });
});

test("an uncaught business Error leaves its values on the last path and drops them beside another", () => {
  const last = run(chain([activity("T", serviceWork())], "none"), failure());
  assert.deepEqual(held(last), { process: ["receipt"] });
  const beside = run(forked(activity("T", serviceWork())), failure());
  assert.deepEqual(waiting(beside), ["W"]);
  assert.deepEqual(held(beside), {});
});
