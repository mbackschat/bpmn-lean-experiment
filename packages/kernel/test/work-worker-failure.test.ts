/**
 * An external task worker's failure report (R-N3 E3, E4, E7; CIB-EXT-0066): CIB writes the report's variables and locals,
 * stores its message, cut to 666 UTF-16 units, and sets the task's retries to the worker's absolute count, opening the
 * incident at 0 with the stored message (`ExternalTaskEntity.java:305-309`, `:402-422`, `:443-453`). The task stays, so
 * the writes' delayed variable events are dropped with the command and no Conditional item is offered them
 * (`PvmExecutionImpl.java:1981,1999-2012`).
 *
 * A report on an external task whose `camunda:errorEventDefinition` holds raises the definition's Error instead, with the
 * stored message, and its writes run on with the raise (`ExternalTaskEntity.java:519-545`, R-N3 E2, E5, E6).
 *
 * `S -> P`, a Parallel fork to the Service Task `W`, whose output `flag` copies its result `r`, and the Conditional catch
 * `C` on `${flag}`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, catchEvent, end, errorTrigger, externalWork, flow, gateway, juel, mapping, replace, serviceWork, variable,
  withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = {
  evaluator: "juel", conditionalRetrigger: "eachWrite", submission: "installsVariables", technicalFailure: "incident",
  undeclaredWrite: "atInstanceRoot", localValues: "activityLocals",
};

const flagged: Json = { condition: { payload: { condition: juel({ identifier: { name: "flag" } }), variableName: null, variableEvents: [] } } };

function admitted(over: Json = {}, work: Json = externalWork()): Program {
  const envelope = { outputs: [mapping("flag", variable("r"))] };
  const json = withFlows(
    append(replace(base(), "T", gateway("P", "parallel", { outgoing: ["p1", "p2"] })),
      activity("W", work, envelope), end("ET"), catchEvent("C", flagged), end("EC")),
    flow("p0", "S", "P"), flow("pe", "P", "E"), flow("p1", "P", "W"), flow("p2", "P", "C"), flow("w1", "W", "ET"), flow("c1", "C", "EC"));
  const decoded = decodeProgram(wired(withOptions({ ...json, variables: ["flag"] }, { ...options, ...over })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

/** `admitted`'s fork with `W` an external task declaring `definitions`, caught by its Error boundary `B` on `E-42`, which
 * keeps the Error's message in `msg`. */
function erring(definitions: Json[]): Program {
  const caught = { boundaries: [boundary("B", errorTrigger({ code: "E-42", messageVariable: "msg" }), { outgoing: ["b1"] })] };
  const json = withFlows(
    append(replace(base(), "T", gateway("P", "parallel", { outgoing: ["p1", "p2"] })),
      activity("W", externalWork(definitions), caught), end("ET"), catchEvent("C", flagged), end("EC"),
      end("EB")),
    flow("p0", "S", "P"), flow("pe", "P", "E"), flow("p1", "P", "W"), flow("p2", "P", "C"), flow("w1", "W", "ET"), flow("c1", "C", "EC"),
    flow("b1", "B", "EB"));
  const decoded = decodeProgram(wired(withOptions({ ...json, variables: ["flag"] }, { ...options, errorCatchVariables: "eventScope" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

const definition = (expression: Json | null, errorRef: string | null = "Err"): Json =>
  ({ errorRef, code: errorRef === null ? null : "E-42", expression, codeVariable: null, messageVariable: null });
const onFlag = definition({ variable: { name: "flag" } });

function run(program: Program, raws: readonly Json[]): Outcome {
  let state: State | null = null;
  let outcome: Outcome | null = null;
  for (const raw of raws) {
    const input = stimulusFromJson(raw);
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    outcome = step(program, state, input.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  assert.ok(outcome !== null);
  return outcome;
}

const begin: Json = { kind: "start", commandId: "start", instanceId: "I", variables: [] };
const occurrence = { processInstanceId: "I", elementId: "W", activation: 1 };
const flag: Json = { name: "flag", value: { kind: "boolean", value: true } };
const report = (retries: number, message: string | null = "down", variables: Json[] = [flag], locals: Json[] = []): Json => ({
  kind: "effectResult", commandId: `fail-${retries}`, occurrence,
  outcome: { kind: "technicalFailure", ...(message === null ? {} : { message }), worker: { retries, variables, locals } },
});

const open = (outcome: Outcome): string[] => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return valuesOf(outcome.value.openItems).map((item) => item.element).sort();
};
const kindOf = (outcome: Outcome, element: string): Json => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return valuesOf(outcome.value.openItems).find((item) => item.element === element)!.kind as unknown as Json;
};
const rootNames = (outcome: Outcome): unknown => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return new Map(variablesOf(outcome.value.variables)).get(rootScope)?.map(([name]) => name);
};

test("a report with retries left keeps the task with the worker's count, writes its variables and offers them to no Conditional", () => {
  const failed = run(admitted(), [begin, report(5)]);
  assert.deepEqual(open(failed), ["C", "W"]);
  assert.deepEqual(rootNames(failed), ["flag"]);
  const kind = kindOf(failed, "W") as { tag: string; detail: { retries: number; errorMessage?: string; failures: number } };
  assert.equal(kind.tag, "effect");
  assert.equal(kind.detail.retries, 5);
  assert.equal(kind.detail.errorMessage, "down");
  assert.equal(kind.detail.failures, 0);
});

test("the success that writes the same variable offers it, which fires the Conditional", () => {
  const result: Json = { name: "r", value: { kind: "boolean", value: true } };
  const success: Json = { kind: "effectResult", commandId: "done", occurrence, outcome: { kind: "success", outputs: [result] } };
  assert.deepEqual(open(run(admitted(), [begin, success])), []);
});

test("a report of no retries opens the incident with the stored message, which a report without one clears", () => {
  const exhausted = kindOf(run(admitted(), [begin, report(0, "x".repeat(700), [])]), "W") as {
    tag: string; detail: { generation: number; cause: string | null };
  };
  assert.equal(exhausted.tag, "incident");
  assert.equal(exhausted.detail.generation, 1);
  assert.equal(exhausted.detail.cause, "x".repeat(666));
  const silent = kindOf(run(admitted(), [begin, report(2, "down", []), report(0, null, [])]), "W") as {
    detail: { cause: string | null };
  };
  assert.equal(silent.detail.cause, null);
});

test("the worker's locals land in the task's frame, which its variables pass through to the root", () => {
  const local: Json = { name: "w", value: { kind: "string", value: "l" } };
  const failed = run(admitted(), [begin, report(1, "down", [flag], [local])]);
  assert.ok(failed.ok);
  const holders = variablesOf(failed.value.variables).map(([scope, entries]) => [scope, entries.map(([name]) => name)] as const);
  assert.deepEqual(holders.filter(([scope]) => scope === rootScope), [[rootScope, ["flag"]]]);
  assert.deepEqual(holders.filter(([scope, names]) => scope !== rootScope && names.length > 0).map(([, names]) => names), [["w"]]);
});

test("a worker's report on an effect that is no external task is rejected, as CIB has no such report there", () => {
  assert.deepEqual(run(admitted({}, serviceWork()), [begin, report(1)]),
    { ok: false, failure: { tag: "rejected", code: "effect-worker-report-not-external" } });
});

test("under the host-failure reading a worker's report is unsupported, as any technical failure is", () => {
  assert.deepEqual(run(admitted({ technicalFailure: "hostFailure" }), [begin, report(1)]),
    { ok: false, failure: { tag: "unsupported", code: "effect-technical-failure" } });
});

const succeed = (outputs: Json[]): Json => ({ kind: "effectResult", commandId: "done", occurrence, outcome: { kind: "success", outputs } });
const unflag: Json = { name: "flag", value: { kind: "boolean", value: false } };
const rootValue = (outcome: Outcome, name: string): unknown => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return new Map(new Map(variablesOf(outcome.value.variables)).get(rootScope)).get(name);
};

test("a definition that holds on a failure report raises its Error with the message, and the report's writes reach the Conditional", () => {
  const raised = run(erring([onFlag]), [begin, report(2, "down")]);
  assert.deepEqual(open(raised), []);
  assert.deepEqual(rootValue(raised, "msg"), { tag: "string", value: "down" });
});

test("a definition that holds on a success raises its Error with the message a failure report stored", () => {
  const raised = run(erring([onFlag]), [begin, report(2, "down", []), succeed([flag])]);
  assert.deepEqual(open(raised), []);
  assert.deepEqual(rootValue(raised, "msg"), { tag: "string", value: "down" });
});

test("a definition that does not hold leaves the report its own reading", () => {
  assert.deepEqual(open(run(erring([onFlag]), [begin, succeed([unflag])])), ["C"]);
  assert.deepEqual(open(run(erring([onFlag]), [begin, report(2, "down", [unflag])])), ["C", "W"]);
});

test("only true holds: a definition without an expression, without an errorRef or reading the text true is passed over", () => {
  const passed = [definition(null), definition({ variable: { name: "flag" } }, null), definition({ literal: { value: { kind: "string", value: "true" } } })];
  assert.deepEqual(open(run(erring(passed), [begin, report(2, "down")])), ["C", "W"]);
  assert.deepEqual(open(run(erring([...passed, onFlag]), [begin, report(2, "down")])), []);
});

test("a definition that holds for an Error without a code rolls either report back, as CIB's BpmnError constructor throws", () => {
  const uncoded = { ...(onFlag as object), code: null };
  for (const raw of [succeed([flag]), report(2, "down")]) {
    assert.deepEqual(run(erring([uncoded]), [begin, raw]), { ok: false, failure: { tag: "rolledBack", code: "error-definition-without-code" } });
  }
  assert.deepEqual(open(run(erring([uncoded]), [begin, report(2, "down", [unflag])])), ["C", "W"]);
});

test("a failing definition rolls a success back and is no match on a failure report", () => {
  const failing = [definition({ variable: { name: "missing" } }), onFlag];
  const rolled = run(erring(failing), [begin, succeed([flag])]);
  assert.equal(rolled.ok, false);
  assert.equal(!rolled.ok && rolled.failure.tag, "rolledBack");
  assert.deepEqual(open(run(erring(failing), [begin, report(2, "down")])), []);
});
