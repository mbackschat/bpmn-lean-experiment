/**
 * An effect result value no output mapping reads, under `LocalValues.activityLocals` (CIB-EXT-0015). CIB's delegate
 * writes every result value as a local of its execution (`CibSevenScriptedEffect#writeLocal`); a task with
 * `camunda:inputOutput` is a scope (`BpmnParse.java:4797-4814`), so that local ends with the task, while on a task
 * without one it lands on the flow execution (`work-local-scope.test.ts`). The standards reading, the OutputSet's, rejects
 * the value instead. The oracle is the retained CIB answer of `send-task-configured-send/send-result-with-output`, whose
 * mapped Send Task commits a result carrying an undeclared value and writes nothing.
 *
 * `Start → T → End`, `T` a Service Task.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Outcome, State } from "@bpmn-lean/kernel";

import { activity, base, externalWork, mapping, serviceWork, task, variable, withOptions, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

function resultWithReceipt(envelope: Json, localValues: string, outcome: Json = {
  kind: "success", outputs: [{ name: "receipt", value: { kind: "string", value: "r-1" } }],
}, work: Json = serviceWork()): Outcome {
  const decoded = decodeProgram(wired(withOptions(task(activity("T", work, envelope))(base()), {
    localValues, undeclaredWrite: "atInstanceRoot",
  })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state: State | null = null;
  const stimuli = [
    { kind: "start", instanceId: "I", variables: [{ name: "order", value: { kind: "string", value: "A-17" } }] },
    {
      kind: "effectResult", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
      outcome,
    },
  ];
  let answer: Outcome | null = null;
  for (const raw of stimuli) {
    const stimulus = stimulusFromJson({ commandId: "c", ...raw });
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    answer = step(decoded.value, state, stimulus.value[1]);
    if (!answer.ok) return answer;
    state = answer.value;
  }
  return answer!;
}

const rootNames = (outcome: Outcome): unknown =>
  outcome.ok ? new Map(variablesOf(outcome.value.variables)).get(rootScope)?.map(([name]) => name) : outcome;

const mapped = { inputs: [mapping("correlationId", variable("order"))] };

test("a mapped task's result value no output reads ends with the task under activity locals", () => {
  assert.deepEqual(rootNames(resultWithReceipt(mapped, "activityLocals")), ["order"]);
});

test("the OutputSet reading rejects it, and a task without mappings, which CIB makes no scope, leaves it outside", () => {
  const undeclared = { ok: false, failure: { tag: "rejected", code: "undeclared-output" } };
  assert.deepEqual(resultWithReceipt(mapped, "outputSet"), undeclared);
  assert.deepEqual(rootNames(resultWithReceipt({}, "activityLocals")), ["order", "receipt"]);
});

// R-N3 E1: an external task worker's `localVariables` land in the task's own frame, after its `variables` were written.
const workerLocal = (outputs: Json[]): Json => ({
  kind: "success", outputs, locals: [{ name: "w", value: { kind: "string", value: "local" } }],
});

test("a worker's locals on an effect that is no external task are rejected, as CIB has no such report there", () => {
  assert.deepEqual(resultWithReceipt({}, "activityLocals", workerLocal([])),
    { ok: false, failure: { tag: "rejected", code: "effect-worker-report-not-external" } });
});

// An external task is always a scope (`BpmnParse.java:2553-2556`), so a worker's local ends with it.
test("a worker's local ends with the external task, mapped or not, and its outputs read it", () => {
  const copied = { inputs: [mapping("correlationId", variable("order"))], outputs: [mapping("copied", variable("w"))] };
  assert.deepEqual(rootNames(resultWithReceipt(copied, "activityLocals", workerLocal([]), externalWork())), ["copied", "order"]);
  assert.deepEqual(rootNames(resultWithReceipt({}, "activityLocals", workerLocal([]), externalWork())), ["order"]);
});

const valued = (name: string, value: string): Json => ({ name, value: { kind: "string", value } });
const rootText = (outcome: Outcome): unknown => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return new Map(variablesOf(outcome.value.variables)).get(rootScope)?.map(([name, value]) => [name, (value as { value: unknown }).value]);
};
const completed = (envelope: Json, variables: Json[], locals: Json[] = []): Outcome =>
  resultWithReceipt(envelope, "activityLocals", { kind: "success", outputs: variables, ...(locals.length === 0 ? {} : { locals }) }, externalWork());

// CIB writes a worker's `variables` through `setVariables`, outward from the task's execution
// (`ExternalTaskEntity.java:509-512`; its own `ExternalTaskServiceTest#testCompleteWithVariables`).
test("a worker's variables outlive the external task: a new one lands at the root, a held one is updated where it is", () => {
  assert.deepEqual(rootText(completed({}, [valued("receipt", "r-1")])), [["order", "A-17"], ["receipt", "r-1"]]);
  assert.deepEqual(rootText(completed({}, [valued("order", "changed")])), [["order", "changed"]]);
});

test("a worker's variable of a name an input parameter holds updates that local, which ends with the task", () => {
  assert.deepEqual(rootText(completed({ inputs: [mapping("order", variable("order"))] }, [valued("order", "changed")])), [["order", "A-17"]]);
});

test("a worker's variable is written beside the output that reads it", () => {
  assert.deepEqual(rootText(completed({ outputs: [mapping("copied", variable("receipt"))] }, [valued("receipt", "r-1")])),
    [["copied", "r-1"], ["order", "A-17"], ["receipt", "r-1"]]);
});

test("a worker's local shadows its variable of the same name for the outputs, and the variable is written outside", () => {
  assert.deepEqual(rootText(completed({ outputs: [mapping("copied", variable("w"))] }, [valued("w", "variable")], [valued("w", "local")])),
    [["copied", "local"], ["order", "A-17"], ["w", "variable"]]);
});

test("the OutputSet reading rejects a worker's local as it rejects any undeclared value", () => {
  assert.deepEqual(resultWithReceipt({}, "outputSet", workerLocal([]), externalWork()),
    { ok: false, failure: { tag: "rejected", code: "undeclared-output" } });
});
