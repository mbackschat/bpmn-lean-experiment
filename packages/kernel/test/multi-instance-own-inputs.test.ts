/**
 * Where the input parameters of a looping Activity live (R-49, CIB-EXT-0018). CIB makes the inner Activity no scope for
 * them, since the loop body isolates its instances already (`BpmnParse.java:4801-4815`), so they are locals of the
 * instance's execution: its completion condition reads them (`ParallelMultiInstanceActivityBehavior.java:96`,
 * `SequentialMultiInstanceActivityBehavior.java:53`) and a submission naming one stays there. Work that CIB makes a scope
 * by itself (`Work.ownScope`) keeps them one level below, which is left before the condition is read. The outgoing
 * conditions are read on the body, which holds no instance's names (`multiInstance.outflowReadsInstance`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import {
  activity, base, end, flow, juel, literalValue, loop, mapping, model, receiveWork, start, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const said = (value: boolean): Json => literalValue({ kind: "boolean", value });
const named = (name: string): Json => juel({ identifier: { name } });
const cib = {
  evaluator: "juel", submission: "installsVariables", undeclaredWrite: "atInstanceRoot", multiInstanceBinding: "loopReferences",
  multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
};

type Loop = Readonly<{ mode: "parallel" | "sequential"; work?: Json; input?: string; condition?: Json | null; outflow?: Json; output?: string | null }>;

function looping({ mode, work = userWork(), input = "halt", condition = named("halt"), outflow, output = null }: Loop): Json {
  const characteristics = loop({ mode, inputDataItem: null, outputDataItem: output, elementVariable: "item", completionCondition: condition });
  const flows = outflow === undefined ? [flow("a", "T", "E")] : [{ ...flow("a", "T", "E"), condition: outflow }, flow("b", "T", "E")];
  return wired(withOptions(model(
    [start("S"), activity("T", work, { multiInstance: characteristics, inputs: [mapping(input, said(true))] }), end("E")],
    [flow("s", "S", "T"), ...flows])(base()), cib));
}

function run(json: Json, commands: readonly Json[]): State {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state: State | null = null;
  for (const raw of [{ kind: "start", commandId: "start", instanceId: "I", variables: [
    { name: "halt", value: { kind: "boolean", value: false } }, { name: "items", value: { kind: "stringList", value: ["a", "b"] } }] }, ...commands]) {
    const stimulus = stimulusFromJson(raw);
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    const outcome = step(decoded.value, state, stimulus.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
  }
  return state!;
}

const completed = (values: readonly Json[] = []): Json => ({ kind: "command", commandId: "first",
  occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, action: { kind: "completeUserTask", values } });
const open = (state: State): readonly string[] => valuesOf(state.openItems).map((item) => item.element);
/** The value the instance's root scope holds for `name`, `undefined` without one. */
const atRoot = (state: State, name: string): unknown =>
  variablesOf(state.variables).find(([scope]) => valuesOf(state.scopes).find((entry) => entry.id === scope)?.occurrence === null)?.[1]
    .find(([key]) => key === name)?.[1];

for (const mode of ["parallel", "sequential"] as const) {
  test(`a looping User Task's completion condition reads the instance's own input (${mode})`, () => {
    const state = run(looping({ mode }), [completed()]);
    assert.deepEqual([state.status, open(state)], ["completed", []]);
  });

  for (const output of [null, "halt"]) {
    const submitted = output === null ? "a submission" : "an output data item";
    test(`${submitted} naming a looping User Task's own input stays with the instance (${mode})`, () => {
      const late = completed([{ name: "halt", value: { kind: "string", value: "late" } }]);
      assert.deepEqual(atRoot(run(looping({ mode, condition: null, output }), [late]), "halt"), { tag: "bool", value: false });
    });
  }

  test(`an outgoing condition of a looping Activity may not read what only an instance holds (${mode})`, () => {
    const refusal = (outflow: Json): string | null => {
      const decoded = decodeProgram(looping({ mode, outflow }));
      assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
      return admit(decoded.value);
    };
    assert.equal(refusal(named("item")), "multiInstance.outflowReadsInstance");
    assert.equal(refusal(named("halt")), "multiInstance.outflowReadsInstance");
    assert.equal(refusal(named("approved")), null);
  });

  test(`an outgoing condition of a looping Activity may not read an instance's names under Simple Boolean either (${mode})`, () => {
    const refusal = (name: string): string | null => {
      const outflow = { simpleBoolean: { body: { isPresent: { name } } } };
      const decoded = decodeProgram(withOptions(looping({ mode, condition: null, outflow }), { ...cib, evaluator: "simpleBoolean", multiInstanceCounters: "none" }));
      assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
      return admit(decoded.value);
    };
    assert.equal(refusal("item"), "multiInstance.outflowReadsInstance");
    assert.equal(refusal("halt"), "multiInstance.outflowReadsInstance");
    assert.equal(refusal("approved"), null);
  });
}

test("a looping Receive Task CIB makes a scope keeps its own input below the instance", () => {
  const state = run(looping({ mode: "parallel", work: receiveWork({ messageRef: "M", name: { literal: { value: "M" } } }) }), []);
  const holders = variablesOf(state.variables).filter(([, entries]) => entries.some(([name]) => name === "halt")).map(([scope]) => scope);
  const items = variablesOf(state.variables).filter(([, entries]) => entries.some(([name]) => name === "item")).map(([scope]) => scope);
  assert.equal(items.length, 2);
  assert.equal(holders.filter((scope) => items.includes(scope)).length, 0);
});
