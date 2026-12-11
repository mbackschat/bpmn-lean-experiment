/**
 * R-02: a looping element's own `asyncAfter` marks its Multi-Instance body (`BpmnParse.java:2412-2426`), whose
 * completion, by exhaustion or by its completion condition, leaves one job per flow it leaves by at `<id>#multiInstanceBody`
 * (`PvmAtomicOperationTransitionDestroyScope.java:58-90`, `PvmAtomicOperationTransitionNotifyListenerTake.java:27-29`), the
 * kernel's `JobPhase.after` on the element's job counter. The body's scope is gone before the job: its run only takes the
 * flow. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, definitionCapabilities, valuesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import { activity, base, loop, task, userWork, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, driveFrom, instance } from "./compensation-support.ts";

/** `S -> T -> E`, `T` a User Task looping in `mode` over `items`, its body marked `asyncAfter`, with `over` on its loop. */
const looping = (mode: string, over: Json = {}, env: Json = {}): Json => wired(task(activity("T", userWork(), {
  asyncAfter: true, multiInstance: loop({ mode, ...over }), ...env,
}))(base()));

const variables = (flag = false): Json[] => [
  { name: "flag", value: { kind: "boolean", value: flag } },
  { name: "items", value: { kind: "stringList", value: ["a", "b"] } },
];
const complete = (activation: number): Json => ({
  kind: "command", occurrence: { processInstanceId: instance, elementId: "T", activation },
  action: { kind: "completeUserTask", values: [{ name: "result", value: { kind: "string", value: "done" } }] },
});
const fire: Json = { kind: "timerFire", logicalTimeMs: 0, occurrence: { processInstanceId: instance, elementId: "T", activation: 1, role: "job" } };

function observed(outcome: Outcome) {
  const state = committedState(outcome);
  const waits = valuesOf(state.openItems).map((item) => {
    const kind = item.kind as { tag: string; detail?: { phase?: unknown } };
    return kind.tag === "job" ? `${item.element}:job:${JSON.stringify(kind.detail?.phase)}` : `${item.element}:${kind.tag}`;
  }).sort();
  return { waits, status: state.status };
}

const leftByJob = { waits: ['T:job:{"tag":"after","flow":"f2"}'], status: "running" };

for (const mode of ["parallel", "sequential"]) {
  test(`a ${mode} body marked asyncAfter completes by exhaustion and leaves its job on the flow it leaves by`, () => {
    const program = looping(mode);
    assert.equal(admit(decoded(program)), null);
    assert.deepEqual(observed(driveFrom(program, variables(), complete(1), complete(2))), leftByJob);
  });

  test(`running a ${mode} body's asyncAfter job takes its flow, which ends the instance`, () => {
    const program = looping(mode);
    assert.deepEqual(observed(driveFrom(program, variables(), complete(1), complete(2), fire)), { waits: [], status: "completed" });
  });

  test(`a ${mode} body marked asyncAfter whose completion condition holds leaves its job, the remaining instances gone`, () => {
    const program = looping(mode, { completionCondition: { variable: { name: "flag" } } });
    assert.deepEqual(observed(driveFrom(program, variables(true), complete(1))), leftByJob);
    assert.deepEqual(observed(driveFrom(program, variables(true), complete(1), fire)), { waits: [], status: "completed" });
  });
}

function decoded(program: Json) {
  const read = decodeProgram(program);
  assert.ok(read.ok, read.ok ? "" : read.refusal);
  return read.value;
}

test("a looping element's asyncAfter job definition is its Multi-Instance body's", () => {
  // CIB declares the body's marks on `<id>#multiInstanceBody` (`BpmnParse.java:2416-2419`).
  assert.deepEqual((definitionCapabilities(decoded(looping("parallel"))) as Json).jobDefinitions, [
    { elementId: "T", subject: "multiInstanceBody", kind: "asyncAfter" },
  ]);
});
