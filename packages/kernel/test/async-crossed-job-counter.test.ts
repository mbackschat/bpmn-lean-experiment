/**
 * CIB-OP-0008 and CIB-EXT-0001: an effect host's `asyncBefore` stands no job of the kernel, whose effect wait stands for
 * CIB's `async-before` job, but CIB still creates that job where the occurrence begins, and the runner ranks every
 * `async-before` and `async-after` job created at the element (`CibSevenOccurrences.jobActivation`). So the crossing
 * numbers one activation on the element's job counter, and the `asyncAfter` job its completion leaves numbers after it
 * (`scenarios/open-rows/effect-host-double-marks`). A looping host's instance mark is CIB's job at the inner activity,
 * which ranks apart from the Multi-Instance body's jobs the element's job counter holds, so it numbers none. Each run goes
 * through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, base, loop, replace, scriptWork, serviceWork, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { decodeProgram, hostView, step, stimulusFromJson } from "./lean-paired.ts";

const cib: Json = { branchSchedule: "declarationDepthFirst", technicalFailure: "incident", continuationFailure: "incident" };

/** `S -> T -> E`, `T` hosting `work` with the envelope `env`. */
function hosting(work: Json, env: Json) {
  const decoded = decodeProgram(wired(withOptions(replace(base(), "T", activity("T", work, env)), cib)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const items: Json = { name: "items", value: { kind: "stringList", value: ["a", "b"] } };
const start: Json = { kind: "start", commandId: "start", instanceId: "I", variables: [items] };
const success = (activation: number): Json => ({
  kind: "effectResult", commandId: `result-${activation}`, outcome: { kind: "success", outputs: [] },
  occurrence: { processInstanceId: "I", elementId: "T", activation },
});
const runJob = (activation: number): Json => ({
  kind: "timerFire", commandId: `job-${activation}`, logicalTimeMs: 0,
  occurrence: { processInstanceId: "I", elementId: "T", activation, role: "job" },
});

/** Each input's answer, then `T`'s open waits after the last committed one, as activation and kind. */
function journey(program: ReturnType<typeof hosting>, stimuli: readonly Json[]): unknown[] {
  let state = null;
  const out: unknown[] = [];
  for (const stimulus of stimuli) {
    const input = stimulusFromJson(stimulus);
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(program, state, input.value[1]);
    out.push(outcome.ok ? "committed" : outcome.failure.tag);
    if (outcome.ok) state = outcome.value;
  }
  const waits = state === null ? [] : [...hostView(program, state).openWaits].filter((wait) => wait.id.element === "T")
    .map((wait) => [wait.id.activation, wait.id.role ?? "element", wait.view.job === null ? "effect" : "job"]);
  return [...out, waits];
}

for (const [kind, work] of [["Service", serviceWork()], ["Script", scriptWork()]] as const) {
  test(`a ${kind} Task's crossed asyncBefore takes the first job activation, so its asyncAfter job is the second`, () => {
    const program = hosting(work, { asyncBefore: true, asyncAfter: true });
    assert.deepEqual(journey(program, [start, success(1)]), ["committed", "committed", [[2, "job", "job"]]]);
    // Activation 1 names the crossed job, which the effect's run consumed; the second runs the `asyncAfter` job.
    assert.deepEqual(journey(program, [start, success(1), runJob(1), runJob(2)]),
      ["committed", "committed", "rejected", "committed", []]);
  });

  test(`a ${kind} Task with asyncAfter alone crosses nothing, so its asyncAfter job is the first`, () => {
    const program = hosting(work, { asyncAfter: true });
    assert.deepEqual(journey(program, [start, success(1)]), ["committed", "committed", [[1, "job", "job"]]]);
  });
}

test("a looping Service Task's instance marks number no job, so its body's asyncAfter job is the first", () => {
  const program = hosting(serviceWork(), { asyncAfter: true, multiInstance: loop({ outputDataItem: null, asyncBefore: true }) });
  assert.deepEqual(journey(program, [start, success(1), success(2)]), ["committed", "committed", "committed", [[1, "job", "job"]]]);
});

test("a looping Service Task's body asyncBefore job is the first, its asyncAfter job the second, its instances number none", () => {
  const program = hosting(serviceWork(), {
    asyncBefore: true, asyncAfter: true, multiInstance: loop({ outputDataItem: null, asyncBefore: true }),
  });
  assert.deepEqual(journey(program, [start, runJob(1), success(1), success(2)]),
    ["committed", "committed", "committed", "committed", [[2, "job", "job"]]]);
});
