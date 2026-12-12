/**
 * R-01: a Multi-Instance loop marked `asyncBefore` whose instances stand jobs of their own (`Program.stagesInstances`)
 * stages each instance it generates behind the instance's own job, CIB's `async-before` job at the inner activity
 * (`PvmAtomicOperationActivityStartCreateScope.isAsync`), on a reservation of the element's own counter in the
 * instance's scope occurrence; an effect host's loop stages none, its effect's wait standing for each instance's job
 * (CIB-EXT-0001). The job's run, its input's first work, releases that
 * reservation into the instance, which begins where the job stood and keeps the job's activation. A release acts on its
 * reservation (`beginActs`), so it begins only while the reservation stands; no input reaches a release whose reservation
 * is gone, since nothing runs between the job's run and its release, so the paired cases here hold the release's
 * reachable path. The admission refusal still holds such a loop back, so each program runs through `step` without
 * admission, through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, base, loop, replace, serviceWork, userWork, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { decodeProgram, hostView, step, stimulusFromJson } from "./lean-paired.ts";

/** `S -> T -> E`, `T` doing `work` in a loop in `mode` over `items`, each instance marked `asyncBefore`. */
function staged(mode: string, work: unknown = userWork()) {
  const decoded = decodeProgram(wired(replace(base(), "T", activity("T", work as Record<string, unknown>, {
    multiInstance: loop({ mode, asyncBefore: true }),
  }))));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const start: Json = {
  kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }],
};
const release = (activation: number, logicalTimeMs = 0): Json => ({
  kind: "timerFire", commandId: `release-${activation}-${logicalTimeMs}`, logicalTimeMs,
  occurrence: { processInstanceId: "I", elementId: "T", activation },
});
const complete = (activation: number): Json => ({
  kind: "command", commandId: `complete-${activation}`, occurrence: { processInstanceId: "I", elementId: "T", activation },
  action: { kind: "completeUserTask", values: [{ name: "result", value: { kind: "string", value: "done" } }] },
});

/** Each input's answer, then `T`'s open waits after the last committed one, as activation, role and kind, and the status. */
function journey(program: ReturnType<typeof staged>, stimuli: readonly Json[]): unknown[] {
  let state = null;
  const out: unknown[] = [];
  for (const stimulus of stimuli) {
    const input = stimulusFromJson(stimulus);
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(program, state, input.value[1]);
    out.push(outcome.ok ? "committed" : outcome.failure);
    if (outcome.ok) state = outcome.value;
  }
  if (state === null) return out;
  const view = hostView(program, state);
  const waits = [...view.openWaits].filter((wait) => wait.id.element === "T")
    .map((wait) => [wait.id.activation, wait.id.role ?? "element", wait.view.job === null ? "task" : "job"]);
  return [...out, waits, state.status];
}

test("a parallel loop marked asyncBefore stages every instance behind its own job and begins none", () => {
  assert.deepEqual(journey(staged("parallel"), [start]),
    ["committed", [[1, "element", "job"], [2, "element", "job"]], "running"]);
});

test("a sequential loop marked asyncBefore stages only its first instance", () => {
  assert.deepEqual(journey(staged("sequential"), [start]), ["committed", [[1, "element", "job"]], "running"]);
});

test("an instance's job releases that instance where the job stood, keeping its activation", () => {
  assert.deepEqual(journey(staged("parallel"), [start, release(2)]),
    ["committed", "committed", [[1, "element", "job"], [2, "element", "task"]], "running"]);
});

test("a released instance's job is gone, so running it again is refused", () => {
  assert.deepEqual(journey(staged("parallel"), [start, release(1), release(1)]).slice(0, 3),
    ["committed", "committed", { tag: "rejected", code: "unknown-timer" }]);
});

test("a sequential loop stages its next instance when the one before completes", () => {
  const program = staged("sequential");
  assert.deepEqual(journey(program, [start, release(1), complete(1)]),
    ["committed", "committed", "committed", [[2, "element", "job"]], "running"]);
  assert.deepEqual(journey(program, [start, release(1), complete(1), release(2), complete(2)]),
    ["committed", "committed", "committed", "committed", "committed", [], "completed"]);
});

test("an effect host's loop marked asyncBefore stages nothing: each instance shows only its effect's wait", () => {
  // The effect's wait stands for each instance's job (CIB-EXT-0001), so no instance stands a job of its own.
  for (const mode of ["parallel", "sequential"]) {
    const program = staged(mode, serviceWork());
    const input = stimulusFromJson(start);
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(program, null, input.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    const waits = [...hostView(program, outcome.value).openWaits].filter((wait) => wait.id.element === "T")
      .map((wait) => [wait.id.activation, wait.id.role ?? "element", wait.view.job === null ? "effect" : "job"]);
    assert.deepEqual(waits, mode === "parallel" ? [[1, "element", "effect"], [2, "element", "effect"]] : [[1, "element", "effect"]]);
  }
});
