/**
 * The instance-identity bound at a Call (OD14, `Bounds.instanceIdentityBytes`): a called instance's identifier embeds
 * its caller's, so the Call refuses to start one whose identifier would take more UTF-8 bytes than the program's bound,
 * and starts one that fits exactly. `T` calls `Called`, whose none start `CS` reaches `CE`; started as `I`, the called
 * instance is `call:1:I:1:T:1`, 14 bytes.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";

import {
  activity, append, base, callWork, definitionRef, end, eventSubProcess, flow, gateway, model, scope, signal, signalThrow, start, task, throwing,
  userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const bounds = (instanceIdentityBytes: number): Json => ({
  bounds: { containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, instanceIdentityBytes,
    scriptAnswers: 64, closureSteps: 100000, closureWork: 10000000 },
});

function started(instanceIdentityBytes: number) {
  const caller = append(task(activity("T", callWork()))(base()), start("CS"), end("CE"));
  const program = withFlows({ ...caller, processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [],
    executable: true, declarations: [], priorities: { job: null, task: null } }] }, flow("cf", "CS", "CE"));
  const decoded = decodeProgram(wired(withOptions(program, bounds(instanceIdentityBytes))));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(decoded.value, null, stimulus.value[1]);
}

test("a Call whose called instance's identifier exceeds the bound is refused as instance-identity-bound", () => {
  assert.deepEqual(started(13), { ok: false, failure: { tag: "unsupported", code: "instance-identity-bound" } });
});

test("a Call whose called instance's identifier takes exactly the bound starts it", () => {
  assert.equal(started(14).ok, true);
});

/**
 * Under `orderInvariant` the commit numbers one closure's activations of `C` in its schedule-free order, so the commit
 * can raise the number a Call measured its instance by: the start forks to the Signal throw `X` and the Tasks `T1`..`T9`,
 * each leading to `C`, whose called process waits in `CU`; the root's Event Sub-Process `H` catches the Signal. `C`
 * through `X` runs first, so its invoke measures `call:1:I:1:C:1`, 14 bytes, but its unit is the deepest, so the commit
 * numbers it 10: `call:1:I:1:C:10`, 15 bytes, which the commit's check refuses past a 14-byte bound.
 */
function forked(instanceIdentityBytes: number) {
  const tasks = Array.from({ length: 9 }, (_, at) => `T${String(at + 1)}`);
  const json = model([
    start("S"), gateway("P", "parallel"), throwing("X", signalThrow), ...tasks.map((id) => activity(id, "manual")), activity("C", callWork()),
    end("E"), scope("H", eventSubProcess(signal(), false)), start("HS", signal(), [], "H"), end("HE", "none", "H"), start("CS"),
    activity("CU", userWork()), end("CE"),
  ], [
    flow("s", "S", "P"), flow("px", "P", "X"), flow("x", "X", "C"), ...tasks.flatMap((id) => [flow(`p${id}`, "P", id), flow(`c${id}`, id, "C")]),
    flow("c", "C", "E"), flow("h", "HS", "HE"), flow("cs", "CS", "CU"), flow("cu", "CU", "CE"),
  ])(base());
  const program = { ...json, processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null } }] };
  const decoded = decodeProgram(wired(withOptions(program, { ...bounds(instanceIdentityBytes), branchSchedule: "orderInvariant" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(decoded.value, null, stimulus.value[1]);
}

test("under orderInvariant the commit refuses a called instance its activation's committed number takes past the bound", () => {
  assert.deepEqual(forked(14), { ok: false, failure: { tag: "unsupported", code: "instance-identity-bound" } });
});

test("under orderInvariant the commit keeps called instances whose committed numbers fit the bound", () => {
  const outcome = forked(15);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(valuesOf(outcome.value.scopes).flatMap((entry) => entry.calledInstance ?? []).filter((name) => name === "call:1:I:1:C:10"),
    ["call:1:I:1:C:10"]);
});
