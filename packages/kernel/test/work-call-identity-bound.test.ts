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
  activity, append, base, callWork, definitionRef, end, eventSubProcess, flow, gateway, mapping, model, scope, signal, signalThrow, start, task, throwing,
  userWork, variable, withEventEnvelope, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const bounds = (instanceIdentityBytes: number): Json => ({
  bounds: { containerLevels: 4, containerMembers: 32, valueNodes: 256, canonicalBytes: 16384, textBytes: 1024, keyBytes: 1024, instanceIdentityBytes,
    scriptAnswers: 64, listenerAnswers: 64, scriptOperations: 64, closureSteps: 100000, closureWork: 10000000 },
});

function started(instanceIdentityBytes: number, work = callWork()) {
  const caller = append(task(activity("T", work))(base()), start("CS"), end("CE"));
  const program = withFlows({ ...caller, processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [],
    executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] }, flow("cf", "CS", "CE"));
  const decoded = decodeProgram(wired(withOptions(program, { ...bounds(instanceIdentityBytes), branchSchedule: "declarationDepthFirst" })));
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

test("under declarationDepthFirst a Call refuses a called instance past the bound before it evaluates an input", () => {
  const reading = callWork({ inputs: [mapping("x", variable("missing"))] });
  assert.deepEqual(started(13, reading), { ok: false, failure: { tag: "unsupported", code: "instance-identity-bound" } });
  assert.notDeepEqual(started(14, reading), started(13, reading));
  assert.equal(started(14, reading).ok, false);
});

/**
 * Under `orderInvariant` the commit numbers one closure's activations of `C` in its schedule-free order, so the commit
 * can raise the number a Call measured its instance by: the start forks to the Signal throw `X` and the Tasks `T1`..`T9`,
 * each leading to `C`, whose called process waits in `CU`; the root's Event Sub-Process `H` catches the Signal. `C`
 * through `X` runs first, under the provisional name `call:1:I:1:C:1`, 14 bytes, but its unit is the deepest, so the
 * commit numbers it 10: `call:1:I:1:C:10`, 15 bytes, which the commit's check refuses past a 14-byte bound, whether the
 * called process waits in `CU` or, unless `waits`, ended in the closure. With eight Tasks the highest number is 9.
 */
function forked(instanceIdentityBytes: number, waits = true, others = 9, marks: Json = {}) {
  const tasks = Array.from({ length: others }, (_, at) => `T${String(at + 1)}`);
  const json = model([
    start("S"), gateway("P", "parallel"), throwing("X", signalThrow), ...tasks.map((id) => activity(id, "manual")), activity("C", callWork()),
    end("E"), scope("H", eventSubProcess(signal(), false)), start("HS", signal(), [], "H"), end("HE", "none", "H"),
    withEventEnvelope(start("CS"), marks),
    activity("CU", waits ? userWork() : "manual"), end("CE"),
  ], [
    flow("s", "S", "P"), flow("px", "P", "X"), flow("x", "X", "C"), ...tasks.flatMap((id) => [flow(`p${id}`, "P", id), flow(`c${id}`, id, "C")]),
    flow("c", "C", "E"), flow("h", "HS", "HE"), flow("cs", "CS", "CU"), flow("cu", "CU", "CE"),
  ])(base());
  const program = { ...json, processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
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

test("under orderInvariant the commit refuses the name of a called instance that ended in its closure", () => {
  assert.deepEqual(forked(14, false), { ok: false, failure: { tag: "unsupported", code: "instance-identity-bound" } });
  assert.equal(forked(15, false).ok, true);
  assert.equal(forked(14, false, 8).ok, true);
});

// R-37: a called start marked asyncBefore stands its job in the called root, so the closure begins nothing there.
test("under orderInvariant the commit refuses the name of a called instance whose start stands as a job", () => {
  assert.deepEqual(forked(14, true, 9, { asyncBefore: true }), { ok: false, failure: { tag: "unsupported", code: "instance-identity-bound" } });
  assert.equal(forked(15, true, 9, { asyncBefore: true }).ok, true);
});
