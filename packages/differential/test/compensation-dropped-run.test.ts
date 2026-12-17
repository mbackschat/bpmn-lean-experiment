/**
 * What a compensation run does when the work it waits for ends otherwise than by completing while the run stands.
 *
 * Work of a compensation run that went meanwhile (CIB-LIM-0055): a catcher that interrupts a run's scope occurrence
 * drops the run as soon as it has decided (`Compensation.dropWithin`), while its interruption is still queued, so a
 * handler's completion or a readiness unit that ran before that interruption would find no run. The kernel answers
 * `unsupported`, as for all other work an interruption overtakes, rather than losing the work or calling it an invariant
 * failure. No schedule known to us reaches the two answers (kernel and scenario suites, measured 2026-12-16), so the
 * mutants drop the runs right before the hook reads them, outside the kernel's modules.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hooks, step, stimulusFromJson } from "@bpmn-lean/kernel";
import type { Outcome, State } from "@bpmn-lean/kernel";

import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { chain, compensateAll, complete, handlerTask, instance, parts, userTask } from "../../kernel/test/compensation-support.ts";

type Hooks = typeof hooks;

/** `S -> A -> E`, where `E` compensates `A` by the User Task `HA`. */
const program = chain([userTask("A", "HA")], compensateAll, parts({ elements: [handlerTask("HA")], flows: [] }));

/** The outcome of completing `A`, which begins the handler, and then `HA`, under `under`. */
function compensated(under: Hooks): Outcome {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const start: Json = { kind: "start", instanceId: instance, variables: [] };
  let state: State | null = null;
  for (const stimulus of [start, complete("A"), complete("HA")]) {
    const parsed = stimulusFromJson({ commandId: "c", ...stimulus });
    assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
    const outcome: Outcome = step(under, decoded.value, state, parsed.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  assert.ok(state !== null);
  return { ok: true, value: state };
}

/** `state` without its compensation runs and what counts them, as `Compensation.dropWithin` of the root leaves it. */
const withoutRuns = (state: State): State => ({
  ...state,
  slots: { ...state.slots, compensation: { ...state.slots.compensation, runs: null, holders: null, resumes: null, triggers: null } },
});

const overtaken = { ok: false, failure: { tag: "unsupported", code: "interrupted-before-wait" } };

test("a handler's completion and the run's end find the run while it stands", () => {
  const outcome = compensated(hooks);
  assert.ok(outcome.ok && outcome.value.status === "completed");
});

// No admitted model under the standards profile leaves a handler this way yet, so the mutant ends the one that completes.
test("a handler that ended without completing has reached a final state, so its run goes on under the standards profile", () => {
  const outcome = compensated({ ...hooks, handlerCompleted: hooks.handlerEnded });
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.equal(outcome.value.status, "completed");
});

test("a handler that completes once its run was dropped is work an interruption overtook", () => {
  assert.deepEqual(compensated({
    ...hooks, handlerCompleted: (ctx, occurrence, state) => hooks.handlerCompleted(ctx, occurrence, withoutRuns(state)),
  }), overtaken);
});

test("a readiness unit of a run that was dropped is work an interruption overtook", () => {
  assert.deepEqual(compensated({
    ...hooks,
    compensationReady: (ctx, scope, trigger, ordinal, state) => hooks.compensationReady(ctx, scope, trigger, ordinal, withoutRuns(state)),
  }), overtaken);
});
