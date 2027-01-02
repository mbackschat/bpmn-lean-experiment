/**
 * R-37: an Error, Escalation or Cancel boundary a raise's search catches, marked `asyncBefore`, stands a job in the scope
 * occurrence it fires in once the catch wrote its variables and cancelled an interrupting host
 * (`Propagation.standCaught`); the job's run fires the boundary afresh by its flows. A Cancel boundary takes its flows only
 * as its compensation's resume, so its mark is refused at the catch. Admission refuses every mark
 * (`job.asynchronous.boundary`), so every run here is past it; each goes through lean-paired.ts, so the Lean kernel
 * answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, end, errorTrigger, escalationTrigger, eventEnvelope, flow, scope, serviceWork, start,
  task, throwing, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cib = { errorCatchVariables: "eventScope", errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot" };
const marks = (marked: boolean): Json => ({ envelope: eventEnvelope({ asyncBefore: marked }) });

function decoded(json: Json): Program {
  const program = decodeProgram(wired(json));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  return program.value;
}

/** The Sub-Process `T`, `PS -> PT -> PE` with `PT` a Service Task, whose Error boundary `B` catches `FAIL` into `W`. */
function subProcessCatch(marked: boolean): Program {
  const host = scope("T", "embedded", {}, {
    boundaries: [boundary("B", errorTrigger({ code: "FAIL", messageVariable: "failMessage" }), marks(marked))],
  });
  const json = append(task(host)(base()), start("PS", null, [], "T"), activity("PT", serviceWork(), {}, "T"), end("PE", "none", "T"),
    activity("W", userWork()));
  return decoded(withOptions(withFlows(json, flow("pf1", "PS", "PT"), flow("pf2", "PT", "PE"), flow("fb", "B", "W"), flow("fw", "W", "E")), cib));
}

/** The Service Task `T` whose own Error boundary `B` catches `FAIL` into `W`, the raise's host arm. */
function hostCatch(marked: boolean): Program {
  const host = activity("T", serviceWork(), { boundaries: [boundary("B", errorTrigger({ code: "FAIL" }), marks(marked))] });
  return decoded(withOptions(withFlows(append(task(host)(base()), activity("W", userWork())), flow("fb", "B", "W"), flow("fw", "W", "E")), cib));
}

/** The Sub-Process `R`, `RS -> X -> RT -> RE` with `X` an Escalation throw, whose non-interrupting boundary `B` leads to `W`. */
function escalationCatch(marked: boolean): Program {
  const host = scope("T", "embedded", {}, {
    boundaries: [boundary("B", escalationTrigger({ code: "X" }), { interrupting: false, ...marks(marked) })],
  });
  const json = append(task(host)(base()), start("RS", null, [], "T"), throwing("X", { escalation: { payload: { code: "X" } } }, "T"),
    activity("RT", userWork(), {}, "T"), end("RE", "none", "T"), activity("W", userWork()), end("WE"));
  return decoded(withFlows(json, flow("r1", "RS", "X"), flow("r2", "X", "RT"), flow("r3", "RT", "RE"), flow("fb", "B", "W"),
    flow("fw", "W", "WE")));
}

/** The Transaction `T`, `LS -> LC` with `LC` a Cancel End, whose Cancel boundary `B` leads to `W`. */
function cancelCatch(marked: boolean): Program {
  const host = scope("T", { transaction: { payload: { method: "compensate" } } }, {}, { boundaries: [boundary("B", "cancel", marks(marked))] });
  const json = append(task(host)(base()), start("LS", null, [], "T"), end("LC", "cancel", "T"), activity("W", userWork()));
  return decoded(withFlows(json, flow("l1", "LS", "LC"), flow("fb", "B", "W"), flow("fw", "W", "E")));
}

function run(program: Program, ...raws: readonly Json[]): Outcome {
  let state: State | null = null;
  let outcome: Outcome | null = null;
  for (const [index, raw] of raws.entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    outcome = step(program, state, input.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  assert.ok(outcome !== null);
  return outcome;
}

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const waits = (state: State): string[] => valuesOf(state.openItems).map((item) => `${item.element}:${item.kind.tag}`).sort();
const variables = (state: State): Record<string, unknown> =>
  Object.fromEntries(variablesOf(state.variables).flatMap(([, entries]) => entries));

const begin: Json = { kind: "start", instanceId: "I", variables: [] };
const at = (elementId: string, over: Json = {}): Json => ({ processInstanceId: "I", elementId, activation: 1, ...over });
const fail = (element: string): Json => ({
  kind: "effectResult", occurrence: at(element), outcome: { kind: "businessFailure", code: "FAIL", message: "boom", outputs: [] },
});
const runJob: Json = { kind: "timerFire", logicalTimeMs: 0, occurrence: at("B", { role: "job" }) };

test("an Error boundary on a Sub-Process marked asyncBefore writes and interrupts at the catch, and its job's run leaves it", () => {
  const caught = committed(run(subProcessCatch(true), begin, fail("PT")));
  assert.deepEqual(waits(caught), ["B:job"]);
  assert.deepEqual(variables(caught), { failMessage: { tag: "string", value: "boom" } });
  assert.deepEqual(waits(committed(run(subProcessCatch(true), begin, fail("PT"), runJob))), ["W:userTask"]);
});

test("an unmarked Error boundary on a Sub-Process leaves at the catch, as before", () => {
  assert.deepEqual(waits(committed(run(subProcessCatch(false), begin, fail("PT")))), ["W:userTask"]);
});

test("a raising Activity's own marked Error boundary stands its job after the Activity left", () => {
  assert.deepEqual(waits(committed(run(hostCatch(true), begin, fail("T")))), ["B:job"]);
  assert.deepEqual(waits(committed(run(hostCatch(true), begin, fail("T"), runJob))), ["W:userTask"]);
  assert.deepEqual(waits(committed(run(hostCatch(false), begin, fail("T")))), ["W:userTask"]);
});

test("a non-interrupting Escalation boundary marked asyncBefore stands its job beside the continuing host", () => {
  assert.deepEqual(waits(committed(run(escalationCatch(true), begin))), ["B:job", "RT:userTask"]);
  assert.deepEqual(waits(committed(run(escalationCatch(true), begin, runJob))), ["RT:userTask", "W:userTask"]);
  assert.deepEqual(waits(committed(run(escalationCatch(false), begin))), ["RT:userTask", "W:userTask"]);
});

test("a Cancel boundary marked asyncBefore is refused at the catch", () => {
  const outcome = run(cancelCatch(true), begin);
  assert.equal(outcome.ok, false);
  assert.match(JSON.stringify(outcome), /job\.asynchronous\.cancelBoundary/);
  assert.deepEqual(waits(committed(run(cancelCatch(false), begin))), ["W:userTask"]);
});
