/**
 * A Signal thrown with `camunda:async` (R-35): an intermediate catch or an Event-Based Gateway arm of the thrower's own
 * instance takes a delivery job, as CIB schedules one for each subscription that declares a job
 * (`EventSubscriptionEntity.java:108-121`, `BpmnParse.java:3506-3527`), whose run fires it without the payload
 * (CIB-EXT-0073, `ProcessEventJobHandler.java:36-46`) and reads no retry cycle; the job goes with its host where CIB keeps
 * a no-op job (CIB-LIM-0181). A boundary and an Event Sub-Process start declare no job and fire at once with the payload.
 * Admission refuses the throw (`throw.signal.asynchronous`), so every run here is ungated.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, hostView, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, catchEvent, duration, end, eventBased, flow, gateway, literalValue, mapping, qName, replace, scope,
  signal, start, subscription, text, throwing, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const instance = "I";
const str = (value: string): Json => ({ kind: "string", value });

/** A throw of `Sig` carrying `x = "thrown"`, scheduled when `asynchronous`. */
const thrown = (asynchronous: boolean): Json => ({
  signal: {
    payload: {
      signalRef: qName("Sig"), name: text("S"), businessKey: null, asynchronous,
      payload: [{ copy: { mapping: mapping("x", literalValue(str("thrown"))) } }],
    },
  },
});

function decoded(json: Json): Program {
  const program = decodeProgram(wired(withOptions(json, { signalPayload: "variables", undeclaredWrite: "atInstanceRoot" })));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  return program.value;
}

/** `S → P`, whose branches wait at `waiting` and at the User Task `U`, which then throws from `M` and ends at `E2`. */
function forked(asynchronous: boolean, waiting: Json[], flows: Json[]): Program {
  const json = withFlows(
    append(replace(base(), "T", gateway("P", "parallel", { outgoing: ["p1", "p2"] })), ...waiting,
      activity("U", userWork()), throwing("M", thrown(asynchronous)), end("E2")),
    flow("f1", "S", "P"), flow("p2", "P", "U"), flow("u1", "U", "M"), flow("m1", "M", "E2"), ...flows);
  return decoded(json);
}

/** The intermediate catch `C` on the first branch, ending at `E`. */
const caught = (asynchronous: boolean): Program =>
  forked(asynchronous, [catchEvent("C", signal())], [flow("p1", "P", "C"), flow("c1", "C", "E")]);

/** The Event-Based Gateway `G` on the first branch, whose Signal arm `C` and Timer arm `D` end at `E`. */
const armed = (asynchronous: boolean): Program =>
  forked(asynchronous, [gateway("G", eventBased(), { outgoing: ["g1", "g2"] }), catchEvent("C", signal()), catchEvent("D", duration("PT1H"))],
    [flow("p1", "P", "G"), flow("g1", "G", "C"), flow("g2", "G", "D"), flow("c1", "C", "E"), flow("d1", "D", "E")]);

function stimulus(raw: Json, index: number) {
  const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return input.value[1];
}

/** The committed states of `inputs`, in order, or the failure that stopped them. */
function run(program: Program, ...inputs: Json[]): State[] {
  const states: State[] = [];
  for (const [index, raw] of inputs.entries()) {
    const outcome = step(program, states.at(-1) ?? null, stimulus(raw, index));
    assert.ok(outcome.ok, JSON.stringify(outcome));
    states.push(outcome.value);
  }
  return states;
}

const begin: Json = { kind: "start", instanceId: instance, variables: [] };
const complete = (element: string): Json =>
  ({ kind: "command", occurrence: { processInstanceId: instance, elementId: element, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
const fire = (element: string, activation: number): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, occurrence: { processInstanceId: instance, elementId: element, activation, role: "job" } });

/** Each open wait of `state` as `element:phase`, a job's phase or the wait's kind. */
function waits(program: Program, state: State): string[] {
  return [...hostView(program, state).openWaits].map((wait) =>
    `${wait.id.element}:${wait.view.job === null ? "wait" : wait.view.job.phase.tag}`).sort();
}

const rootX = (state: State): unknown =>
  (variablesOf(state.variables).find(([scopeId]) => scopeId === "")?.[1] ?? []).find(([name]) => name === "x")?.[1] ?? null;

test("admission refuses a Signal thrown with camunda:async", () => {
  assert.equal(admit(caught(true)), "throw.signal.asynchronous");
  assert.equal(admit(caught(false)), null);
});

test("an asynchronous throw leaves its own intermediate catch waiting beside a delivery job, whose run fires it without the payload", () => {
  const program = caught(true);
  const [, thrownState, delivered] = run(program, begin, complete("U"), fire("C", 1));
  assert.deepEqual(waits(program, thrownState!), ["C:delivery", "C:wait"]);
  assert.equal(rootX(thrownState!), null);
  assert.deepEqual(waits(program, delivered!), []);
  assert.equal(rootX(delivered!), null);
});

test("a synchronous throw fires its own intermediate catch at once with the payload", () => {
  const program = caught(false);
  const [, thrownState] = run(program, begin, complete("U"));
  assert.deepEqual(waits(program, thrownState!), []);
  assert.deepEqual(rootX(thrownState!), { tag: "string", value: "thrown" });
});

test("an asynchronous throw at an Event-Based Gateway arm takes a delivery job, whose run completes the gateway", () => {
  const program = armed(true);
  const [, thrownState, delivered] = run(program, begin, complete("U"), fire("C", 1));
  assert.deepEqual(waits(program, thrownState!), ["C:delivery", "C:wait", "D:wait"]);
  assert.deepEqual(waits(program, delivered!), []);
});

test("a second asynchronous throw's delivery job goes with the catch the first one fired", () => {
  const twice = withFlows(
    append(replace(base(), "T", gateway("P", "parallel", { outgoing: ["p1", "p2"] })), catchEvent("C", signal()),
      activity("U", userWork()), throwing("M", thrown(true)), throwing("N", thrown(true)), end("E2")),
    flow("f1", "S", "P"), flow("p1", "P", "C"), flow("c1", "C", "E"), flow("p2", "P", "U"), flow("u1", "U", "M"),
    flow("m1", "M", "N"), flow("n1", "N", "E2"));
  const program = decoded(twice);
  const [, thrownState, delivered] = run(program, begin, complete("U"), fire("C", 1));
  assert.deepEqual(waits(program, thrownState!), ["C:delivery", "C:delivery", "C:wait"]);
  assert.deepEqual(waits(program, delivered!), []);
});

test("a boundary and an Event Sub-Process start of the thrower's instance receive an asynchronous throw at once with the payload", () => {
  const json = withFlows(
    append(replace(base(), "T", gateway("P", "parallel", { outgoing: ["p1", "p2"] })),
      activity("A", userWork(), { boundaries: [boundary("B", signal(), { interrupting: false })] }), end("BE"),
      scope("H", { eventSubProcess: { start: subscription(signal()), interrupting: false } }), start("HS", signal(), [], "H"),
      end("HE", "none", "H"), activity("U", userWork()), throwing("M", thrown(true)), end("E2")),
    flow("f1", "S", "P"), flow("p1", "P", "A"), flow("a1", "A", "E"), flow("b1", "B", "BE"), flow("h1", "HS", "HE"),
    flow("p2", "P", "U"), flow("u1", "U", "M"), flow("m1", "M", "E2"));
  const program = decoded(json);
  const [, thrownState] = run(program, begin, complete("U"));
  assert.deepEqual(waits(program, thrownState!), ["A:wait", "B:wait", "HS:wait"]);
  assert.deepEqual(rootX(thrownState!), { tag: "string", value: "thrown" });
});
