/**
 * R-06: an Event Sub-Process's own `asyncBefore` stands a job on its job counter in the scope occurrence its start fires
 * in (`programStandsParent`); the firing writes and interrupts at once, and the job's run begins the Event Sub-Process
 * afresh. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, definitionCapabilities, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, duration, end, eventSubProcess, flow, message, replace, scope, start, text, userWork,
  withEventEnvelope, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot", signalPayload: "variables", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" };
const order = message({ messageRef: "M", name: text("M") });

/** The process-level Event Sub-Process `id` on `trigger`, marked `asyncBefore` where `marked`: `${id}S -> ${id}T -> ${id}E`. */
function handler(id: string, trigger: Json, interrupting: boolean, marked = true, startMarked = false): Json[] {
  return [scope(id, eventSubProcess(trigger, interrupting), {}, { asyncBefore: marked }),
    withEventEnvelope(start(`${id}S`, trigger, [], id), { asyncBefore: startMarked }),
    activity(`${id}T`, userWork(), {}, id), end(`${id}E`, "none", id)];
}

/** `S -> T -> E`, `T` a User Task, beside the Event Sub-Processes `handlers` describes. */
function program(...handlers: Json[][]): Program {
  const ids = handlers.map((elements) => (Object.values(elements[0] as Json)[0] as { header: { id: string } }).header.id);
  const json = withFlows(append(replace(base(), "T", activity("T", userWork())), ...handlers.flat()),
    ...ids.flatMap((id) => [flow(`${id}1`, `${id}S`, `${id}T`), flow(`${id}2`, `${id}T`, `${id}E`)]));
  const decoded = decodeProgram(wired({ ...withOptions(json, options), variables: ["received"] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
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
const reservations = (state: State): string[] =>
  valuesOf(state.occurrences).filter((occurrence) => !occurrence.begun).map((occurrence) => `${occurrence.element}:${occurrence.role}`).sort();
const received = (state: State): unknown =>
  variablesOf(state.variables).flatMap(([, entries]) => entries.filter(([key]) => key === "received").map(([, value]) => value));

const begin: Json = { kind: "start", instanceId: "I", variables: [] };
const at = (elementId: string, over: Json = {}): Json => ({ processInstanceId: "I", elementId, activation: 1, ...over });
const deliver = (elementId: string, messageId = "M"): Json => ({
  kind: "deliver", occurrence: at(elementId), trigger: { kind: "message", channel: { kind: "directMessage", messageId } },
  variables: [{ name: "received", value: { kind: "string", value: "p" } }],
});
const runJob = (elementId: string, over: Json = {}): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, occurrence: at(elementId, { role: "job" }), ...over });
const complete = (element: string): Json =>
  ({ kind: "command", occurrence: at(element), action: { kind: "completeUserTask", values: [] } });

test("an interrupting Event Sub-Process marked asyncBefore interrupts and writes at the firing, and its job's run begins it", () => {
  const marked = program(handler("H", order, true));
  const stood = committed(run(marked, begin, deliver("HS")));
  assert.deepEqual(waits(stood), ["H:job"]);
  assert.deepEqual(received(stood), [{ tag: "string", value: "p" }]);
  const ran = committed(run(marked, begin, deliver("HS"), runJob("H")));
  assert.deepEqual(waits(ran), ["HT:userTask"]);
  assert.equal(committed(run(marked, begin, deliver("HS"), runJob("H"), complete("HT"))).status, "completed");
});

test("an unmarked interrupting Event Sub-Process begins at the firing, as before", () => {
  assert.deepEqual(waits(committed(run(program(handler("H", order, true, false)), begin, deliver("HS")))), ["HT:userTask"]);
});

test("a non-interrupting Event Sub-Process marked asyncBefore stands one job per firing beside its parent's work", () => {
  const marked = program(handler("H", order, false));
  assert.deepEqual(waits(committed(run(marked, begin, deliver("HS")))), ["H:job", "HS:message", "T:userTask"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver("HS"), runJob("H")))), ["HS:message", "HT:userTask", "T:userTask"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver("HS"), deliver("HS")))),
    ["H:job", "H:job", "HS:message", "T:userTask"]);
});

test("an interrupting Timer Event Sub-Process marked asyncBefore stands its job, whose run begins it", () => {
  const marked = program(handler("H", duration("PT5S"), true));
  const fired: Json = { kind: "timerFire", logicalTimeMs: 5000, occurrence: at("HS") };
  assert.deepEqual(waits(committed(run(marked, begin, fired))), ["H:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, fired, runJob("H", { logicalTimeMs: 5000 })))), ["HT:userTask"]);
});

test("a non-interrupting Timer Event Sub-Process marked asyncBefore stands its job and drops the closed Timer's reservation", () => {
  const marked = program(handler("H", duration("PT5S"), false));
  const fired: Json = { kind: "timerFire", logicalTimeMs: 5000, occurrence: at("HS") };
  const stood = committed(run(marked, begin, fired));
  assert.deepEqual(waits(stood), ["H:job", "T:userTask"]);
  assert.deepEqual(reservations(stood), ["H:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, fired, runJob("H", { logicalTimeMs: 5000 })))), ["HT:userTask", "T:userTask"]);
});

test("a second interrupting Event Sub-Process withdraws the first one's waiting job", () => {
  const both = program(handler("H", order, false), handler("K", message({ messageRef: "N", name: text("N") }), true, false));
  assert.deepEqual(waits(committed(run(both, begin, deliver("HS"), deliver("KS", "N")))), ["KT:userTask"]);
});

test("an Event Sub-Process and its start both marked asyncBefore stand two jobs, one after the other", () => {
  const marked = program(handler("H", order, true, true, true));
  assert.deepEqual(waits(committed(run(marked, begin, deliver("HS")))), ["H:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver("HS"), runJob("H")))), ["HS:job"]);
  assert.deepEqual(waits(committed(run(marked, begin, deliver("HS"), runJob("H"), runJob("HS")))), ["HT:userTask"]);
});

test("an Event Sub-Process that stands its asyncBefore publishes its job definition", () => {
  const definitions = (program: Program): unknown => (definitionCapabilities(program) as unknown as Json)["jobDefinitions"];
  assert.deepEqual(definitions(program(handler("H", order, true))), [{ elementId: "H", subject: "element", kind: "asyncBefore" }]);
  assert.deepEqual(definitions(program(handler("H", order, true, false))), []);
});
