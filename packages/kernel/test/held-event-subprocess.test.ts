/**
 * R-24: an Event Sub-Process whose InputSet is unavailable at its trigger waits in Ready, held, like an Activity (BPMN
 * 2.0.2 §10.4.2), and a write of its input's source releases it. An interrupting one interrupts at its trigger, so the
 * held state is the cleared one (§13.5.4); the start's values are kept with the hold and written once the release enters
 * it, and the start Event's reservation is cancelled with the hold, so the release begins a fresh one. Each run goes
 * through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Occurrence, Outcome, Program, State } from "@bpmn-lean/kernel";

import { decodeProgram, hostViewJson, stimulusFromJson, step, valuesOf, variablesOf } from "./lean-paired.ts";
import {
  activity, boundary, base, end, flow, gateway, mapping, message, scope, start, subscription, text, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const instance = "I";
const str = (value: string): Json => ({ kind: "string", value });
/** A string as the state holds it. */
const stored = (value: string): Json => ({ tag: "string", value });
const at = (elementId: string, activation = 1): Json => ({ processInstanceId: instance, elementId, activation });
const key = (elementId: string, activation = 1): Json => ({ ...at(elementId, activation), role: "element" });
const reads = (name: string): Json[] => [mapping(`in_${name}`, variable(name), "dataAssociation")];
const named = (name: string): Json => message({ messageRef: name, name: text(name) });

/**
 * The Event Sub-Process `id` under `parent`, started by the Message `trigger` whose start writes `outputs`, and whose
 * input reads `missing` unless `reads` is false.
 */
function handler(id: string, trigger: string, interrupting: boolean, parent: string | null, outputs: Json[] = [], reading = true): Json[] {
  const kind = { eventSubProcess: { start: subscription(named(trigger), outputs), interrupting } };
  return [
    scope(id, kind, {}, { inputs: reading ? reads("missing") : [] }, parent),
    start(`${id}S`, named(trigger), outputs, id), activity(`${id}T`, userWork(), {}, id), end(`${id}E`, "none", id),
  ];
}
const handlerFlows = (id: string): Json[] => [flow(`${id}1`, `${id}S`, `${id}T`), flow(`${id}2`, `${id}T`, `${id}E`)];

/**
 * `S -> P`, a Parallel fork whose `p1` enters the Sub-Process `R` (`RS -> RT -> RE`) and whose `p2` enters the User Task
 * `W`, the writer, which stays outside every interruption inside `R`; `extra` adds elements and flows.
 */
function region(extra: Json[], extraFlows: Json[], boundaries: Json[] = []): Program {
  const decoded = decodeProgram(wired(withOptions({
    ...base(),
    elements: [start("S"), gateway("P", "parallel"), scope("R", "embedded", {}, { boundaries }), start("RS", null, [], "R"),
      activity("RT", userWork(), {}, "R"), end("RE", "none", "R"), activity("W", userWork()), end("E1"), end("E2"), ...extra],
    flows: [flow("f", "S", "P"), flow("p1", "P", "R"), flow("p2", "P", "W"), flow("r1", "RS", "RT"), flow("r2", "RT", "RE"),
      flow("h", "R", "E1"), flow("w", "W", "E2"), ...extraFlows],
  }, { undeclaredWrite: "atInstanceRoot" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const begin: Json = { kind: "start", instanceId: instance, variables: [] };
/** Deliver the Message `trigger` to the subscription of `element`, carrying `payload` when one is given. */
const deliver = (element: string, trigger: string, payload: Json | null = null): Json => ({
  kind: "deliver", occurrence: at(element), trigger: { kind: "message", channel: { kind: "directMessage", messageId: trigger } },
  ...(payload === null ? {} : { payload }),
});
/** Set `values` through the open User Task `element`, written outward to the instance root. */
const write = (element: string, values: [string, Json][]): Json => ({
  kind: "command", occurrence: at(element), action: { kind: "setVariables", values: values.map(([name, value]) => ({ name, value })) },
});

function stepped(program: Program, state: State | null, raw: Json, index: number): Outcome {
  const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(program, state, input.value[1]);
}

/** The committed states of `inputs` after the instance's start, in order. */
function run(program: Program, ...inputs: Json[]): State[] {
  const states: State[] = [];
  for (const [index, raw] of [begin, ...inputs].entries()) {
    const outcome = stepped(program, states.at(-1) ?? null, raw, index);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    states.push(outcome.value);
  }
  return states;
}

const journal = (program: Program, state: State): Json[] => (hostViewJson(program, state) as { journal: Json[] }).journal;
const activated = (program: Program, state: State): Json[] =>
  journal(program, state).flatMap((transition) => (transition.activated as Json[] | undefined) ?? []);
const open = (state: State): string[] => valuesOf(state.openItems).map((item) => item.element).sort();
const held = (state: State): string[] => valuesOf(state.slots.held).map((entry) => entry.occurrence as string).sort();
const occurrences = (state: State): Occurrence[] => [...valuesOf(state.occurrences)];
const elements = (state: State): string[] => occurrences(state).map((occurrence) => occurrence.element).sort();
/** The occurrences in the scope occurrence `R` entered, by element. */
const insideR = (state: State): string[] => {
  const entered = valuesOf(state.scopes).find((scope) => scope.element === "R");
  return entered === undefined ? [] : occurrences(state).filter((occurrence) => occurrence.scope === entered.id).map((o) => o.element).sort();
};
/** The value bound to `name` in any scope occurrence, with the element that owns that scope occurrence. */
const bound = (state: State, name: string): [string | null, Json][] => {
  const owners = new Map(valuesOf(state.scopes).map((scope) => [scope.id, scope.element]));
  return variablesOf(state.variables).flatMap(([scope, bindings]) =>
    bindings.filter(([binding]) => binding === name).map(([, value]) => [owners.get(scope) ?? null, value as Json] as [string | null, Json]));
};

test("a non-interrupting Event Sub-Process whose input is unavailable at its trigger is held, and a write of its source releases it", () => {
  const program = region(handler("K", "M", false, "R"), handlerFlows("K"));
  const [, triggered, released] = run(program, deliver("KS", "M"), write("W", [["missing", str("here")]]));
  assert.deepEqual(open(triggered!), ["KS", "RT", "W"]);
  assert.equal(held(triggered!).length, 1);
  assert.ok(elements(triggered!).includes("K"));
  assert.deepEqual(activated(program, triggered!), []);
  assert.deepEqual(open(released!), ["KS", "KT", "RT", "W"]);
  assert.deepEqual(held(released!), []);
  assert.deepEqual(activated(program, released!), [key("K")]);
});

test("an interrupting Event Sub-Process interrupts at its trigger, waits held in the cleared scope, and its release enters it", () => {
  const program = region(handler("K", "M", true, "R"), handlerFlows("K"));
  const [, triggered, released] = run(program, deliver("KS", "M"), write("W", [["missing", str("here")]]));
  assert.deepEqual(open(triggered!), ["W"]);
  assert.equal(held(triggered!).length, 1);
  assert.deepEqual(insideR(triggered!), ["K"]);
  assert.deepEqual(activated(program, triggered!), []);
  assert.deepEqual(open(released!), ["KT", "W"]);
  assert.deepEqual(held(released!), []);
  assert.deepEqual(insideR(released!), ["K"]);
  assert.deepEqual(activated(program, released!), [key("K")]);
});

test("R-24's separating witness: a start whose values write the Event Sub-Process's own missing input does not release it", () => {
  // The start's Data Output Association writes the Message's payload to `missing`. V2 keeps the start's values with the
  // hold and writes them once the release enters the Event Sub-Process; writing them outward at the trigger (V3) would
  // make the input available and enter it at once, with `in_missing` the start's value.
  const program = region(handler("K", "M", false, "R", [mapping("missing", variable("payload"), "dataAssociation")]), handlerFlows("K"));
  const [, triggered, released] = run(program, deliver("KS", "M", str("start")), write("W", [["missing", str("outside")]]));
  assert.equal(held(triggered!).length, 1);
  assert.deepEqual(bound(triggered!, "missing"), []);
  assert.deepEqual(activated(program, triggered!), []);
  assert.deepEqual(activated(program, released!), [key("K")]);
  assert.deepEqual(bound(released!, "in_missing"), [["K", stored("outside")]]);
  assert.deepEqual(bound(released!, "missing"), [[null, stored("start")]]);
});

test("an interrupting Event Sub-Process of an enclosing scope drops a held Event Sub-Process with the scope it clears", () => {
  const program = region([...handler("K", "M", true, "R"), ...handler("O", "N", true, null, [], false)], [...handlerFlows("K"), ...handlerFlows("O")]);
  const [, triggered, outer] = run(program, deliver("KS", "M"), deliver("OS", "N"));
  assert.equal(held(triggered!).length, 1);
  assert.deepEqual(held(outer!), []);
  assert.ok(!elements(outer!).includes("K"));
  assert.deepEqual(open(outer!), ["OT"]);
  assert.deepEqual(activated(program, outer!), []);
});

test("the reservation an interrupting firing named is cancelled with the hold, unpublished, and the release begins a fresh start", () => {
  const program = region(handler("K", "M", true, "R"), handlerFlows("K"));
  const [, triggered, released] = run(program, deliver("KS", "M"), write("W", [["missing", str("here")]]));
  assert.deepEqual(elements(triggered!).filter((element) => element.startsWith("K")), ["K"]);
  assert.deepEqual(journal(program, triggered!).flatMap((transition) => JSON.stringify(transition).includes("KS") ? [transition] : []), []);
  const fresh = occurrences(released!).filter((occurrence) => occurrence.element === "KT");
  assert.equal(fresh.length, 1);
  assert.ok(JSON.stringify(journal(program, released!)).includes(JSON.stringify(at("KS", 2)).slice(1, -1)));
});

test("while an interrupting Event Sub-Process is held, no other Event Sub-Process or boundary of its scope can fire, so its release clears nothing", () => {
  // The release enters `K` again through `enterSubProcess`, whose interrupting arm clears `R` once more. That clear is a
  // no-op only if nothing besides `K` stands in `R` at the release: the trigger cleared `R`, withdrew its other Event
  // Sub-Process's start and `R`'s own boundary, and nothing that remains can begin anything inside it.
  const program = region([...handler("K", "M", true, "R"), ...handler("K2", "M2", false, "R")], [...handlerFlows("K"), ...handlerFlows("K2")],
    [boundary("B", named("M3"))]);
  const [, triggered] = run(program, deliver("KS", "M"));
  assert.deepEqual(open(triggered!), ["W"]);
  assert.deepEqual(insideR(triggered!), ["K"]);
  for (const [index, raw] of [deliver("K2S", "M2"), deliver("B", "M3")].entries()) {
    const refused = stepped(program, triggered!, raw, 10 + index);
    assert.deepEqual(JSON.parse(JSON.stringify(refused)), { ok: false, failure: { tag: "rejected", code: "unknown-message-subscription" } });
  }
  const released = stepped(program, triggered!, write("W", [["missing", str("here")]]), 20);
  assert.ok(released.ok, JSON.stringify(released));
  assert.deepEqual(insideR(released.value), ["K"]);
  assert.deepEqual(valuesOf(released.value.interrupted), valuesOf(triggered!.interrupted));
  assert.equal(released.value.handledError, triggered!.handledError);
  // The trigger's clearing published `RT` cancelled; the release's ends only its fresh start.
  const ended = journal(program, released.value).flatMap((transition) => transition.ended as Json[]);
  assert.deepEqual(ended, [{ occurrence: key("KS", 2), terminal: "completed" }]);
  assert.deepEqual(activated(program, released.value), [key("K")]);
});
