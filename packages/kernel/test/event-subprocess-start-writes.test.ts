/**
 * An Event Sub-Process start writes its values outward from the new occurrence, never as its locals (#150): a mapped
 * Data Output lands in the item it targets (BPMN 2.0.2 §10.4.2), a delivered variable at its nearest owner, as CIB's
 * `setVariables` on the parent's execution does (CIB-EXT-0025, CIB-EXT-0043), and the root otherwise under
 * `undeclaredWrite = atInstanceRoot`. The write runs in the Event Sub-Process's begin, after an interrupting clear and
 * the entry, before what the entry queued ([subscriptions](../../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md)).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, end, eventSubProcess, flow, juel, literalValue, mapping, message, qName, replace, scope, signal, start, subscription, text,
  throwing, userWork, variable, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const str = (value: string): Json => ({ kind: "string", value });
const delivering = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot" };

function admitted(json: Json, options: Json): Program {
  const decoded = decodeProgram(wired(withOptions(json, options)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function run(program: Program, raws: readonly Json[]): Outcome {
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

/** The value each frame binds to `name`, by the element of the scope occurrence holding it (`root` for the process). */
function bindings(state: State, name: string): Record<string, unknown> {
  return Object.fromEntries(variablesOf(state.variables).flatMap(([scope, entries]) => {
    const value = entries.find(([key]) => key === name)?.[1];
    const element = valuesOf(state.scopes).find((entry) => entry.id === scope)?.element ?? "root";
    return value === undefined ? [] : [[element, value]];
  }));
}

const at = (element: string): Json => ({ processInstanceId: "I", elementId: element, activation: 1 });
const begin: Json = { kind: "start", instanceId: "I", variables: [] };
const complete = (element: string): Json => ({ kind: "command", occurrence: at(element), action: { kind: "completeUserTask", values: [] } });
const reply = message({ messageRef: "M", name: text("M") });
const deliver = (over: Json): Json =>
  ({ kind: "deliver", occurrence: at("HS"), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, ...over });
const note = [{ name: "note", value: str("delivered") }];

/** The non-interrupting Event Sub-Process `H` on `trigger` in `parent`, whose start `HS` (with `outputs`) ends at once. */
const handler = (trigger: Json, parent: string | null, outputs: Json[] = []): Json[] => [
  scope("H", { eventSubProcess: { start: subscription(trigger, outputs), interrupting: false } }, {}, {}, parent),
  start("HS", trigger, outputs, "H"), end("HE", "none", "H"),
];

/** `S → R → E`, `R` a Sub-Process with `over` and the envelope `env`, running `RS → W → RE` beside the handler `H`. */
const region = (env: Json, over: Json, outputs: Json[], options: Json): Program => admitted(withFlows(
  append(replace(base(), "T", scope("R", "embedded", over, env)), start("RS", null, [], "R"), activity("W", userWork(), {}, "R"),
    end("RE", "none", "R"), ...handler(reply, "R", outputs)),
  flow("f1", "S", "R"), flow("f2", "R", "E"), flow("r1", "RS", "W"), flow("r2", "W", "RE"), flow("h1", "HS", "HE")), options);

test("a delivered variable at a process-level start lands at the root and outlives its Event Sub-Process", () => {
  const program = admitted(withFlows(append(replace(base(), "T", activity("T", userWork())), ...handler(reply, null)),
    flow("h1", "HS", "HE")), delivering);
  const state = committed(run(program, [begin, deliver({ variables: note })]));
  assert.deepEqual(valuesOf(state.scopes).filter((entry) => entry.element === "H"), [], "the Event Sub-Process has completed");
  assert.deepEqual(bindings(state, "note"), { root: { tag: "string", value: "delivered" } });
});

test("a delivered variable inside a Sub-Process overwrites the Sub-Process's local of its name", () => {
  const program = region({ inputs: [mapping("note", literalValue(str("local")))] }, {}, [], delivering);
  const state = committed(run(program, [begin, deliver({ variables: note })]));
  assert.deepEqual(bindings(state, "note"), { R: { tag: "string", value: "delivered" } });
});

test("a Signal's variables at a process-level start land at the root", () => {
  // `S → T → M → E`: completing the User Task `T` reaches the Signal throw `M`, which carries `note` to `H`'s start.
  const thrown: Json = {
    signal: {
      payload: {
        signalRef: qName("Sig"), name: text("S"), payload: [{ copy: { mapping: mapping("note", literalValue(str("delivered"))) } }],
        businessKey: null, asynchronous: false,
      },
    },
  };
  const shaped = append(replace(base(), "T", activity("T", userWork())), throwing("M", thrown), ...handler(signal(), null));
  const program = admitted(withFlows({ ...shaped, flows: [flow("f1", "S", "T")] }, flow("t1", "T", "M"), flow("t2", "M", "E"),
    flow("h1", "HS", "HE")), { signalPayload: "variables", evaluator: "juel", undeclaredWrite: "atInstanceRoot" });
  const state = committed(run(program, [begin, complete("T")]));
  assert.deepEqual(bindings(state, "note"), { root: { tag: "string", value: "delivered" } });
});

test("a start's Data Output to a Property of its parent lands in the Property's owner", () => {
  const program = region({}, { items: ["P"] }, [mapping("P", variable("Out"), "dataAssociation")], {});
  const state = committed(run(program, [begin, deliver({ payload: str("p") })]));
  assert.deepEqual(bindings(state, "P"), { R: { tag: "string", value: "p" } });
});

test("a handler that an interrupting sibling removes before its first wait refuses the input", () => {
  // Guards `Step.gone`'s contract that a write is queued no later than its scope occurrence's removal: the start's
  // writes run in its begin, so the removal fails that queued begin as `stale` first.
  const thrown: Json = {
    signal: {
      payload: {
        signalRef: qName("Sig"), name: text("S"), payload: [{ copy: { mapping: mapping("note", literalValue(str("x"))) } }],
        businessKey: null, asynchronous: false,
      },
    },
  };
  // `S → T → M → E` beside the Signal Event Sub-Processes `HN`, non-interrupting and declared first, and `HI`.
  const shaped = append(replace(base(), "T", activity("T", userWork())), throwing("M", thrown),
    scope("HN", eventSubProcess(signal(), false)), start("SN", signal(), [], "HN"), activity("WN", userWork(), {}, "HN"), end("EN", "none", "HN"),
    scope("HI", eventSubProcess(signal(), true)), start("SI", signal(), [], "HI"), activity("WI", userWork(), {}, "HI"), end("EI", "none", "HI"));
  const program = admitted(withFlows({ ...shaped, flows: [flow("f1", "S", "T")] }, flow("t1", "T", "M"), flow("t2", "M", "E"),
    flow("n1", "SN", "WN"), flow("n2", "WN", "EN"), flow("i1", "SI", "WI"), flow("i2", "WI", "EI")), {
    signalPayload: "variables", evaluator: "juel", undeclaredWrite: "atInstanceRoot", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
    branchSchedule: "declarationDepthFirst",
  });
  assert.deepEqual(run(program, [begin, complete("T")]), { ok: false, failure: { tag: "unsupported", code: "interrupted-before-wait" } });
});

test("a delivered variable fires a nested non-interrupting Conditional start reading it once under `eachWrite`", () => {
  // `H`, non-interrupting on the Message `M`, waits in `HU`; inside it `N`, non-interrupting on `${note}`, waits in `NU`.
  // `H`'s begin writes `note` and offers it to the items already open before it opens `NS`, whose first evaluation sees
  // it: the guard is that no later offer of that write fires `NS` a second time.
  const nested = { condition: { payload: { condition: juel({ identifier: { name: "note" } }), variableName: "note", variableEvents: [] } } };
  const shaped = append(replace(base(), "T", activity("T", userWork())),
    scope("H", eventSubProcess(reply, false)), start("HS", reply, [], "H"), activity("HU", userWork(), {}, "H"), end("HE", "none", "H"),
    scope("N", eventSubProcess(nested, false), {}, {}, "H"), start("NS", nested, [], "N"), activity("NU", userWork(), {}, "N"),
    end("NE", "none", "N"));
  const program = admitted(withFlows(shaped, flow("h1", "HS", "HU"), flow("h2", "HU", "HE"), flow("n1", "NS", "NU"), flow("n2", "NU", "NE")),
    { ...delivering, evaluator: "juel", conditionalRetrigger: "eachWrite", branchSchedule: "declarationDepthFirst" });
  const state = committed(run(program, [begin, deliver({ variables: [{ name: "note", value: { kind: "boolean", value: true } }] })]));
  assert.deepEqual(valuesOf(state.occurrences).filter((occurrence) => occurrence.element === "NU").length, 1);
});

test("a delivered variable whose firing removes the Sub-Process around its Event Sub-Process suppresses that begin's behaviour", () => {
  // `R`, with the interrupting Conditional boundary `Ready` (`${hit}`) to `XE`, holds the non-interrupting `H` on `M`.
  // `H`'s begin offers the delivered `hit` before it opens its own items (stage 4a), `Ready` fires, and its interruption
  // of `R` stops `H` before its start Event begins, as CIB runs no behaviour of an execution its dispatch cancelled
  // (`PvmExecutionImpl.java:2093-2111`). Only the journal shows it: the start Event's token would be removed anyway.
  const hit = { condition: { payload: { condition: juel({ identifier: { name: "hit" } }), variableName: null, variableEvents: [] } } };
  const shaped = append(replace(base(), "T", scope("R", "embedded", {}, { boundaries: [boundary("Ready", hit, { outgoing: ["b1"] })] })),
    start("RS", null, [], "R"), activity("W", userWork(), {}, "R"), end("RE", "none", "R"), end("XE"),
    scope("H", eventSubProcess(reply, false), {}, {}, "R"), start("HS", reply, [], "H"), activity("HU", userWork(), {}, "H"),
    end("HE", "none", "H"));
  const program = admitted(withFlows(shaped, flow("f1", "S", "R"), flow("f2", "R", "E"), flow("r1", "RS", "W"), flow("r2", "W", "RE"),
    flow("h1", "HS", "HU"), flow("h2", "HU", "HE"), flow("b1", "Ready", "XE")), { ...delivering, evaluator: "juel" });
  const started = (state: State, element: string): boolean => state.journal.some((entry) =>
    entry.started.some((fact) => fact.occurrence.element === element));
  const quiet = committed(run(program, [{ ...begin, variables: [{ name: "hit", value: { kind: "boolean", value: false } }] },
    deliver({ variables: [{ name: "hit", value: { kind: "boolean", value: false } }] })]));
  assert.deepEqual([started(quiet, "HS"), started(quiet, "XE")], [true, false]);
  const fired = committed(run(program, [{ ...begin, variables: [{ name: "hit", value: { kind: "boolean", value: false } }] },
    deliver({ variables: [{ name: "hit", value: { kind: "boolean", value: true } }] })]));
  assert.deepEqual([started(fired, "H"), started(fired, "HS"), started(fired, "XE")], [true, false, true]);
});
