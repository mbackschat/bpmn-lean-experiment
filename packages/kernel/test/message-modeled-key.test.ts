/**
 * The modelled correlation key of a Message catch (`messageCorrelation = modeledKey`, PC-MESSAGE-08). A step that would
 * leave a wait open whose key is unbound, empty or no String is refused whole (`usableKeys` in `step/commit.ts`), whether
 * it opens the wait or takes the key of one that stands, except of a wait that was unusable before it. A delivery
 * evaluates the key again when it is matched, and one that finds such a wait all the same is `unsupported` and leaves it
 * open, never a mismatch or a semantic failure
 * ([population semantics](../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#restrictions)).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, fixture, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, catchEvent, channel, criterion, end, eventBased, eventSubProcess, flow, gateway, message, replace, scope, start, userWork,
  variable, wired, withEventSubProcessStart, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const keyed = (name: string): Json => message({ ...channel(), correlation: [criterion("OrderKey", variable(name))] });
const wait = (id: string, name: string): Json => catchEvent(id, keyed(name));
const variables = ["orderId", "other", "first", "second"];

/** `Start -> T -> End`, `T` a catch of `M` on Operation `O` of Interface `I` keyed by the variable `name`. */
const single = (name: string): Json => wired({ ...replace(base(), "T", wait("T", name)), variables });

/** Two waits at once: a Parallel split to `A`, keyed by `one`, and `B`, keyed by `two`, beside the User Task `U`. */
const double = (one: string, two: string): Json => wired({
  ...base(), variables,
  elements: [start("S"), gateway("G", "parallel"), wait("A", one), wait("B", two), activity("U", userWork()), end("E1"), end("E2"), end("E3")],
  flows: [flow("f1", "S", "G"), flow("g1", "G", "A"), flow("g2", "G", "B"), flow("g3", "G", "U"), flow("h1", "A", "E1"), flow("h2", "B", "E2"), flow("h3", "U", "E3")],
});

function admitted(json: Json): Program {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function run(program: Program, state: State | null, raw: Json): Outcome {
  const input = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(program, state, input.value[1]);
}

const string = (value: string): Json => ({ kind: "string", value });
/** `values` as a name-value list, in the name order the codec requires. */
const bind = (values: Record<string, Json>): Json[] =>
  Object.entries(values).sort(([left], [right]) => (left < right ? -1 : 1)).map(([name, value]) => ({ name, value }));
const begin = (values: Record<string, Json>): Json => ({ kind: "start", instanceId: "I", variables: bind(values) });
const set = (values: Record<string, Json>): Json =>
  ({ kind: "command", processInstanceId: "I", action: { kind: "setVariables", values: bind(values) } });
const unset = (...names: string[]): Json => ({ kind: "command", processInstanceId: "I", action: { kind: "removeVariables", names } });
const refused = (code: string): Outcome => ({ ok: false, failure: { tag: "unsupported", code } }) as Outcome;
const key = (value: string): Json => ({ target: { kind: "processVariable", name: "OrderKey" }, expected: string(value) });
const deliver = (elementId: string, correlation: Json[]): Json => ({
  kind: "deliver", occurrence: { processInstanceId: "I", elementId, activation: 1 },
  trigger: { kind: "message", channel: { kind: "operationMessage", messageId: "M", interfaceId: "I", interfaceOperationId: "O" } },
  correlation,
});

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const program = admitted(single("orderId"));
/** Each value no key may have, `null` for none, with the code it refuses under. */
const outside = [[null, "correlation-key-unbound"], [string(""), "correlation-key-empty"], [{ kind: "integer", value: 7 }, "correlation-key-type"]] as const;

test("a start that would open a wait without a usable key is refused as a whole, whatever is wrong with the key", () => {
  for (const [value, code] of outside) assert.deepEqual(run(program, null, begin(value === null ? {} : { orderId: value })), refused(code));
  assert.deepEqual(valuesOf(committed(run(program, null, begin({ orderId: string("o-7") }))).openItems).map((item) => item.element), ["T"]);
});

test("an arm of an Event-Based Gateway is held to its key as a catch is", () => {
  const forked = admitted(wired({
    ...base(), variables,
    elements: [start("S"), gateway("G", eventBased()), wait("A", "orderId"), wait("B", "other"), end("E1"), end("E2")],
    flows: [flow("f1", "S", "G"), flow("g1", "G", "A"), flow("g2", "G", "B"), flow("h1", "A", "E1"), flow("h2", "B", "E2")],
  }));
  assert.deepEqual(run(forked, null, begin({ orderId: string("o-7") })), refused("correlation-key-unbound"));
  committed(run(forked, null, begin({ orderId: string("o-7"), other: string("x") })));
});

test("a key on a boundary or an Event Sub-Process start, which admission refuses, is held to its value all the same", () => {
  const work = (boundaries: Json[]): Json => activity("T", userWork(), { boundaries });
  const shapes = [
    { ...base(), elements: [start("S"), work([boundary("B", keyed("orderId"), { outgoing: ["f3"] })]), end("E"), end("E2")],
      flows: [flow("f1", "S", "T"), flow("f2", "T", "E"), flow("f3", "B", "E2")] },
    withEventSubProcessStart({ ...base(), elements: [start("S"), work([]), end("E"), scope("H", eventSubProcess(keyed("orderId"), false), {}, { incoming: [], outgoing: [] })] }, "H"),
  ];
  for (const [at, shape] of shapes.entries()) {
    const decoded = decodeProgram(wired({ ...shape, variables }));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.equal(admit(decoded.value), "message.correlation", `shape ${String(at)}`);
    for (const [value, code] of outside) assert.deepEqual(run(decoded.value, null, begin(value === null ? {} : { orderId: value })), refused(code));
    const state = committed(run(decoded.value, null, begin({ orderId: string("o-7") })));
    assert.deepEqual(run(decoded.value, state, unset("orderId")), refused("correlation-key-unbound"));
  }
});

test("a step that takes the key of a standing wait is refused and one that gives it another usable key is not", () => {
  const state = committed(run(program, null, begin({ orderId: string("o-7") })));
  assert.deepEqual(run(program, state, set({ orderId: string("") })), refused("correlation-key-empty"));
  assert.deepEqual(run(program, state, set({ orderId: { kind: "integer", value: 7 } })), refused("correlation-key-type"));
  assert.deepEqual(run(program, state, unset("orderId")), refused("correlation-key-unbound"));
  const rekeyed = committed(run(program, state, set({ orderId: string("o-8") })));
  assert.deepEqual(run(program, rekeyed, deliver("T", [key("o-7")])), { ok: false, failure: { tag: "rejected", code: "message-correlation-mismatch" } });
  committed(run(program, rekeyed, deliver("T", [key("o-8")])));
});

test("of two waits a step leaves without a usable key it reports the least code, whichever of them stands first", () => {
  const values = { orderId: string(""), other: { kind: "integer", value: 7 } };
  assert.deepEqual(run(admitted(double("orderId", "other")), null, begin(values)), refused("correlation-key-empty"));
  assert.deepEqual(run(admitted(double("other", "orderId")), null, begin(values)), refused("correlation-key-empty"));
});

test("a number another branch assigns within the same step is there when the step commits, in either order of the branches", () => {
  for (const waitFirst of [true, false]) {
    const branches = [flow("g1", "G", "T"), flow("g2", "G", "W")];
    const [assigning, inside] = writer("W", "orderId", "o-7");
    const parallel = admitted(wired({
      ...base(), variables,
      elements: [start("S"), gateway("G", "parallel"), wait("T", "orderId"), ...assigning, end("E1"), end("E2")],
      flows: [flow("f1", "S", "G"), ...(waitFirst ? branches : branches.reverse()), flow("h1", "T", "E1"), flow("h2", "W", "E2"), ...inside],
    }));
    const state = committed(run(parallel, null, begin({})));
    committed(run(parallel, state, deliver("T", [key("o-7")])));
  }
});

// No step of a program leaves a wait open without a usable key. The states below are made under a program whose waits
// read `first` and `second`, and read under one whose waits read other names.

/** What `stimulus` answers on an instance started with `values` under `made` and read under `read`: what it left open, or its refusal. */
function readUnder(made: Json, read: Json, values: Record<string, Json>, stimulus: Json): unknown {
  const answer = fixture("step", [made, read], {
    stimuli: [{ commandId: "start", ...begin({ first: string("f"), second: string("s"), ...values }) }], stimulus: { commandId: "c", ...stimulus },
  }) as Json;
  return answer.open ?? answer;
}
const unsupported = (code: string): Json => ({ outcome: "unsupported", code });

test("a wait that was unusable before a step refuses neither the step that cures it nor one that leaves it so", () => {
  for (const [value] of outside) {
    const values = value === null ? {} : { orderId: value };
    assert.deepEqual(readUnder(single("first"), single("orderId"), values, set({ other: string("x") })), ["T"], "a step that has nothing to do with the key");
    assert.deepEqual(readUnder(single("first"), single("orderId"), values, set({ orderId: string("") })), ["T"], "from one unusable key to another");
    assert.deepEqual(readUnder(single("first"), single("orderId"), values, set({ orderId: string("o-7") })), ["T"], "the cure");
  }
});

test("beside a wait that was unusable before, a step is refused for the wait it takes the key of and for no other", () => {
  const made = double("first", "second");
  const read = double("orderId", "other");
  const values = { other: string("x") };
  assert.deepEqual(readUnder(made, read, values, set({ first: string("y") })), ["A", "B", "U"]);
  assert.deepEqual(readUnder(made, read, values, set({ other: string("") })), unsupported("correlation-key-empty"));
  assert.deepEqual(readUnder(made, read, values, unset("other")), unsupported("correlation-key-unbound"));
  assert.deepEqual(readUnder(made, read, values, deliver("B", [key("x")])), ["A", "U"], "the usable wait takes its Message");
});

test("a delivery to a wait whose key is outside the key domain is refused as unsupported, whatever number of criteria it carries", () => {
  for (const [value, code] of outside) {
    const answer = (correlation: Json[]): unknown => readUnder(single("first"), single("orderId"), value === null ? {} : { orderId: value }, deliver("T", correlation));
    assert.deepEqual(answer([key("o-7")]), unsupported(code));
    assert.deepEqual(answer([]), unsupported(code));
    assert.deepEqual(answer([key("o-7"), { target: { kind: "processVariable", name: "Other" }, expected: string("x") }]), unsupported(code));
  }
});

test("a bound key fires the catch on an equal value and rejects another", () => {
  const state = committed(run(program, null, begin({ orderId: string("o-7") })));
  assert.deepEqual(run(program, state, deliver("T", [key("o-8")])), { ok: false, failure: { tag: "rejected", code: "message-correlation-mismatch" } });
  const fired = committed(run(program, state, deliver("T", [key("o-7")])));
  assert.ok(!valuesOf(fired.openItems).some((item) => item.element === "T"));
});
