/**
 * The portable value domain at ingress (PC-DATA-03; docs/kernel/semantics/DATA-SEMANTICS-SPEC.md#values): every value an
 * input carries, at Start, at a User Task completion, in a variable update and in an effect result, is checked against
 * the domain's bounds before the input's transition, and one outside it rejects the whole input with the state
 * unchanged (`value-outside-domain`), never truncated or partly written. The bounds are project policy, not CIB limits
 * (the portable-values contract's "Finite limits"): at most four container levels counting the root container, 32
 * members per container, 256 value nodes and 16,384 canonical JSON bytes per root value, Strings and Map keys of at most
 * 1,024 UTF-8 bytes, Integers in `-(2^53-1)..2^53-1` and canonical Decimals; each is accepted at its limit and refused one over
 * it. Map keys in strictly increasing order are the wire's: the codecs refuse any other order as `codec.bindingOrder`
 * (#152, `codec-refusals.test.ts`), so no input reaches the kernel's domain check with one. The legacy `stringList` is admitted only as a whole variable value.
 *
 * `S → T → E`, `T` a User Task, a Service Task or a Message catch Event.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Outcome, State } from "@bpmn-lean/kernel";

import { activity, base, catchEvent, mapping, message, replace, serviceWork, start, task, userWork, variable, withOptions, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const outside = { ok: false, failure: { tag: "rejected", code: "value-outside-domain" } };

const int = (value: number): Json => ({ kind: "integer", value });
const str = (value: string): Json => ({ kind: "string", value });
const list = (...items: Json[]): Json => ({ kind: "list", value: items });
const map = (...entries: [string, Json][]): Json => ({ kind: "map", value: entries.map(([name, value]) => ({ name, value })) });
const decimal = (coefficient: string, scale: number): Json => ({ kind: "decimal", coefficient, scale });

/** `depth` nested Lists around one Integer: the root container counts as one level. */
const nested = (depth: number): Json => (depth === 0 ? int(1) : list(nested(depth - 1)));

/** One Map of Lists of Integers with exactly `nodes` value nodes, the root included, no container above 32 members. */
function withNodes(nodes: number): Json {
  const leaves = nodes - 1 - 8;
  const sizes = Array.from({ length: 8 }, (_, index) => Math.floor(leaves / 8) + (index < leaves % 8 ? 1 : 0));
  return map(...sizes.map((size, index): [string, Json] => [`k${index}`, list(...Array.from({ length: size }, () => int(1)))]));
}

/** One Map of Strings whose canonical JSON (`kind` before `value`, entries `name` before `value`) takes exactly `bytes`. */
function withBytes(bytes: number): Json {
  const entries: [string, Json][] = Array.from({ length: 15 }, (_, index) => [`k${String(index).padStart(2, "0")}`, str("x".repeat(1024))]);
  const without = JSON.stringify(map(...entries, ["k15", str("")])).length;
  const value = map(...entries, ["k15", str("x".repeat(bytes - without))]);
  assert.equal(JSON.stringify(value).length, bytes);
  return value;
}

/**
 * `withBytes` with `["k15", integer]` before the padding String: the canonical JSON counts an Integer's `carrier` only
 * when the wire writes it, never for the unknown class it omits (`Kernel.valueBytes`).
 */
function withIntegerAndBytes(integer: Json, bytes: number): Json {
  const entries: [string, Json][] = Array.from({ length: 15 }, (_, index) => [`k${String(index).padStart(2, "0")}`, str("x".repeat(1024))]);
  const without = JSON.stringify(map(...entries, ["k15", integer], ["k16", str("")])).length;
  const value = map(...entries, ["k15", integer], ["k16", str("x".repeat(bytes - without))]);
  assert.equal(JSON.stringify(value).length, bytes);
  return value;
}

const userTask = (): Json => wired(withOptions(task(activity("T", userWork()))(base()), {
  submission: "installsVariables", undeclaredWrite: "atInstanceRoot",
}));
const serviceTask = (): Json => wired(withOptions(task(activity("T", serviceWork(), { outputs: [mapping("result", variable("r"))] }))(base()), {
  undeclaredWrite: "atInstanceRoot",
}));

const at = { processInstanceId: "I", elementId: "T", activation: 1 };
const startWith = (value: Json): Json => ({ kind: "start", instanceId: "I", variables: [{ name: "payload", value }] });
const completeWith = (...values: [string, Json][]): Json =>
  ({ kind: "command", occurrence: at, action: { kind: "completeUserTask", values: values.map(([name, value]) => ({ name, value })) } });

/** Run `stimuli` from no instance, a rejected input leaving the state as it was, and return every outcome. */
function runAll(program: Json, ...stimuli: Json[]): Outcome[] {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state: State | null = null;
  return stimuli.map((raw) => {
    const stimulus = stimulusFromJson({ commandId: "c", ...raw });
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    const outcome = step(decoded.value, state, stimulus.value[1]);
    if (outcome.ok) state = outcome.value;
    return outcome;
  });
}

/** The last outcome of `runAll`. */
const run = (program: Json, ...stimuli: Json[]): Outcome => runAll(program, ...stimuli).at(-1)!;

const committed = (outcome: Outcome): boolean => outcome.ok;

test("a Start value is accepted at each structural bound and rejected one over it, installing nothing", () => {
  for (const [name, atBound, over] of [
    ["depth", nested(4), nested(5)],
    ["nodes", withNodes(256), withNodes(257)],
    ["bytes", withBytes(16384), withBytes(16385)],
    ["bytes with an Integer of unknown class", withIntegerAndBytes(int(1), 16384), withIntegerAndBytes(int(1), 16385)],
    ["bytes with a Long", withIntegerAndBytes({ kind: "integer", value: 1, carrier: "long" }, 16384),
      withIntegerAndBytes({ kind: "integer", value: 1, carrier: "long" }, 16385)],
    ["members", list(...Array.from({ length: 32 }, () => int(1))), list(...Array.from({ length: 33 }, () => int(1)))],
  ] as const) {
    assert.ok(committed(run(userTask(), startWith(atBound))), `${name} at its bound`);
    assert.deepEqual(run(userTask(), startWith(over)), outside, `${name} over its bound`);
  }
});

test("a Start value outside a scalar domain is rejected at any depth", () => {
  for (const [name, accepted, rejected] of [
    ["String bytes", str("é".repeat(512)), str(`${"é".repeat(512)}x`)],
    ["Map key bytes", map(["k".repeat(1024), int(1)]), map(["k".repeat(1025), int(1)])],
    ["Decimal trailing zero", decimal("125", 1), decimal("1250", 2)],
    ["Decimal zero scale", decimal("0", 0), decimal("0", 1)],
    ["Decimal scale", decimal("1", 6), decimal("1", 7)],
    ["Decimal coefficient", decimal("-9223372036854775808", 0), decimal("9223372036854775808", 0)],
  ] as const) {
    assert.ok(committed(run(userTask(), startWith(list(accepted)))), `${name} accepted`);
    assert.deepEqual(run(userTask(), startWith(list(rejected))), outside, `${name} rejected`);
  }
});

test("an Integer is in the domain from −(2^53 − 1) to 2^53 − 1 at any depth, in each class's Java range, and no wire reads one beyond", () => {
  const classed = (value: number, carrier: string): Json => ({ kind: "integer", value, carrier });
  for (const accepted of [
    int(-1), int(-9007199254740991), int(9007199254740991), classed(-9007199254740991, "long"), classed(-2147483648, "integer"),
    classed(-32768, "short"),
  ]) {
    assert.ok(committed(run(userTask(), startWith(accepted))), JSON.stringify(accepted));
    assert.ok(committed(run(userTask(), startWith(list(accepted)))), JSON.stringify(accepted));
  }
  for (const refused of [int(-9007199254740992), classed(-2147483649, "integer"), classed(-32769, "short")]) {
    assert.ok(!stimulusFromJson({ commandId: "c", ...startWith(refused) }).ok, JSON.stringify(refused));
  }
});

test("a completion, a variable update, an effect result and a Message Start's payload each write a negative Integer as they carry it", () => {
  const written = (outcome: Outcome, name: string): unknown =>
    outcome.ok ? new Map(new Map(variablesOf(outcome.value.variables)).get(rootScope)).get(name) : outcome;
  const minusThree = { tag: "int", value: -3 };
  assert.deepEqual(written(run(userTask(), startWith(int(1)), completeWith(["v", int(-3)])), "v"), minusThree);
  const setVariables = { kind: "command", occurrence: at, action: { kind: "setVariables", values: [{ name: "v", value: int(-3) }] } };
  assert.deepEqual(written(run(userTask(), startWith(int(1)), setVariables), "v"), minusThree);
  const result = { kind: "effectResult", occurrence: at, outcome: { kind: "success", outputs: [{ name: "r", value: int(-3) }] } };
  assert.deepEqual(written(run(serviceTask(), startWith(int(1)), result), "result"), minusThree);
  const messageStart = wired({ ...replace(base(), "S", start("S", message(), [mapping("received", variable("payload"))])), variables: ["received"] });
  const startCarrying = { kind: "start", instanceId: "I", variables: [], trigger: { kind: "message", channel: { kind: "unspecifiedMessage" }, payload: int(-3) } };
  assert.deepEqual(written(run(messageStart, startCarrying), "received"), minusThree);
});

test("a negative Integer takes its minus sign's byte in the canonical size", () => {
  assert.ok(committed(run(userTask(), startWith(withIntegerAndBytes(int(-1), 16384)))));
  assert.deepEqual(run(userTask(), startWith(withIntegerAndBytes(int(-1), 16385))), outside);
});

test("a Start value carrying a Date is rejected at any depth until A3 admits it", () => {
  const epoch = { kind: "date", epochMs: "0" };
  assert.deepEqual(run(userTask(), startWith(epoch)), outside);
  assert.deepEqual(run(userTask(), startWith(list(epoch))), outside);
  assert.ok(committed(run(userTask(), startWith(list(decimal("1", 0))))), "the control value is accepted");
});

test("a Start value carries a Double of every kind at any depth, an infinity and a NaN included", () => {
  // 0.0, 1.0, the least subnormal, −Infinity and Java's canonical NaN as IEEE 754 binary64 bits.
  for (const bits of ["0", "4607182418800017408", "1", "18442240474082181120", "9221120237041090560"]) {
    const value = { kind: "double", bits };
    assert.ok(committed(run(userTask(), startWith(value))), bits);
    assert.ok(committed(run(userTask(), startWith(list(value)))), bits);
    assert.ok(committed(run(userTask(), startWith(withIntegerAndBytes(value, 16384)))), `${bits} at the byte bound`);
    assert.deepEqual(run(userTask(), startWith(withIntegerAndBytes(value, 16385))), outside, `${bits} over the byte bound`);
  }
});

test("an Integer keeps the Java class its input names, and one that names none is of unknown class", () => {
  const classed = (value: number, carrier: string): Json => ({ kind: "integer", value, carrier });
  const outcome = run(userTask(), startWith(list(classed(3, "long"), classed(4, "integer"), classed(5, "short"), int(6))));
  assert.ok(outcome.ok);
  const kept = (value: number, carrier: string): unknown => ({ tag: "int", value, carrier });
  // The unknown class is the absent field (`intValue`), so the host's encoded state spends no byte on it.
  assert.deepEqual(new Map(variablesOf(outcome.value.variables)).get(rootScope),
    [["payload", { tag: "list", items: [kept(3, "long"), kept(4, "integer"), kept(5, "short"), { tag: "int", value: 6 }] }]]);
});

test("a Start value carrying a typed null is rejected at any depth until Product 2's forms deliver one", () => {
  for (const value of [
    { kind: "null", type: "boolean" }, { kind: "null", type: "integer" }, { kind: "null", type: "integer", carrier: "long" },
    { kind: "null", type: "double" }, { kind: "null", type: "string" }, { kind: "null", type: "date" },
  ]) {
    assert.deepEqual(run(userTask(), startWith(value)), outside);
    assert.deepEqual(run(userTask(), startWith(list(value))), outside);
  }
  assert.ok(committed(run(userTask(), startWith(list({ kind: "null" })))), "the untyped null is accepted");
});

test("the legacy String List is admitted as a whole variable value only", () => {
  const strings: Json = { kind: "stringList", value: ["a", "b"] };
  assert.ok(committed(run(userTask(), startWith(strings))));
  assert.deepEqual(run(userTask(), startWith(list(strings))), outside);
});

test("a completion with one value over a bound is rejected whole, and the task then completes with valid values", () => {
  const valid: [string, Json] = ["accepted", map(["ok", { kind: "boolean", value: true }])];
  const [started, overflow, completed] = runAll(userTask(), startWith(map(["id", str("p-1")])),
    completeWith(valid, ["overflow", nested(5)]), completeWith(valid));
  assert.ok(committed(started!));
  assert.deepEqual(overflow, outside);
  assert.ok(completed !== undefined && completed.ok);
  assert.deepEqual(new Map(variablesOf(completed.value.variables)).get(rootScope)?.map(([name]) => name).sort(), ["accepted", "payload"]);
});

test("a variable update and an effect result outside the domain are rejected", () => {
  const setVariables = { kind: "command", occurrence: at, action: { kind: "setVariables", values: [{ name: "v", value: nested(5) }] } };
  assert.deepEqual(run(userTask(), startWith(int(1)), setVariables), outside);
  const result = { kind: "effectResult", occurrence: at, outcome: { kind: "success", outputs: [{ name: "r", value: withNodes(257) }] } };
  assert.deepEqual(run(serviceTask(), startWith(int(1)), result), outside);
  const accepted = { kind: "effectResult", occurrence: at, outcome: { kind: "success", outputs: [{ name: "r", value: withNodes(256) }] } };
  assert.ok(committed(run(serviceTask(), startWith(int(1)), accepted)));
});

test("a delivered Message payload and a Message Start's payload outside the domain are rejected before their transition", () => {
  const unspecified = { kind: "unspecifiedMessage" };
  const catching = wired(replace(base(), "T", catchEvent("T", message())));
  const deliver = (payload: Json): Json => ({ kind: "deliver", occurrence: at, trigger: { kind: "message", channel: unspecified }, payload });
  assert.deepEqual(run(catching, startWith(int(1)), deliver(nested(5))), outside);
  // An in-domain payload reaches the subscription, which accepts none here.
  assert.deepEqual(run(catching, startWith(int(1)), deliver(int(1))),
    { ok: false, failure: { tag: "rejected", code: "message-payload-not-accepted" } });
  const messageStart = wired({ ...replace(base(), "S", start("S", message(), [mapping("received", variable("payload"))])), variables: ["received"] });
  const startCarrying = (payload: Json): Json =>
    ({ kind: "start", instanceId: "I", variables: [], trigger: { kind: "message", channel: unspecified, payload } });
  assert.deepEqual(run(messageStart, startCarrying(withNodes(257))), outside);
  assert.ok(committed(run(messageStart, startCarrying(withNodes(256)))));
});
