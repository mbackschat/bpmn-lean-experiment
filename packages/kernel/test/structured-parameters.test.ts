/**
 * Structured `camunda:inputParameter` and `outputParameter` values (CIB-EXT-0063): one parameter step at its document
 * position whose List or Map the kernel builds from the carried node table. The expectations of the first six tests
 * are the answers of CIB single-scenario probes of `scenarios/open-rows/structured-parameters` (2026-12-07); the order
 * between two failing keys is not observable at the CIB runner's boundary, so it rests on `MapValueProvider.java:37-43`
 * and `ElValueProvider.java:51-54` and is pinned here alone.
 *
 * `Start -> T -> End`, `T` a User Task, under the JUEL evaluator, CIB's output context and undeclared write.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, hostViewJson, rootScope, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, end, flow, juel, literalValue, structuredMapping, mapping, task, userWork, variable, wired,
  withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cibOptions = {
  evaluator: "juel", undeclaredWrite: "atInstanceRoot", outputContext: "activityScope", submission: "installsVariables", structuredParameters: "built",
};
const text = (value: string): Json => ({ value: { body: literalValue({ kind: "string", value }) } });
const read = (name: string): Json => ({ value: { body: variable(name) } });
const empty: Json = { value: { body: literalValue({ kind: "null" }) } };
const entry = (key: string, value: number): Json => ({ key, keyValue: literalValue({ kind: "string", value: key }), value });
const string = (value: string): Json => ({ kind: "string", value });

function program(env: Json, next = false): Program {
  let json = task(activity("T", userWork(), env))(base());
  // `T -> N -> E` keeps the instance open after `T` completes, so its root variables stay observable.
  if (next) json = withFlows(append({ ...json, flows: (json.flows as Json[]).filter((item) => item.id !== "f2") }, activity("N", userWork())),
    flow("f2", "T", "N"), flow("f3", "N", "E"));
  const decoded = decodeProgram(wired(withOptions(json, cibOptions)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

const started = (keyed: Program, variables: Json[] = []): State => {
  const outcome = step(keyed, null, stimulus({ kind: "start", instanceId: "I", variables }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
};

const complete = (keyed: Program, state: State, values: Json[] = []) => step(keyed, state, stimulus({
  kind: "command", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
  action: { kind: "completeUserTask", values },
}));

type OpenView = { openWaits: { userTask: { inputs: unknown } }[] };
const inputsOf = (keyed: Program, state: State): unknown => (hostViewJson(keyed, state) as OpenView).openWaits[0]!.userTask.inputs;
/** The root's variables, each in the kernel's value form. */
const rootOf = (state: State): unknown => new Map(variablesOf(state.variables)).get(rootScope);
const kernelString = (value: string): Json => ({ tag: "string", value });

test("a built list keeps document order, nulls, duplicates, Strings as written and its nested kinds", () => {
  const keyed = program({ inputs: [structuredMapping("items", [
    text("a"), empty, empty, read("n"), text("5"), text("x"), text("x"), { list: { items: [5, 6] } }, text("v"),
    { map: { entries: [entry("k", 8)] } }, { list: { items: [0, 1, 2, 3, 4, 7, 9] } },
  ])] });
  assert.deepEqual(inputsOf(keyed, started(keyed, [{ name: "n", value: { kind: "integer", value: 3 } }])), [{ name: "items", value: {
    kind: "list", value: [string("a"), { kind: "null" }, { kind: "null" }, { kind: "integer", value: 3 }, string("5"),
      { kind: "list", value: [string("x"), string("x")] }, { kind: "map", value: [{ name: "k", value: string("v") }] }],
  } }]);
});

test("a repeated map key keeps its last entry and never evaluates the earlier one", () => {
  const keyed = program({ inputs: [structuredMapping("entries", [
    text("B"), read("missing"), text("second"), { map: { entries: [entry("b", 0), entry("a", 1), entry("a", 2)] } },
  ])] });
  assert.deepEqual(inputsOf(keyed, started(keyed)),
    [{ name: "entries", value: { kind: "map", value: [{ name: "a", value: string("second") }, { name: "b", value: string("B") }] } }]);
});

test("a failing leaf rolls the entering input back with its code, installing no earlier parameter", () => {
  const keyed = program({ inputs: [mapping("first", literalValue(string("one")), "ioParameter"),
    structuredMapping("second", [text("kept"), read("missing"), { list: { items: [0, 1] } }])] });
  assert.deepEqual(step(keyed, null, stimulus({ kind: "start", instanceId: "I", variables: [] })),
    { ok: false, failure: { tag: "rolledBack", code: "unknown-variable" } });
});

test("built outputs read the submission and write the root, an all-String list kept a list", () => {
  const keyed = program({ outputs: [
    structuredMapping("summary", [read("verdict"), text("yes"), { map: { entries: [entry("verdict", 0), entry("fixed", 1)] } }]),
    structuredMapping("tags", [text("b"), text("a"), { list: { items: [0, 1] } }]),
  ] }, true);
  const outcome = complete(keyed, started(keyed), [{ name: "verdict", value: string("approved") }]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  assert.deepEqual(rootOf(outcome.value), [
    ["summary", { tag: "map", entries: [["fixed", kernelString("yes")], ["verdict", kernelString("approved")]] }],
    ["tags", { tag: "list", items: [kernelString("b"), kernelString("a")] }],
    ["verdict", kernelString("approved")],
  ]);
});

test("a built output runs at its document position, so a later output reads it", () => {
  const keyed = program({ outputs: [
    structuredMapping("a", [text("p"), read("n"), { list: { items: [0, 1] } }]), mapping("b", variable("a"), "ioParameter"),
  ] }, true);
  const outcome = complete(keyed, started(keyed, [{ name: "n", value: { kind: "integer", value: 3 } }]));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const built = { tag: "list", items: [kernelString("p"), { tag: "int", value: 3 }] };
  assert.deepEqual(rootOf(outcome.value), [["a", built], ["b", built], ["n", { tag: "int", value: 3 }]]);
});

test("a String List nested in a built list is a list of Strings", () => {
  const keyed = program({ inputs: [structuredMapping("wrapped", [read("tags"), { list: { items: [0] } }])] });
  assert.deepEqual(inputsOf(keyed, started(keyed, [{ name: "tags", value: { kind: "stringList", value: ["x", "y"] } }])),
    [{ name: "wrapped", value: { kind: "list", value: [{ kind: "list", value: [string("x"), string("y")] }] } }]);
});

// U+1F600 is the surrogate pair D83D DE00, so it precedes U+FFFF in UTF-16 order and follows it in scalar order.
test("map entries are evaluated in UTF-16 order of their key texts and stored in scalar order", () => {
  const failing = (code: string): Json => ({ value: { body: juel({ identifier: { name: code } }, { integer: { digits: "1" } },
    { binary: { payload: { op: "sub", left: 0, right: 1 } } }) } });
  const keyed = program({ inputs: [structuredMapping("m", [text("high"), text("emoji"), { map: { entries: [entry("￿", 0), entry("\u{1f600}", 1)] } }])] });
  assert.deepEqual(inputsOf(keyed, started(keyed)), [{ name: "m", value: { kind: "map", value: [
    { name: "￿", value: string("high") }, { name: "\u{1f600}", value: string("emoji") },
  ] } }]);
  const both = program({ inputs: [structuredMapping("m", [read("missing"), failing("word"), { map: { entries: [entry("￿", 0), entry("\u{1f600}", 1)] } }])] });
  assert.deepEqual(step(both, null, stimulus({ kind: "start", instanceId: "I", variables: [{ name: "word", value: string("w") }] })),
    { ok: false, failure: { tag: "rolledBack", code: "juel.error" } });
});

test("a built value past the bounds is unsupported, as CIB stores it (CIB-LIM-0084)", () => {
  const keyed = program({ inputs: [structuredMapping("deep", [read("nested"), { list: { items: [0] } }])] });
  const nested = { kind: "list", value: [{ kind: "list", value: [{ kind: "list", value: [{ kind: "list", value: [] }] }] }] };
  assert.deepEqual(step(keyed, null, stimulus({ kind: "start", instanceId: "I", variables: [{ name: "nested", value: nested }] })),
    { ok: false, failure: { tag: "unsupported", code: "mapping.valueOutsideDomain" } });
});

/** A leaf `${name.length()}`, whose JUEL result is a Java `Integer`. */
const lengthOf = (name: string): Json => ({ value: { body: juel({ identifier: { name } }, { call: { payload: { receiver: 0, target: "length", args: [] } } }) } });

test("a JUEL leaf keeps the Integer class it evaluated, a read leaf the class its source recorded", () => {
  const sum: Json = { value: { body: juel({ identifier: { name: "n" } }, { integer: { digits: "1" } }, { binary: { payload: { op: "add", left: 0, right: 1 } } }) } };
  const keyed = program({ inputs: [structuredMapping("built", [lengthOf("word"), sum, read("n"), { list: { items: [0, 1, 2] } }])] });
  const state = started(keyed, [{ name: "n", value: { kind: "integer", value: 3 } }, { name: "word", value: string("abc") }]);
  assert.deepEqual(inputsOf(keyed, state), [{ name: "built", value: { kind: "list", value: [
    { kind: "integer", value: 3, carrier: "integer" }, { kind: "integer", value: 4, carrier: "long" }, { kind: "integer", value: 3 },
  ] } }]);
});

// Sixteen 960-character Strings and sixteen Integers 3 measure 16,313 canonical bytes classless, within the 16,384-byte
// bound, and 16,633 when each Integer adds `,"carrier":"integer"` (20 bytes): only the classed root is outside the domain.
test("an evaluated leaf's class counts toward the canonical byte bound (CIB-LIM-0084)", () => {
  const padded = (leaf: Json): Json[] => [
    ...Array.from({ length: 16 }, () => text("a".repeat(960))), ...Array.from({ length: 16 }, () => leaf),
    { list: { items: Array.from({ length: 32 }, (_, index) => index) } },
  ];
  const variables = [{ name: "n", value: { kind: "integer", value: 3 } }, { name: "word", value: string("abc") }];
  const classless = program({ inputs: [structuredMapping("built", padded(read("n")))] });
  assert.equal((inputsOf(classless, started(classless, variables)) as unknown[]).length, 1);
  const classed = program({ inputs: [structuredMapping("built", padded(lengthOf("word")))] });
  assert.deepEqual(step(classed, null, stimulus({ kind: "start", instanceId: "I", variables })),
    { ok: false, failure: { tag: "unsupported", code: "mapping.valueOutsideDomain" } });
});

test("a single text value is the parameter's value, a String List kept whole", () => {
  const keyed = program({ inputs: [structuredMapping("tags", [read("tags")])] });
  assert.deepEqual(inputsOf(keyed, started(keyed, [{ name: "tags", value: { kind: "stringList", value: ["x"] } }])),
    [{ name: "tags", value: { kind: "stringList", value: ["x"] } }]);
});
