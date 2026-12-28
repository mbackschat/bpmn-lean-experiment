/**
 * What each site that reads a value's kind answers for every kind (EXPRESSION-SEMANTICS-SPEC, "Results at a site";
 * `Kernel/State/Views.lean`): the value the site takes, or its own failure. A Date ends each site `value-kind` but those
 * that take one, a due and a follow-up date and a Timer; admission refuses a literal Date (`value.date`), and the runs step
 * past that refusal. Each run
 * is replayed against the Lean kernel through lean-paired.ts. A text or number past the evaluator's capacity ends every site
 * `unsupported`, whatever the site makes of a failed evaluation.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, evaluate, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import {
  activity, base, catchEvent, channel, choice, computed, conditionOn, end, externalWork, juel, literalValue, loop, mapping, message, qName, replace,
  task, text, userWork, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const kinds = ["null", "boolean", "integer", "decimal", "double", "date", "string", "stringList", "list", "map", "opaque"] as const;
type Kind = (typeof kinds)[number];

/** One value of each kind, a String of `lexeme` in every kind that holds one. */
const valueOf = (kind: Kind, lexeme: string): Json => {
  const string: Json = { kind: "string", value: lexeme };
  const values: Readonly<Record<Kind, Json>> = {
    null: { kind: "null" }, boolean: { kind: "boolean", value: true }, integer: { kind: "integer", value: 2 },
    decimal: { kind: "decimal", coefficient: "2", scale: 0 }, double: { kind: "double", bits: "4611686018427387904" },
    date: { kind: "date", epochMs: "1798070400000" }, string, stringList: { kind: "stringList", value: [lexeme] },
    list: { kind: "list", value: [string] }, map: { kind: "map", value: [{ name: "k", value: string }] },
    opaque: { kind: "opaque", type: "file", digest: "sha256:00", size: 12 },
  };
  return values[kind];
};

/** Run `stimuli` over `program` and answer `read` of the last committed state, or the first failure. */
function answer(program: Json, stimuli: readonly Json[], read: (state: State) => unknown): unknown {
  const decoded = decodeProgram(wired(program));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state: State | null = null;
  for (const [index, json] of stimuli.entries()) {
    const stimulus = stimulusFromJson(json);
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    const outcome = step(decoded.value, state, stimulus.value[1]);
    if (!outcome.ok) {
      assert.equal(index, stimuli.length - 1, `an earlier input failed: ${JSON.stringify(outcome.failure)}`);
      const { tag, code } = outcome.failure as unknown as { tag: string; code: string };
      return `${tag} ${code}`;
    }
    state = outcome.value;
  }
  assert.ok(state !== null);
  return read(state);
}

const begin: Json = { kind: "start", commandId: "start", instanceId: "I",
  variables: [{ name: "price", value: { kind: "decimal", coefficient: "15", scale: 1 } }] };
const occurrence = (elementId: string): Json => ({ processInstanceId: "I", elementId, activation: 1 });

const underCib = (program: Json, over: Json = {}): Json => withOptions(program, { evaluator: "juel", ...over });
const addresses: Json = { signalNames: "addresses", messageNames: "addresses", signalPayload: "variables" };
const signalThrow = (over: Json): Json => underCib(replace(base(), "E", end("E", {
  signal: { payload: { signalRef: qName("Sig"), name: text("S"), payload: [], businessKey: null, asynchronous: false, ...over } },
})), addresses);
const catching = (trigger: Json): Json => underCib(task(catchEvent("T", trigger))(base()), addresses);
const counting = (value: Json, multiInstanceCount: string): Json => underCib(task(activity("T", userWork(), {
  multiInstance: loop({ count: { cardinality: { count: value } }, inputDataItem: null, outputDataItem: null }),
}))(base()), { multiInstanceCount, multiInstanceInputFailure: "rollback" });

const opened = (state: State): readonly string[] => valuesOf(state.openItems).map((item) => item.element);
const detailOf = (state: State): Json => (valuesOf(state.openItems)[0]!.kind as unknown as { detail: Json }).detail;
const field = (name: string) => (state: State): unknown => detailOf(state)[name];
const committed = (): string => "committed";
/** The one Signal the last command broadcast. */
const thrown = (name: string) => (state: State): unknown => (state.intents[0] as unknown as Json)[name];

type Reader = Readonly<{ site: string; lexeme?: string; run: (value: Json) => unknown; answers: Readonly<Record<Kind, unknown>> }>;

const taskField = (name: string, options: Json = {}) => (value: Json): unknown =>
  answer(underCib(task(activity("T", userWork({ [name]: computed(value) })))(base()), options), [begin], field(name));
const candidate = (entry: (value: Json) => Json) => (value: Json): unknown =>
  answer(underCib(task(activity("T", userWork({ candidateUsers: [computed(entry(value))] })))(base())), [begin], field("candidateUsers"));

/** `refused` for every kind but those of `taken`; a Date is `value-kind`. */
const answers = (refused: string, taken: Partial<Record<Kind, unknown>>): Record<Kind, unknown> => Object.fromEntries(kinds.map((kind) =>
  [kind, kind in taken ? taken[kind] : kind === "date" ? "unsupported value-kind" : refused])) as Record<Kind, unknown>;

/** The worker's report on the external task `T`, whose one error definition reads the value and raises an Error none catches. */
const reported = (value: Json): unknown => answer(
  underCib(task(activity("T", externalWork([{ errorRef: "Err", code: "E-42", expression: value, codeVariable: null, messageVariable: null }])))(base()),
    { technicalFailure: "incident" }),
  [begin, { kind: "effectResult", commandId: "fail", occurrence: occurrence("T"),
    outcome: { kind: "technicalFailure", worker: { retries: 2, variables: [], locals: [] } } }], opened);
/** The first of two instances completes, whose loop stops at the value. */
const stopped = (value: Json): unknown => answer(
  underCib(task(activity("T", userWork(), { multiInstance: loop({
    count: { cardinality: { count: literalValue({ kind: "integer", value: 2 }) } }, inputDataItem: null, completionCondition: value,
  }) }))(base()), { multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt" }),
  [begin, { kind: "command", commandId: "complete", occurrence: occurrence("T"), action: { kind: "completeUserTask", values: [{ name: "result", value: { kind: "null" } }] } }], opened);

const notBoolean = (code: string, holds: unknown): Record<Kind, unknown> => answers(code, { boolean: holds });
const instant = "2026-12-24T00:00:00Z";
const readers: readonly Reader[] = [
  { site: "a business key", run: (value) => answer(signalThrow({ businessKey: value }), [begin], thrown("businessKey")),
    answers: answers("rolledBack signal-business-key-type", { string: "2", null: null }) },
  { site: "a Sequence Flow's condition", run: (value) => answer(underCib(conditionOn(choice(["f2"])(base()), "f2", value)), [begin], committed),
    answers: notBoolean("rolledBack condition-not-boolean", "committed") },
  { site: "a Message catch's name", run: (value) => answer(catching(message(channel({ name: computed(value) }))), [begin], field("name")),
    answers: answers("rolledBack message-name-type", { string: "2", null: "unsupported message-name-empty" }) },
  { site: "a Signal catch's name", run: (value) => answer(catching({ signal: { payload: { signalRef: qName("Sig"), name: computed(value) } } }), [begin], field("address")),
    answers: answers("rolledBack signal-name-type", { string: { tag: "named", name: "2" }, null: "unsupported signal-name-empty" }) },
  { site: "a Timer's text", lexeme: "PT2S", run: (value) => answer(
    catching({ timer: { payload: { schedule: { duration: { value: computed(value) } }, exclusive: null } } }), [begin], field("deadlineMs")),
    answers: answers("rolledBack timer-value-type", { string: 2000, date: 1798070400000 }) },
  { site: "a Conditional Event's predicate", run: (value) => answer(
    catching({ condition: { payload: { condition: value, variableName: null, variableEvents: [] } } }), [begin], committed),
    answers: notBoolean("rolledBack condition-not-boolean", "committed") },
  { site: "a loop count under the integer reading", run: (value) => answer(counting(value, "integer"), [begin], opened),
    answers: answers("rolledBack multiInstance.notANumber", { integer: ["T", "T"] }) },
  { site: "a loop count under the javaInt reading", run: (value) => answer(counting(value, "javaInt"), [begin], opened),
    answers: answers("rolledBack multiInstance.notANumber", { integer: ["T", "T"], decimal: ["T", "T"], double: ["T", "T"], string: ["T", "T"] }) },
  { site: "a loop's completion condition", run: stopped, answers: notBoolean("rolledBack multiInstance.completionNotBoolean", []) },
  { site: "a JUEL read of a variable", run: ({ literal }) => {
    const { value } = literal as { value: Json };
    const read = evaluate(juel({ identifier: { name: "x" } }), [{ name: "x", value }]) as Json;
    return "value" in read ? read.value : read;
  }, answers: {
    ...Object.fromEntries(kinds.map((kind) => [kind, valueOf(kind, "2")])) as Record<Kind, unknown>, stringList: valueOf("list", "2"),
    opaque: { unsupported: "value-opaque" },
  } },
  { site: "an external task's error definition", run: reported, answers: answers("", Object.fromEntries(kinds.filter((kind) => kind !== "date")
    .map((kind) => [kind, kind === "boolean" ? [] : ["T"]]))) },
  { site: "a User Task's name", run: taskField("name"), answers: answers("rolledBack task-name-type", { string: "2", null: null }) },
  { site: "a User Task's description", run: taskField("description", { taskDescription: "published" }),
    answers: answers("rolledBack task-description-type", { string: "2", null: null }) },
  { site: "a User Task's assignee", run: taskField("assignee"), answers: answers("rolledBack task-assignee-type", { string: "2", null: null }) },
  { site: "a User Task's due date", lexeme: instant, run: taskField("dueDate"), answers: answers("rolledBack task-date-type", { string: instant, date: instant, null: null }) },
  { site: "a User Task's follow-up date", lexeme: instant, run: taskField("followUpDate"),
    answers: answers("rolledBack task-date-type", { string: instant, date: instant, null: null }) },
  { site: "a User Task's priority", run: taskField("priority"),
    answers: answers("rolledBack task-priority-type", { integer: 2, decimal: 2, double: 2, string: 2, null: "unsupported task-priority-default" }) },
  { site: "a candidate entry", run: candidate((value) => value), answers: answers("rolledBack task-candidate-type", { string: ["2"], stringList: ["2"], list: ["2"] }) },
  { site: "a candidate Collection's member", run: candidate(({ literal }) => literalValue({ kind: "list", value: [(literal as { value: Json }).value] })),
    answers: answers("rolledBack task-candidate-type", { string: ["2"], null: "unsupported task-candidate-null" }) },
  { site: "a Signal throw's name", run: (value) => answer(signalThrow({ name: computed(value) }), [begin], thrown("address")),
    answers: answers("rolledBack signal-name-type", { string: { tag: "named", name: "2" }, null: "unsupported signal-name-null" }) },
];

for (const { site, lexeme = "2", run, answers: expected } of readers) {
  test(`${site} answers for every kind of value`, () => {
    const found = Object.fromEntries(kinds.map((kind) => [kind, run(literalValue(valueOf(kind, lexeme)))]));
    assert.deepEqual(JSON.parse(JSON.stringify(found)), expected);
  });
}

const doubleValue = (value: number): Json => {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, value);
  return literalValue({ kind: "double", bits: String(view.getBigUint64(0)) });
};
/** `text + 0`, `'0.0' / 0`, `'±1.0' / 0` or `-'0.0'`, each a Double. */
const computedDouble = (value: number): Json => {
  const over = (text: string, op: string): Json =>
    juel({ stringLiteral: { value: text } }, { integer: { digits: "0" } }, { binary: { payload: { op, left: 0, right: 1 } } });
  if (Object.is(value, -0)) return juel({ stringLiteral: { value: "0.0" } }, { unary: { op: "neg", operand: 0 } });
  if (Number.isNaN(value)) return over("0.0", "div");
  if (!Number.isFinite(value)) return over(value > 0 ? "1.0" : "-1.0", "div");
  return over(`${value}.0`.replace(/(\..*)\.0$/, "$1"), "add");
};

/** The count of a loop over a Double, as CIB's `Double.intValue` gives it or as the kernel refuses it (CIB-LIM-0010). */
const doubleCounts: readonly (readonly [number, unknown])[] = [
  [3, ["T", "T", "T"]], [0, []], [2.5, "unsupported multiInstance.fractionalCount"], [-0.5, "unsupported multiInstance.fractionalCount"],
  [-1, "multiInstance.negativeCount"], [3e9, "unsupported multiInstance.countRange"], [-3e9, "unsupported multiInstance.countRange"],
  [20001, "unsupported multiInstance.countCapacity"], [3000000000.5, "unsupported multiInstance.fractionalCount"],
  [Number.NaN, "unsupported juel.resultOutsideDomain"], [Infinity, "unsupported juel.resultOutsideDomain"],
  [-Infinity, "unsupported juel.resultOutsideDomain"],
];
for (const [policy, placed] of [["rollback", "rolledBack"], ["hold", "semanticFailure"]] as const) {
  const counted = (value: Json, rule: string): unknown =>
    answer(underCib(counting(value, rule), { multiInstanceInputFailure: policy }), [begin], opened);
  const place = (expected: unknown): unknown =>
    typeof expected === "string" && !expected.includes(" ") ? `${placed} ${expected}` : expected;
  test(`a loop counts a Double alike as a literal and as a result, under ${policy}`, () => {
    for (const [value, expected] of doubleCounts) {
      assert.deepEqual(counted(doubleValue(value), "javaInt"), place(expected), `the literal ${value}`);
      assert.deepEqual(counted(computedDouble(value), "javaInt"), place(expected), `the result ${value}`);
    }
    assert.deepEqual(counted(computedDouble(-0), "javaInt"), [], "a negative zero counts none");
  });
  test(`the integer reading counts no Double, under ${policy}`, () => {
    for (const value of [3, 2.5, -1, 3e9]) {
      for (const source of [doubleValue(value), computedDouble(value)]) {
        assert.equal(counted(source, "integer"), `${placed} multiInstance.notANumber`, String(value));
      }
    }
    assert.equal(counted(doubleValue(Number.NaN), "integer"), "unsupported juel.resultOutsideDomain");
  });
}

test("a Double priority is a whole number within int", () => {
  const priority = (value: number): unknown => taskField("priority")(doubleValue(value));
  assert.deepEqual([-7, 0, 2147483647].map(priority), [-7, 0, 2147483647]);
  assert.deepEqual([2.5, -0.5].map(priority), Array(2).fill("unsupported task-priority-fraction"));
  assert.deepEqual([2147483648, -2147483649, Number.NaN, Infinity].map(priority), Array(4).fill("unsupported task-priority-range"));
});

/** `x.replace('', x)` of a text `x` of 33,824 units, itself computed: a text past the evaluator's capacity (CIB-LIM-0209). */
const tooLong = ((): Json => {
  const nodes: Json[] = [];
  const add = (node: Json): number => nodes.push(node) - 1;
  const inserted = (receiver: number, replacement: number): number =>
    add({ call: { payload: { receiver, target: "replace", args: [add({ stringLiteral: { value: "" } }), replacement] } } });
  const page = (length: number): number => add({ stringLiteral: { value: "a".repeat(length) } });
  const [receiver, replacement] = [inserted(page(1024), page(32)), inserted(page(1024), page(32))];
  inserted(receiver, replacement);
  return juel(...nodes);
})();
/** `price < '9…9'` with 4,097 digits: a number past the evaluator's capacity. */
const tooManyDigits = juel({ identifier: { name: "price" } }, { stringLiteral: { value: "9".repeat(4097) } }, { binary: { payload: { op: "lt", left: 0, right: 1 } } });
/** `price / '1e-4096'`: a quotient of 4,098 digits from operands within the capacity. */
const tooLongQuotient = juel({ identifier: { name: "price" } }, { stringLiteral: { value: "1e-4096" } }, { binary: { payload: { op: "div", left: 0, right: 1 } } });
/** What the kernel does not evaluate for its size, with the code every site answers. */
const capacities: readonly (readonly [string, Json, string])[] = [
  ["a text past the capacity", tooLong, "juel.textCapacity"], ["a number past the capacity", tooManyDigits, "juel.decimalRange"],
  ["a quotient past the capacity", tooLongQuotient, "juel.decimalRange"],
];
const missing = juel({ identifier: { name: "missing" } });

/** The sites that treat a failed evaluation in a way of their own, with what each leaves then. */
const lenient: readonly (readonly [string, (value: Json) => unknown, unknown])[] = [
  ["a Sequence Flow's condition", (value) => answer(underCib(conditionOn(choice(["f2"])(base()), "f2", value)), [begin], committed), "rolledBack unknown-variable"],
  ["a Conditional Event's predicate", (value) => answer(
    catching({ condition: { payload: { condition: value, variableName: null, variableEvents: [] } } }), [begin], committed), "committed"],
  ["a loop count that holds its occurrence", (value) => answer(
    underCib(counting(value, "javaInt"), { multiInstanceInputFailure: "hold" }), [begin], opened), []],
  ["a loop count that rolls back", (value) => answer(counting(value, "javaInt"), [begin], opened), "rolledBack unknown-variable"],
  ["an input parameter", (value) => answer(
    underCib(task(activity("T", userWork(), { inputs: [mapping("in", value)] }))(base())), [begin], opened), "rolledBack unknown-variable"],
  ["a Data Association", (value) => answer(
    underCib(task(activity("T", userWork(), { inputs: [mapping("in", value, "dataAssociation")] }))(base())), [begin], opened), []],
  ["an external task's error definition", reported, ["T"]],
];
for (const [what, expression, code] of capacities) {
  for (const [site, run, failed] of lenient) {
    test(`${site} is unsupported by ${what}, never what a failed evaluation makes of it`, () => {
      assert.deepEqual(run(missing), failed);
      assert.equal(run(expression), `unsupported ${code}`);
    });
  }
  for (const { site, run } of readers.filter(({ site }) => site !== "a JUEL read of a variable" && site !== "a candidate Collection's member")) {
    test(`${site} is unsupported by ${what}`, () => assert.equal(run(expression), `unsupported ${code}`));
  }
}
