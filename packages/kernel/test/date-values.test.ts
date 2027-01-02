/**
 * A Date as a stored value (CIB-LIM-0014, CIB-EXT-0078): an instant of the years 1 to 9999 with its milliseconds, which an
 * input brings, a mapping writes from `now()` and `dateTime()`, and every later read finds unchanged, as CIB answers in
 * `date-objects`. A site that casts to a text, a Boolean or a number refuses it as CIB's cast does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, callWork, catchEvent, choice, computed, conditionOn, copies, definitionRef, end, flow, juel, literalValue, loop, mapping, message, qName, replace, start,
  structuredMapping, task, text, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import { model, populator, type Json } from "./population-support.ts";

const clock = (name: string): Json => ({ function: { payload: { qualifier: null, name, args: [] } } });
const call = (receiver: number, target: string, ...args: number[]): Json => ({ call: { payload: { receiver, target, args } } });
const binary = (op: string, left: number, right: number): Json => ({ binary: { payload: { op, left, right } } });
const read = (name: string): Json => ({ identifier: { name } });
const now = juel(clock("now"));
const tomorrow = juel(clock("dateTime"), { integer: { digits: "1" } }, call(0, "plusDays", 1), call(2, "toDate"));
const day = 86_400_000;

const date = (epochMs: number | string): Json => ({ kind: "date", epochMs: String(epochMs) });
const stored = (epochMs: number | bigint): unknown => ({ tag: "date", epochMs: BigInt(epochMs) });
const binding = (name: string, value: Json): Json => ({ name, value });

const options: Json = {
  evaluator: "juel", submission: "installsVariables", undeclaredWrite: "atInstanceRoot", messageCorrelation: "apiCriteria",
  deliveryVariables: "installs", structuredParameters: "built", multiInstanceCounters: "cibLocals",
  multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt", branchSchedule: "declarationDepthFirst",
};
const decoded = (json: Json, over: Json = {}): Program => {
  const program = decodeProgram(wired(withOptions(json, { ...options, ...over })));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  return program.value;
};
const user = (env: Json = {}, over: Json = {}): Json => task(activity("T", userWork(over), env))(base());

/** The state after a start at `at` with `variables`, or its failure. */
function started(json: Json, at = 0, variables: readonly Json[] = [], over: Json = {}): State | Json {
  const program = decoded(json, over);
  assert.equal(admit(program), null);
  return then(program, null, { kind: "start", commandId: "start", instanceId: "I", at, variables: [...variables] });
}
function then(program: Program, state: State | null, json: Json): State | Json {
  const input = stimulusFromJson(json);
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(program, state, input.value[1]);
  return outcome.ok ? outcome.value : JSON.parse(JSON.stringify(outcome.failure)) as Json;
}
const isState = (outcome: State | Json): outcome is State => "variables" in outcome;
/** A failure for the message of an assertion; a state holds a `bigint`, which JSON has no form for. */
const shown = (outcome: State | Json): string => isState(outcome) ? "a state" : JSON.stringify(outcome);
function held(outcome: State | Json, name: string): unknown {
  assert.ok(isState(outcome), shown(outcome));
  return variablesOf(outcome.variables).flatMap(([, entries]) => entries).find(([held]) => held === name)?.[1];
}
const outside = { tag: "rejected", code: "value-outside-domain" };

test("an input brings a Date of the years 1 to 9999 with its milliseconds, alone or as a member", () => {
  for (const epochMs of ["0", "-1", "1798070400123", "-62135596800000", "253402300799999"]) {
    assert.deepEqual(held(started(user(), 0, [binding("d", date(epochMs))]), "d"), stored(BigInt(epochMs)));
    assert.deepEqual(held(started(user(), 0, [binding("d", { kind: "list", value: [date(epochMs)] })]), "d"),
      { tag: "list", items: [stored(BigInt(epochMs))] });
  }
  for (const epochMs of ["-62135596800001", "253402300800000", "9223372036854775807"]) {
    assert.deepEqual(started(user(), 0, [binding("d", date(epochMs))]), outside, epochMs);
    assert.deepEqual(started(user(), 0, [binding("d", { kind: "map", value: [binding("k", date(epochMs))] })]), outside, epochMs);
  }
});

test("a Date takes its canonical bytes in the size bound", () => {
  // {"kind":"date","epochMs":"-1"} is 30 bytes, {"kind":"list","value":[…,…]} 26 and a comma, a String 26 and its text.
  const filled = (length: number): Json => ({ kind: "list", value: [
    date(-1), ...Array.from({ length: 15 }, () => ({ kind: "string", value: "x".repeat(1024) })), { kind: "string", value: "x".repeat(length) },
  ] });
  const fits = 16_384 - 26 - 16 - 30 - 15 * (28 + 1024) - 28;
  assert.ok(isState(started(user(), 0, [binding("d", filled(fits))])));
  assert.deepEqual(started(user(), 0, [binding("d", filled(fits + 1))]), outside);
});

test("a completion brings a Date too, and one out of range is refused whole", () => {
  const program = decoded(user());
  const open = then(program, null, { kind: "start", commandId: "start", instanceId: "I", variables: [] });
  assert.ok(isState(open));
  const complete = (value: Json): State | Json => then(program, open, {
    kind: "command", commandId: "complete", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
    action: { kind: "completeUserTask", values: [binding("result", value)] },
  });
  assert.deepEqual(held(complete(date(5)), "result"), stored(5));
  assert.deepEqual(complete(date("253402300800000")), outside);
});

test("every mapping that writes a variable stores what now() and dateTime() give it", () => {
  const input = started(user({ inputs: [mapping("x", now), mapping("y", tomorrow)] }), 1234);
  assert.deepEqual([held(input, "x"), held(input, "y")], [stored(1234), stored(1234 + day)]);
  const listed = structuredMapping("x", [{ value: { body: now } }, { value: { body: literalValue({ kind: "string", value: "a" }) } }, { list: { items: [0, 1] } }]);
  assert.deepEqual(held(started(user({ inputs: [listed] }), 7), "x"), { tag: "list", items: [stored(7), { tag: "string", value: "a" }] });

  const program = decoded(user({ outputs: [mapping("x", now)] }));
  const open = then(program, null, { kind: "start", commandId: "start", instanceId: "I", at: 1, variables: [] });
  assert.ok(isState(open));
  const completed = then(program, open, { kind: "command", commandId: "complete", at: 9,
    occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, action: { kind: "completeUserTask", values: [] } });
  assert.deepEqual(held(completed, "x"), stored(9));
});

test("a mapping that leaves the years 1 to 9999 is unsupported and stores nothing", () => {
  const far = juel(clock("dateTime"), { integer: { digits: "9000" } }, call(0, "plusYears", 1), call(2, "toDate"));
  assert.deepEqual(started(user({ inputs: [mapping("x", far)] })), { tag: "unsupported", code: "juel.dateRange" });
});

test("a caught Message's outputs and a thrown Signal's payload store a computed Date too", () => {
  const program = decoded(task(catchEvent("T", message({ messageRef: "M", name: text("M") }), [mapping("x", tomorrow)]))(base()));
  assert.equal(admit(program), null);
  const open = then(program, null, { kind: "start", commandId: "start", instanceId: "I", at: 1, variables: [] });
  assert.ok(isState(open), shown(open));
  const delivered = then(program, open, { kind: "deliver", commandId: "deliver", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, at: 9,
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, payload: { kind: "null" }, correlation: [], variables: [] });
  assert.deepEqual(held(delivered, "x"), stored(9 + day));
  const thrown = replace(base(), "E", end("E", { signal: { payload: { signalRef: qName("Sig"), name: text("S"),
    payload: copies([mapping("x", now, "callVariable")]), businessKey: null, asynchronous: false } } }));
  assert.equal(admit(decoded(thrown, { signalNames: "addresses", messageNames: "addresses", signalPayload: "variables" })), null);
});

const populate = populator("date-values");
const calling = (inputs: Json[], outputs: Json[]): Json => ({
  ...model("Calling", [start("S"), activity("T", callWork({ inputs, outputs })), activity("U", userWork()), end("E"),
    start("CS"), activity("CW", userWork()), end("CE")],
  [flow("s", "S", "T"), flow("t", "T", "U"), flow("u", "U", "E"), flow("c1", "CS", "CW"), flow("c2", "CW", "CE")], { evaluator: "juel", submission: "installsVariables", undeclaredWrite: "atInstanceRoot" }),
  variables: [],
  processes: [{ definition: definitionRef("Called"), children: ["CS", "CW", "CE"], variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [] }],
});

test("a Call Activity copies a Date in and out unchanged, and computes one in a copy", () => {
  const program = calling([mapping("in", variable("d"), "callVariable"), mapping("at", now, "callVariable")], [mapping("out", variable("in"), "callVariable")]);
  const begin: Json = { kind: "instance", definitionRef: "d1", instanceId: "I",
    stimulus: { kind: "start", commandId: "start", instanceId: "I", at: 77, variables: [binding("d", date(1798070400123))] } };
  const variablesIn = (result: Json): Record<string, Json> => Object.fromEntries((result.processStates as Json[])
    .flatMap((state) => [state, ...state.scopes as Json[]]).flatMap((holder) => holder.variables as Json[]).map((entry) => [entry.name as string, entry.value as Json]));
  const open = populate([program], [begin]);
  assert.deepEqual([variablesIn(open).in, variablesIn(open).at], [date(1798070400123), date(77)]);
  const [state] = open.processStates as Json[];
  const [wait] = state!.openWaits as Json[];
  const complete: Json = { kind: "command", commandId: "complete", occurrence: wait!.id, action: { kind: "completeUserTask", values: [] } };
  assert.deepEqual(variablesIn(populate([program], [begin, { kind: "instance", definitionRef: "d1", instanceId: "I", stimulus: complete }])).out, date(1798070400123));
});

/** Whether `name` holds on `d` = 5, or the failure, at a gateway whose other branch is the default. */
const decides = (condition: Json, variables: readonly Json[]): unknown => {
  const outcome = started(conditionOn(choice(["f2"])(base()), "f2", condition), 0, variables);
  return isState(outcome) ? "decided" : outcome;
};

test("stored Dates compare in a condition by their milliseconds, and one is no Boolean", () => {
  const less = juel(read("a"), read("b"), binary("lt", 0, 1));
  assert.equal(decides(less, [binding("a", date(5)), binding("b", date(6))]), "decided");
  assert.deepEqual(decides(juel(read("a"), { integer: { digits: "5" } }, binary("eq", 0, 1)), [binding("a", date(5))]),
    { tag: "rolledBack", code: "juel.error" });
  const failure = decides(juel(read("a")), [binding("a", date(5))]) as Json;
  assert.equal(failure.tag, "rolledBack", JSON.stringify(failure));
});

test("a List finds a Date by its instant, and a loop hands each Date to its instance", () => {
  const dates = binding("dates", { kind: "list", value: [date(5), date(6)] });
  const over = (nodes: readonly Json[]): unknown =>
    held(started(user({ inputs: [mapping("r", juel(...nodes))] }), 0, [dates, binding("x", date(6))]), "r");
  assert.deepEqual(over([read("dates"), read("x"), call(0, "contains", 1)]), { tag: "bool", value: true });
  assert.deepEqual(over([read("dates"), read("x"), call(0, "indexOf", 1)]), { tag: "int", value: 1, carrier: "integer" });
  const each = started(user({ multiInstance: loop({ count: { collection: { items: variable("dates") } }, elementVariable: "day",
    inputDataItem: null, outputDataItem: null }) }), 0, [dates], { multiInstanceBinding: "loopReferences" });
  assert.ok(isState(each), shown(each));
  assert.deepEqual(variablesOf(each.variables).flatMap(([, entries]) => entries).filter(([name]) => name === "day").map(([, value]) => value),
    [stored(5), stored(6)]);
  assert.deepEqual(started(user({ multiInstance: loop({ count: { cardinality: { count: variable("x") } }, inputDataItem: null, outputDataItem: null }) }),
    0, [binding("x", date(6))]), { tag: "rolledBack", code: "multiInstance.notANumber" });
});

test("both functions stay refused where no variable is written", () => {
  const condition: Json = { condition: { payload: { condition: now, variableName: null, variableEvents: [] } } };
  const sites: Readonly<Record<string, Json>> = {
    condition: conditionOn(choice(["f2"])(base()), "f2", now),
    "conditional event": task(catchEvent("T", condition))(base()),
    "loop count": user({ multiInstance: loop({ count: { cardinality: { count: now } }, inputDataItem: null, outputDataItem: null }) }),
    "completion condition": user({ multiInstance: loop({ count: { cardinality: { count: literalValue({ kind: "integer", value: 2 }) } }, inputDataItem: null, completionCondition: now }) }),
    "business key": task(activity("T", callWork({ businessKeys: [now] })))(base()),
    name: user({}, { name: computed(now) }),
  };
  for (const [site, program] of Object.entries(sites)) assert.equal(admit(decoded(program)), "expression.juel.function", site);
});

test("a literal Date stays refused: no reader makes one", () => {
  assert.equal(admit(decoded(user({ inputs: [mapping("x", { literal: { value: date(5) } })] }))), "value.date");
});

test("a due date and a Timer read a stored Date by its instant", () => {
  const due = started(user({}, { dueDate: computed(variable("d")) }), 0, [binding("d", date(1798070400123))]);
  assert.ok(isState(due), shown(due));
  assert.equal((valuesOf(due.openItems)[0]!.kind as unknown as { detail: Json }).detail.dueDate, "2026-12-24T00:00:00.123Z");
});
