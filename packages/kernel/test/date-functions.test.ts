/**
 * `now()` and `dateTime()` (CIB-EXT-0078): read from the logical time of the input that evaluates them, stepped as Joda
 * steps a `DateTime`, and admitted in a User Task's due and follow-up date, a Timer below a process's own start and a
 * mapping, whose stored Date is `date-values.test.ts`'s. The instants are what CIB answers in `date-functions`,
 * `date-functions-later` and `date-objects`, or follow from the calendar.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, evaluate, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";

import {
  activity, base, boundary, catchEvent, choice, computed, conditionOn, flow, juel, loop, mapping, replace, start, task, userWork, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

type Step = readonly [method: string, count: Json];
const whole = (digits: string): Json => ({ integer: { digits } });
const read = (name: string): Json => ({ identifier: { name } });
const call = (receiver: number, target: string, ...args: number[]): Json => ({ call: { payload: { receiver, target, args } } });
const clock = (name: string): Json => ({ function: { payload: { qualifier: null, name, args: [] } } });

/** The table of `dateTime().method(count)…`, `.toDate()` at its end unless `open`. */
function chain(steps: readonly Step[], open = false): Json[] {
  const nodes = [clock("dateTime")];
  for (const [method, count] of steps) {
    const receiver = nodes.length - 1;
    nodes.push(count, call(receiver, method, nodes.length));
  }
  return open ? nodes : [...nodes, call(nodes.length - 1, "toDate")];
}
/** `nodes`, then `more`, which may name the last of them by its index. */
const then = (nodes: readonly Json[], more: (last: number) => readonly Json[]): Json[] => [...nodes, ...more(nodes.length - 1)];
const binary = (op: string, left: number, right: number): Json => ({ binary: { payload: { op, left, right } } });

const utc = (text: string): number => Date.parse(text);
const date = (epochMs: number): Json => ({ value: { kind: "date", epochMs: String(epochMs) } });
const answered = (nodes: readonly Json[], now = 0, variables: readonly (readonly [string, Json])[] = []): unknown =>
  evaluate(juel(...nodes), variables.map(([name, value]) => ({ name, value })), now);

test("now() and dateTime() read the logical time of the input, not a clock of their own", () => {
  assert.deepEqual(answered([clock("now")], 129_601_234), date(129_601_234));
  assert.deepEqual(answered(chain([]), 129_601_234), date(129_601_234));
  assert.deepEqual(answered([clock("now"), clock("now"), binary("eq", 0, 1)], 5), { value: { kind: "boolean", value: true } });
  assert.deepEqual(answered([clock("now")], utc("9999-12-31T23:59:59.999Z") + 1), { unsupported: "juel.dateRange" });
});

test("each step of a chain adds or takes its own unit, one after the other", () => {
  const january31 = utc("2026-01-31T12:00:00Z");
  const steps: ReadonlyArray<readonly [readonly Step[], string]> = [
    [[["plusYears", whole("1")]], "2027-01-31T12:00:00Z"], [[["minusYears", whole("1")]], "2025-01-31T12:00:00Z"],
    [[["plusMonths", whole("1")]], "2026-02-28T12:00:00Z"], [[["minusMonths", whole("2")]], "2025-11-30T12:00:00Z"],
    [[["plusWeeks", whole("1")]], "2026-02-07T12:00:00Z"], [[["minusWeeks", whole("1")]], "2026-01-24T12:00:00Z"],
    [[["plusDays", whole("2")]], "2026-02-02T12:00:00Z"], [[["minusDays", whole("31")]], "2025-12-31T12:00:00Z"],
    [[["plusHours", whole("13")]], "2026-02-01T01:00:00Z"], [[["minusHours", whole("13")]], "2026-01-30T23:00:00Z"],
    [[["plusMinutes", whole("90")]], "2026-01-31T13:30:00Z"], [[["minusMinutes", whole("90")]], "2026-01-31T10:30:00Z"],
    [[["plusSeconds", whole("61")]], "2026-01-31T12:01:01Z"], [[["minusSeconds", whole("1")]], "2026-01-31T11:59:59Z"],
    [[["plusMillis", whole("1500")]], "2026-01-31T12:00:01.500Z"], [[["minusMillis", whole("1")]], "2026-01-31T11:59:59.999Z"],
    [[["plusMonths", whole("1")], ["plusMonths", whole("1")]], "2026-03-28T12:00:00Z"],
    [[["plusDays", whole("1")], ["plusMonths", whole("1")]], "2026-03-01T12:00:00Z"],
  ];
  for (const [chained, expected] of steps) assert.deepEqual(answered(chain(chained), january31), date(utc(expected)), JSON.stringify(chained));
});

test("a step counts by an Integer of any class within int, and by nothing else", () => {
  const counted = (value: Json): unknown => answered(chain([["plusDays", read("n")]]), 0, [["n", value]]);
  const integer = (value: number, carrier?: string): Json => ({ kind: "integer", value, ...(carrier === undefined ? {} : { carrier }) });
  for (const value of [integer(3), integer(3, "integer"), integer(3, "long"), integer(3, "short")]) assert.deepEqual(counted(value), date(3 * 86_400_000));
  assert.deepEqual(counted(integer(-3)), date(-3 * 86_400_000));
  assert.deepEqual(answered(chain([["minusMillis", read("n")]]), 0, [["n", integer(-2_147_483_648)]]), date(2_147_483_648));
  for (const value of [integer(2_147_483_648), integer(4_294_967_298), { kind: "null" }, { kind: "string", value: "3" }, { kind: "boolean", value: true },
    { kind: "double", bits: "4613937818241073152" }, { kind: "decimal", coefficient: "3", scale: 0 }, { kind: "list", value: [] }]) {
    assert.deepEqual(counted(value), { unsupported: "juel.dateCount" }, JSON.stringify(value));
  }
});

test("an instant outside the years 1 to 9999 is unsupported after each step, also where the next would come back", () => {
  assert.deepEqual(answered(chain([["minusYears", whole("1969")]])), date(utc("0001-01-01T00:00:00Z")));
  for (const steps of [[["minusYears", whole("1970")]], [["plusYears", whole("8030")]], [["plusYears", whole("9000")], ["minusYears", whole("9000")]]] as const) {
    assert.deepEqual(answered(chain(steps)), { unsupported: "juel.dateRange" });
  }
});

test("a Date compares with a Date and with null, has no text, and fails where Java throws", () => {
  const later = chain([["plusDays", whole("1")]]);
  /** `now() op later`. */
  const beside = (op: string): unknown => answered([...later, clock("now"), binary(op, later.length, later.length - 1)]);
  const truth = (value: boolean): Json => ({ value: { kind: "boolean", value } });
  assert.deepEqual(["eq", "ne", "lt", "le", "gt", "ge"].map(beside), [false, true, true, true, false, false].map(truth));
  const against = (other: Json, op: string): unknown => answered([clock("now"), other, binary(op, 0, 1)], 5, [
    ["list", { kind: "list", value: [] }], ["map", { kind: "map", value: [] }], ["price", { kind: "decimal", coefficient: "15", scale: 1 }],
    ["ratio", { kind: "double", bits: "4609434218613702656" }]]);
  assert.deepEqual(["eq", "ne", "lt", "ge"].map((op) => against("null" as unknown as Json, op)), [false, true, false, false].map(truth));
  for (const name of ["list", "map"]) assert.deepEqual(["eq", "lt"].map((op) => against(read(name), op)), [truth(false), { failure: "juel.error" }]);
  for (const other of [whole("5"), read("price"), read("ratio"), { bool: { value: true } }]) {
    assert.deepEqual(["eq", "lt"].map((op) => against(other, op)), Array.from({ length: 2 }, () => ({ failure: "juel.error" })), JSON.stringify(other));
  }
  assert.deepEqual(["eq", "lt"].map((op) => against({ stringLiteral: { value: "x" } }, op)),
    Array.from({ length: 2 }, () => ({ unsupported: "juel.dateText" })));
  assert.deepEqual(against(whole("5"), "add"), { failure: "juel.error" });
  assert.deepEqual(["not", "neg", "empty"].map((op) => answered([clock("now"), { unary: { op, operand: 0 } }])),
    [{ failure: "juel.error" }, { failure: "juel.error" }, truth(false)]);
  assert.deepEqual(answered([{ text: { value: "at " } }, clock("now"), { composite: { parts: [0, 1] } }]), { unsupported: "juel.dateText" });
  assert.deepEqual(["time", "year", "before"].map((property) => answered([clock("now"), { dot: { base: 0, property } }])),
    [{ unsupported: "juel.beanProperty" }, { unsupported: "juel.beanProperty" }, { failure: "juel.propertyNotFound" }]);
});

/** The readings a loop under JUEL needs beside it. */
const looping: Json = { multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt", branchSchedule: "declarationDepthFirst" };
const underJuel = (program: Json): Json => withOptions(program, { evaluator: "juel", ...looping });
const timer = (kind: "duration" | "date" | "cycle", nodes: readonly Json[], dialect: Json = {}): Json =>
  ({ timer: { payload: { schedule: { [kind]: { value: computed(juel(...nodes)), ...dialect } }, exclusive: null } } });
const cycle = (nodes: readonly Json[]): Json => timer("cycle", nodes, { dialect: "iso8601" });

/** The code that refuses the deployment, or what starting an instance at `at` answers: `published` of `T`'s open item, or the failure. */
function outcome(program: Json, published: string, at = 0): unknown {
  const decoded = decodeProgram(wired(underJuel(program)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const refused = admit(decoded.value);
  if (refused !== null) return refused;
  const input = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", at, variables: [] });
  assert.ok(input.ok);
  const started = step(decoded.value, null, input.value[1]);
  if (!started.ok) return JSON.parse(JSON.stringify(started.failure));
  const item = valuesOf(started.value.openItems).find((open) => published in (open.kind as unknown as { detail: Json }).detail);
  return (item!.kind as unknown as { detail: Json }).detail[published];
}
const dated = (field: string, nodes: readonly Json[], at = 0): unknown =>
  outcome(task(activity("T", userWork({ [field]: computed(juel(...nodes)) })))(base()), field, at);
const catching = (trigger: Json, at = 0): unknown => outcome(task(catchEvent("T", trigger))(base()), "deadlineMs", at);
const inAWeek = chain([["plusWeeks", whole("1")]]);

test("a due and a follow-up date take a Date, before 1970 too", () => {
  for (const field of ["dueDate", "followUpDate"]) {
    assert.equal(dated(field, inAWeek), "1970-01-08T00:00:00Z");
    assert.equal(dated(field, [clock("now")], 1234), "1970-01-01T00:00:01.234Z");
    assert.equal(dated(field, chain([["minusMillis", whole("1")]])), "1969-12-31T23:59:59.999Z");
    assert.equal(dated(field, then(inAWeek, (last) => [{ bool: { value: true } }, clock("now"), { choice: { payload: { condition: last + 1, whenTrue: last, whenFalse: last + 2 } } }])),
      "1970-01-08T00:00:00Z");
  }
});

test("a Timer of every kind that fires once takes a Date as its deadline, due at once where it is past", () => {
  const week = 7 * 86_400_000;
  assert.deepEqual([timer("duration", inAWeek), timer("date", inAWeek), cycle(inAWeek)].map((trigger) => catching(trigger, 5)), [week + 5, week + 5, week + 5]);
  assert.equal(catching(timer("date", chain([["minusMillis", whole("5")]])), 5), 0);
  assert.deepEqual(catching(timer("date", chain([["minusMillis", whole("6")]])), 5), { tag: "unsupported", code: "timer-date" });
});

test("a cycle that repeats rolls back on a Date, which has no text to read the repetition from (date-object-repeating)", () => {
  const hosting = (trigger: Json, interrupting: boolean): unknown =>
    outcome(task(activity("T", userWork(), { boundaries: [boundary("B", trigger, { interrupting, outgoing: ["fb"] })] }))(withFlows(base(), flow("fb", "B", "E"))), "deadlineMs");
  assert.deepEqual(hosting(cycle(inAWeek), false), { tag: "rolledBack", code: "timer-value-type" });
  assert.equal(hosting(cycle(inAWeek), true), 7 * 86_400_000);
  assert.equal(hosting(timer("duration", inAWeek), false), 7 * 86_400_000);
});

test("everywhere else both functions are refused at deployment", () => {
  const now = juel(clock("now"));
  const user = (over: Json, env: Json = {}): Json => task(activity("T", userWork(over), env))(base());
  const sites: Readonly<Record<string, Json>> = {
    name: user({ name: computed(now) }), assignee: user({ assignee: computed(now) }), priority: user({ priority: computed(now) }),
    candidate: user({ candidateUsers: [computed(now)] }),
    condition: conditionOn(choice(["f2"])(base()), "f2", now),
    "conditional event": task(catchEvent("T", { condition: { payload: { condition: now, variableName: null, variableEvents: [] } } }))(base()),
    "loop count": user({}, { multiInstance: loop({ count: { cardinality: { count: now } }, inputDataItem: null, outputDataItem: null }) }),
  };
  for (const [site, program] of Object.entries(sites)) assert.equal(outcome(program, "name"), "expression.juel.function", site);
  assert.equal(outcome(replace(base(), "S", start("S", timer("date", inAWeek))), "name"),
    "timer.date");
});

test("a chain is refused unless its own calls read it and toDate() ends it", () => {
  const refused = (nodes: readonly Json[]): unknown => dated("dueDate", nodes);
  const open = chain([["plusDays", whole("1")]], true);
  assert.equal(refused(open), "expression.juel.dateTime");
  assert.equal(refused([clock("dateTime")]), "expression.juel.dateTime");
  assert.equal(refused(then(open, (last) => [clock("now"), binary("lt", last, last + 1)])), "expression.juel.dateTime");
  assert.equal(refused(then(open, (last) => [call(last, "toUpperCase")])), "expression.juel.dateTime");
  assert.equal(refused([clock("dateTime"), clock("dateTime"), call(0, "plusDays", 1), call(2, "toDate")]), "expression.juel.dateTime");
  assert.equal(refused([clock("now"), whole("1"), call(0, "plusDays", 1)]), "expression.juel.method");
  assert.equal(refused([read("x"), call(0, "toDate")]), "expression.juel.method");
  assert.equal(refused([clock("dateTime"), call(0, "withTimeAtStartOfDay"), call(1, "toDate")]), "expression.juel.method");
  assert.equal(refused([clock("dateTime"), whole("1"), call(0, "toDate", 1)]), "expression.juel.method");
  assert.equal(refused([whole("1"), { function: { payload: { qualifier: null, name: "now", args: [0] } } }]), "expression.juel.function");
  assert.equal(refused([{ function: { payload: { qualifier: "f", name: "now", args: [] } } }]), "expression.juel.function");
  for (const literal of [whole("2147483648"), { stringLiteral: { value: "1" } }, { float: { lexeme: "1.5" } }, { bool: { value: true } }, "null" as unknown as Json]) {
    assert.equal(refused(chain([["plusDays", literal]])), "expression.juel.dateCount", JSON.stringify(literal));
  }
  assert.equal(refused(chain([["plusDays", whole("2147483")]])), "7849-08-11T00:00:00Z");
});

const text = (value: string): Json => ({ stringLiteral: { value } });
const dot = (base: number, property: string): Json => ({ dot: { base, property } });
const bracket = (base: number, property: number): Json => ({ bracket: { base, property } });
const composite = (...parts: number[]): Json => ({ composite: { parts } });
const either = (condition: number, whenTrue: number, whenFalse: number): Json => ({ choice: { payload: { condition, whenTrue, whenFalse } } });
const admitted = (nodes: readonly Json[]): unknown => {
  const decoded = decodeProgram(wired(underJuel(task(activity("T", userWork(), { inputs: [mapping("r", juel(...nodes))] }))(base()))));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return admit(decoded.value);
};
const comparisons = ["eq", "ne", "lt", "le", "gt", "ge"];

test("a Date read as text or asked for a property wherever the formula runs is refused at deployment", () => {
  for (const moment of [[clock("now")], inAWeek]) {
    const uses: Readonly<Record<string, Json[]>> = {
      composite: then(moment, (last) => [{ text: { value: "Created " } }, composite(last + 1, last)]),
      "composite in a comparison": then(moment, (last) => [{ text: { value: " " } }, composite(last + 1, last), read("x"), binary("eq", last + 2, last + 3)]),
      property: then(moment, (last) => [dot(last, "time")]), "unknown property": then(moment, (last) => [dot(last, "before")]),
      "bracketed property": then(moment, (last) => [text("time"), bracket(last, last + 1)]),
      "condition of a choice": then(moment, (last) => [text("2026"), binary("eq", last, last + 1), whole("1"), whole("2"), either(last + 2, last + 3, last + 4)]),
      "left of and": then(moment, (last) => [text("2026"), binary("eq", last, last + 1), read("x"), binary("and", last + 2, last + 3)]),
      "argument of a method": then(moment, (last) => [dot(last, "time"), read("x"), call(last + 2, "contains", last + 1)]),
      "in one branch and beside it": then(moment, (last) => [dot(last, "time"), read("c"), either(last + 2, last + 1, last + 2), binary("eq", last + 3, last + 1)]),
    };
    for (const op of comparisons) {
      uses[`${op} text`] = then(moment, (last) => [text("2026"), binary(op, last, last + 1)]);
      uses[`text ${op}`] = then(moment, (last) => [text("2026"), binary(op, last + 1, last)]);
    }
    for (const [name, nodes] of Object.entries(uses)) assert.equal(admitted(nodes), "expression.juel.dateUse", name);
  }
});

test("the same use stays a run's answer where a path leaves it out or a variable decides it", () => {
  const time = [clock("now"), dot(0, "time")];
  const formulas: Readonly<Record<string, Json[]>> = {
    "a branch": [...time, read("c"), clock("now"), either(2, 1, 3)], "the other branch": [...time, read("c"), clock("now"), either(2, 3, 1)],
    "right of and": [...time, read("c"), binary("and", 2, 1)], "right of or": [...time, read("c"), binary("or", 2, 1)],
    "below a branch": [...time, whole("1"), binary("eq", 1, 2), read("c"), either(4, 3, 4)],
    "a key read only of a base": [...time, read("x"), bracket(2, 1)],
    "a variable beside a Date": [clock("now"), read("x"), binary("eq", 0, 1)], "a property a variable names": [clock("now"), read("x"), bracket(0, 1)],
    "a null property": [clock("now"), "null" as unknown as Json, bracket(0, 1)], "a stored Date": [read("x"), { text: { value: "at " } }, composite(1, 0)],
    "a choice of Dates": [clock("now"), read("c"), either(1, 0, 0), { text: { value: "at " } }, composite(3, 2)],
    "Dates compared": [clock("now"), clock("now"), binary("lt", 0, 1)], empty: [clock("now"), { unary: { op: "empty", operand: 0 } }],
    "a text beside it": [clock("now"), read("x"), binary("eq", 0, 1), text("x"), either(2, 3, 3)],
  };
  for (const [name, nodes] of Object.entries(formulas)) assert.equal(admitted(nodes), null, name);
});

test("no formula that some run answers is refused for how it uses a Date", () => {
  const atoms: ReadonlyArray<Json> = [clock("now"), text("a"), read("x"), read("c"), whole("1"), "null" as unknown as Json];
  const over = atoms.length;
  const uses: Json[] = [dot(0, "time"), composite(1, 0), composite(1, 2), composite(0)];
  for (let left = 0; left < over; left += 1) {
    for (let right = 0; right < over; right += 1) {
      uses.push(bracket(left, right), ...[...comparisons, "add", "div", "and", "or"].map((op) => binary(op, left, right)));
    }
  }
  const around: ReadonlyArray<readonly Json[]> = [[], [either(3, over, 0)], [either(3, 0, over)], [either(over, 0, 1)], [binary("and", 3, over)], [binary("or", 3, over)],
    [binary("and", over, 3)], [bracket(2, over)], [bracket(over, 1)], [composite(1, over)], [{ unary: { op: "empty", operand: over } }]];
  const values: readonly Json[] = [{ kind: "null" }, { kind: "string", value: "a" }, { kind: "boolean", value: true }, { kind: "boolean", value: false },
    { kind: "date", epochMs: "5" }, { kind: "list", value: [{ kind: "integer", value: 1 }] }, { kind: "map", value: [{ name: "a", value: { kind: "boolean", value: true } }] }];
  let refused = 0;
  for (const use of uses) {
    for (const wrapped of around) {
      const nodes = [...atoms, use, ...wrapped];
      if (admitted(nodes) !== "expression.juel.dateUse") continue;
      refused += 1;
      for (const x of values) for (const c of values) {
        assert.ok(!("value" in (answered(nodes, 5, [["c", c], ["x", x]]) as object)), JSON.stringify({ use, wrapped, x, c }));
      }
    }
  }
  assert.ok(refused > 50, String(refused));
});
