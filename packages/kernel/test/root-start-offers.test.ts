/**
 * A starting instance's delayed writes (CIB-INT-0100): the start variables' variable events, and the trigger's values,
 * stay pending through the root's unfiltered first evaluation and are offered at the start Event's begin, so under
 * `eachWrite` a non-interrupting root Conditional Event Sub-Process start fires once at the first evaluation and once per
 * delayed write that passes its filters (`PvmAtomicOperationProcessStart.java:67`, `PvmAtomicOperationActivityStart.java:30-34`).
 * An interrupting start fires once, a start stood as its `asyncBefore` job loses the writes at the job boundary, and
 * `edge` fires once whatever is written.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, end, eventSubProcess, flow, juel, scope, start, userWork } from "./admission-refusal-support.ts";
import { model, populator, type Json } from "./population-support.ts";

const populate = populator("root-start-offers");
const eachWrite = { evaluator: "juel", conditionalRetrigger: "eachWrite", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", submission: "installsVariables" };
const edge = { evaluator: "juel" };

const bool = (value: boolean): Json => ({ kind: "boolean", value });
/** `${name}`, or the constant `${true}` without a name, with CIB's filters. */
const condition = (name: string | null, variableName: string | null = null, variableEvents: string[] = []): Json => ({
  condition: {
    payload: {
      condition: name === null ? juel({ bool: { value: true } }) : juel({ identifier: { name } }),
      variableName, variableEvents,
    },
  },
});
/** A start of `I` with `variables`, given in name order as the codec requires. */
const started = (variables: readonly (readonly [string, Json])[]): Json => ({
  kind: "instance", definitionRef: "d1", instanceId: "I",
  stimulus: { kind: "start", commandId: "start", instanceId: "I", variables: variables.map(([name, value]) => ({ name, value })) },
});
/** The open waits of the one instance, as element and activation. */
const waits = (result: Json): Array<[unknown, unknown]> => {
  const [state] = result.processStates as Json[];
  assert.ok(state !== undefined, JSON.stringify(result));
  return (state.openWaits as Json[]).map((wait) => [(wait.id as Json).elementId, (wait.id as Json).activation]);
};

/**
 * `S -> T -> E` beside the Event Sub-Process `H`, whose start `HS` holds on `trigger` and leads to the User Task `HU`;
 * the root start `S` stands its `asyncBefore` job when `marked`.
 */
const rooted = (trigger: Json, options: Json, interrupting = false, marked = false): Json => {
  const program = model("Rooted", [start("S"), activity("T", userWork()), end("E"),
    scope("H", eventSubProcess(trigger, interrupting)), start("HS", trigger, [], "H"), activity("HU", userWork(), {}, "H"),
    end("HE", "none", "H")],
  [flow("s", "S", "T"), flow("t", "T", "E"), flow("h1", "HS", "HU"), flow("h2", "HU", "HE")], options);
  if (!marked) return { ...program, variables: ["x", "y", "other"] };
  const elements = (program.elements as Json[]).map((element) => {
    const declared = element.start as Json | undefined;
    if (declared === undefined || ((declared.header as Json).id) !== "S") return element;
    const payload = declared.payload as Json;
    return { start: { ...declared, payload: { ...payload, envelope: { ...(payload.envelope as Json), asyncBefore: true } } } };
  });
  return { ...program, elements, variables: ["x", "y", "other"] };
};
/** The waits beside `T`'s of a non-interrupting start that fired `count` times: its open item `HS` and one `HU` each. */
const chased = (count: number): Array<[unknown, unknown]> =>
  [["HS", 1], ...Array.from({ length: count }, (_, index): [unknown, unknown] => ["HU", index + 1])];
const sorted = (entries: Array<[unknown, unknown]>): Array<[unknown, unknown]> =>
  [...entries].map((entry) => JSON.stringify(entry)).sort().map((text) => JSON.parse(text) as [unknown, unknown]);

test("under eachWrite a non-interrupting root Conditional start fires at the first evaluation and again for the start variable it names", () => {
  const result = populate([rooted(condition("x", "x"), eachWrite)], [started([["x", bool(true)]])]);
  assert.deepEqual(sorted(waits(result)), sorted([...chased(2), ["T", 1]]));
});

test("a variableName no start variable carries leaves the root Conditional start to its first evaluation alone", () => {
  const result = populate([rooted(condition("x", "other"), eachWrite)], [started([["x", bool(true)]])]);
  assert.deepEqual(sorted(waits(result)), sorted([...chased(1), ["T", 1]]));
});

test("variableEvents without create leaves the root Conditional start to its first evaluation alone", () => {
  const result = populate([rooted(condition("x", null, ["update"]), eachWrite)], [started([["x", bool(true)]])]);
  assert.deepEqual(sorted(waits(result)), sorted([...chased(1), ["T", 1]]));
});

test("an unfiltered root Conditional start fires once more for each of two start variables", () => {
  const result = populate([rooted(condition("x"), eachWrite)], [started([["x", bool(true)], ["y", bool(false)]])]);
  assert.deepEqual(sorted(waits(result)), sorted([...chased(3), ["T", 1]]));
});

test("a constant root Conditional start fires once without start variables and three times with two", () => {
  const none = populate([rooted(condition(null), eachWrite)], [started([])]);
  assert.deepEqual(sorted(waits(none)), sorted([...chased(1), ["T", 1]]));
  const two = populate([rooted(condition(null), eachWrite)], [started([["x", bool(true)], ["y", bool(true)]])]);
  assert.deepEqual(sorted(waits(two)), sorted([...chased(3), ["T", 1]]));
});

test("an interrupting root Conditional start fires once and the start Event never begins", () => {
  const result = populate([rooted(condition("x"), eachWrite, true)], [started([["x", bool(true)], ["y", bool(true)]])]);
  assert.deepEqual(waits(result), [["HU", 1]]);
});

test("a root start stood as its asyncBefore job drops the delayed writes, so its job's run fires the start once", () => {
  const program = rooted(condition("x"), eachWrite, false, true);
  const result = populate([program], [started([["x", bool(true)], ["y", bool(true)]]), {
    kind: "instance", definitionRef: "d1", instanceId: "I",
    stimulus: {
      kind: "timerFire", commandId: "run-S", logicalTimeMs: 0,
      occurrence: { processInstanceId: "I", elementId: "S", activation: 1, role: "job" },
    },
  }]);
  assert.deepEqual(sorted(waits(result)), sorted([...chased(1), ["T", 1]]));
});

test("under edge the delayed writes fire nothing the first evaluation did not", () => {
  const result = populate([rooted(condition("x"), edge)], [started([["x", bool(true)], ["y", bool(true)]])]);
  assert.deepEqual(sorted(waits(result)), sorted([...chased(1), ["T", 1]]));
});
