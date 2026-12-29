/**
 * What an open User Task sees under a name (`Host.taskValues`): the variable nearest to it, which is the one a completion
 * under CIB-EXT-0005 replaces. So a form shows what the person who completes it overwrites, as CIB's does
 * (`FormFieldHandler.java:86` reads the task's execution outward).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { fixture } from "./lean-paired.ts";
import {
  activity, base, end, eventSubProcess, flow, literalValue, loop, mapping, message, model, scope, start, text as named, userWork, wired, withOptions,
  type Json,
} from "./admission-refusal-support.ts";

const cib = {
  evaluator: "juel", submission: "installsVariables", undeclaredWrite: "atInstanceRoot", multiInstanceBinding: "loopReferences",
  multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
};
const text = (value: string): Json => ({ kind: "string", value });
const items: Json = { kind: "stringList", value: ["one", "two"] };
const bound = (name: string, value: Json): Json => ({ name, value });

/** `S -> T -> U -> E`: `T` has the input parameter `note`, and repeats over `items` as `item` where `mode` says so. */
function program(mode: "parallel" | "sequential" | null): Json {
  const repeated = mode === null ? {} : { multiInstance: loop({ mode, inputDataItem: null, outputDataItem: null, elementVariable: "item", completionCondition: null }) };
  return wired(withOptions(model(
    [start("S"), activity("T", userWork(), { ...repeated, inputs: [mapping("note", literalValue(text("the task's")))] }), activity("U", userWork()), end("E")],
    [flow("s", "S", "T"), flow("t", "T", "U"), flow("u", "U", "E")])(base()), cib));
}

const starting: Json = { kind: "start", commandId: "start", instanceId: "I", variables: [
  bound("item", text("the top's")), bound("items", items), bound("note", text("the top's")), bound("unset", { kind: "null" })] };
const at = (elementId: string, activation = 1): Json => ({ processInstanceId: "I", elementId, activation });
const completing = (occurrence: Json, values: readonly Json[] = []): Json =>
  ({ kind: "command", commandId: `complete-${JSON.stringify(occurrence)}`, occurrence, action: { kind: "completeUserTask", values } });
const seen = (mode: Parameters<typeof program>[0], commands: readonly Json[], task: Json, names: readonly string[]): unknown =>
  fixture("taskValues", [program(mode)], { stimuli: [starting, ...commands], task, names });

test("a task sees its own input parameter before the instance's variable, in the order of the names asked, and no name without a value", () => {
  assert.deepEqual(seen(null, [], at("T"), ["unset", "absent", "note", "item"]),
    [bound("unset", { kind: "null" }), bound("note", text("the task's")), bound("item", text("the top's"))]);
  assert.deepEqual(seen(null, [], at("T"), []), []);
});

test("what a completion submits lands where the task saw the name", () => {
  const completed = completing(at("T"), [bound("item", text("typed")), bound("note", text("typed"))]);
  assert.deepEqual(seen(null, [completed], at("U"), ["item", "note"]), [bound("item", text("typed")), bound("note", text("the top's"))]);
});

test("each instance of a repeated task sees its own item", () => {
  const names = ["item", "note"];
  const sees = (item: string) => [bound("item", text(item)), bound("note", text("the task's"))];
  for (const activation of [1, 2]) assert.deepEqual(seen("parallel", [], at("T", activation), names), sees(["one", "two"][activation - 1]!));
  assert.deepEqual(seen("sequential", [], at("T"), names), sees("one"));
  assert.deepEqual(seen("sequential", [completing(at("T"))], at("T", 2), names), sees("two"));
});

/** What `task` of `program` sees under `names`, after `commands`. */
const seenIn = (shape: Json, commands: readonly Json[], task: Json, names: readonly string[]): unknown =>
  fixture("taskValues", [wired(withOptions(shape, cib))], { stimuli: [starting, ...commands], task, names });

test("a task in an Event Sub-Process sees the variable of the Sub-Process around it, and its completion replaces that one", () => {
  const reply = message({ messageRef: "M", name: named("M") });
  const shape = model(
    [start("S"), scope("P", "embedded", {}, { inputs: [mapping("note", literalValue(text("the Sub-Process's")))] }), end("E"),
      start("PS", null, [], "P"), activity("T", userWork(), {}, "P"), end("PE", "none", "P"),
      scope("H", eventSubProcess(reply, false), {}, {}, "P"), start("HS", reply, [], "H"), activity("C", userWork(), {}, "H"), end("HE", "none", "H")],
    [flow("s", "S", "P"), flow("p", "P", "E"), flow("ps", "PS", "T"), flow("t", "T", "PE"), flow("hs", "HS", "C"), flow("c", "C", "HE")])(base());
  const arrived: Json = { kind: "deliver", commandId: "arrive", occurrence: at("HS"),
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } } };
  const names = ["item", "note"];
  const both = [bound("item", text("the top's")), bound("note", text("the Sub-Process's"))];
  assert.deepEqual(seenIn(shape, [arrived], at("C"), names), both);
  assert.deepEqual(seenIn(shape, [arrived, completing(at("C"), [bound("note", text("typed"))])], at("T"), names), [both[0], bound("note", text("typed"))]);
});

test("each instance of a repeated task in a repeated Sub-Process sees its own item and that of the repetition around it", () => {
  const over = (elementVariable: string): Json => ({ multiInstance: loop({ inputDataItem: null, outputDataItem: null, elementVariable, completionCondition: null }) });
  const shape = model(
    [start("S"), scope("P", "embedded", {}, over("outer")), end("E"), start("PS", null, [], "P"), activity("T", userWork(), over("item"), "P"), end("PE", "none", "P")],
    [flow("s", "S", "P"), flow("p", "P", "E"), flow("ps", "PS", "T"), flow("t", "T", "PE")])(base());
  const pairs = [1, 2, 3, 4].map((activation) => seenIn(shape, [], at("T", activation), ["outer", "item"]));
  assert.deepEqual(pairs, [["one", "one"], ["one", "two"], ["two", "one"], ["two", "two"]]
    .map(([outer, item]) => [bound("outer", text(outer!)), bound("item", text(item!))]));
});

test("a task that is not open sees nothing, which is no empty answer", () => {
  for (const [commands, task] of [
    [[], at("U")], [[], at("T", 2)], [[], { ...at("T"), processInstanceId: "J" }], [[], { ...at("T"), role: "job" }],
    [[completing(at("T"))], at("T")], [[completing(at("T")), completing(at("U"))], at("U")],
  ] as const) assert.equal(seen(null, commands, task, ["item"]), null, JSON.stringify(task));
});
