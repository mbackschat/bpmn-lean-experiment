/**
 * An Event's frame (R-16): under `LocalValues.activityLocals` an Event CIB parses as a scope enters a scope occurrence of
 * its own as it begins, which holds its input parameters and ends with it. A throw and a Timer enter it before they act;
 * any other catch after its subscription, so a name is resolved outside the frame and a condition inside it
 * (`PvmExecutionImpl.java:1304-1318`, `IntermediateConditionalEventBehavior.java:47`). Admission refuses an Event's
 * parameters (`event.inputOutput`, CIB-LIM-0177), so these programs run past it; the retained answers of CIB that four of
 * the cases restate are named beside them.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { rootScope, runHostView, valuesOf, variablesOf } from "./lean-paired.ts";
import type { Outcome } from "@bpmn-lean/kernel";

import {
  bool, catchEvent, channel, computed, copies, duration, end, flow, gateway, literalValue, mapping, message, scope, start,
  terminateThrow, text, variable, wired, withEventEnvelope, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import {
  chain, committedState, compensateAll, complete, driveFrom, handlerTask, instance, parts, raiseError, throwing, userTask,
  waiting,
} from "./compensation-support.ts";

const cib = {
  localValues: "activityLocals", submission: "installsVariables", undeclaredWrite: "atInstanceRoot", signalNames: "addresses", signalPayload: "variables",
  messageNames: "addresses", messageThrowForms: "cibForms", deliveryVariables: "installs", conditionalRetrigger: "eachWrite",
  unhandledError: "endsThrowingPath", branchSchedule: "declarationDepthFirst", evaluator: "juel",
};

const str = (value: string): Json => ({ kind: "string", value });
const named = (name: string, value: Json): Json => ({ name, value });
const input = (target: string, value: Json): Json => mapping(target, literalValue(value));
const carrying = (element: Json, ...inputs: Json[]): Json => withEventEnvelope(element, { inputs });

const signalNamed = (name: Json, payload: Json[] = []): Json =>
  ({ signal: { payload: { signalRef: null, name, payload: copies(payload), businessKey: null, asynchronous: false } } });
const signalCatch = (name: Json): Json => ({ signal: { payload: { signalRef: null, name } } });
const conditionOn = (name: string): Json =>
  ({ condition: { payload: { condition: variable(name), variableName: null, variableEvents: [] } } });
const timerOn = (name: string): Json =>
  ({ timer: { payload: { schedule: { duration: { value: computed(variable(name)) } }, exclusive: null } } });
const messageThrow = (implementation: string | null): Json => ({ message: { payload: {
  binding: { protocol: "urn:p", operation: "urn:send" }, messageRef: null, operationRef: null, keyed: false, delegateRoot: null,
  fields: [], payload: [], implementation, resultVariable: null, properties: [], connector: null,
} } });

const run = (program: Json, variables: Json[], ...stimuli: Json[]): Outcome =>
  driveFrom(withOptions(program, cib), variables, ...stimuli);

/** The variables of each standing scope occurrence that holds any, by the element that declares the scope. */
function held(outcome: Outcome): Record<string, Record<string, unknown>> {
  const state = committedState(outcome);
  const element = new Map(valuesOf(state.scopes).map((entry) => [entry.id, entry.element ?? "process"]));
  return Object.fromEntries(variablesOf(state.variables).filter(([, bindings]) => bindings.length > 0).map(([id, bindings]) =>
    [id === rootScope ? "process" : element.get(id) ?? "none", Object.fromEntries(bindings.map(([name, value]) =>
      [name, "value" in value ? value.value : value.tag]))]));
}

/** The elements that own a standing scope occurrence. */
const framed = (outcome: Outcome): string[] =>
  valuesOf(committedState(outcome).scopes).flatMap((entry) => entry.element ?? []).sort();

const deadlines = (outcome: Outcome): number[] => valuesOf(committedState(outcome).openItems)
  .flatMap(({ kind }) => "timer" in kind ? [(kind.timer as { deadlineMs: number }).deadlineMs]
    : "detail" in kind && typeof kind.detail === "object" && kind.detail !== null && "deadlineMs" in kind.detail
      ? [kind.detail.deadlineMs as number] : []);

/** `S → G`, whose branches are the Signal catch `C` then the User Task `N`, and the User Task `U` then `thrower`. */
const listening = (thrower: Json): Json => wired({
  ...chain([], "none"),
  elements: [start("S"), gateway("G", "parallel"), catchEvent("C", signalCatch(text("local-alert"))), userTask("N"), end("E"),
    userTask("U"), thrower, end("F")],
  flows: [flow("f1", "S", "G"), flow("f2", "G", "C"), flow("f3", "C", "N"), flow("f4", "N", "E"), flow("f5", "G", "U"),
    flow("f6", "U", "T"), flow("f7", "T", "F")],
});

test("a Signal throw reads its name and its payload from its own inputs (throw-own-input-name)", () => {
  const thrower = carrying(throwing("T", signalNamed(computed(variable("alert")), [mapping("note", variable("text"))])),
    input("alert", str("local-alert")), input("text", str("own")));
  const outcome = run(listening(thrower), [named("alert", str("global")), named("text", str("outer"))], complete("U"));
  assert.deepEqual(waiting(outcome), ["N"]);
  assert.deepEqual(held(outcome), { process: { alert: "global", note: "own", text: "outer" } }, "the frame's locals went with it");
});

test("variables=\"all\" copies a Signal throw's own input", () => {
  const thrower = carrying(throwing("T", signalNamed(text("local-alert"), [{ allVariables: { scopeLocal: false } }])), input("own", str("o")));
  assert.deepEqual(held(run(listening(thrower), [], complete("U"))), { process: { own: "o" } });
});

test("a Timer catch takes its duration from its own input (catch-own-input-duration)", () => {
  const program = chain([carrying(catchEvent("T", timerOn("wait")), input("wait", str("PT10S")))], "none");
  const outcome = run(program, [named("wait", str("PT1H"))]);
  assert.deepEqual(deadlines(outcome), [10_000]);
  assert.deepEqual(held(outcome), { process: { wait: "PT1H" }, T: { wait: "PT10S" } });
});

test("a Signal catch resolves its name before its inputs, as CIB subscribes first", () => {
  const program = chain([carrying(catchEvent("T", signalCatch(computed(variable("alert")))), input("alert", str("own")))], "none");
  const outcome = run(program, [named("alert", str("process"))]);
  const [item] = valuesOf(committedState(outcome).openItems);
  assert.match(JSON.stringify(item), /"process"/u);
  assert.doesNotMatch(JSON.stringify(item), /"own"/u);
});

test("a Conditional catch's own input makes its condition true (own-input-against-process-value)", () => {
  const program = chain([carrying(catchEvent("T", conditionOn("go")), input("go", bool(true))), userTask("N")], "none");
  const outcome = run(program, [named("go", bool(false))]);
  assert.deepEqual(waiting(outcome), ["N"]);
  assert.deepEqual(held(outcome), { process: { go: false } });
});

test("a Conditional catch's own input hides the value that would fire it, also when a later write offers it", () => {
  const program = wired({
    ...chain([], "none"),
    elements: [start("S"), gateway("G", "parallel"), carrying(catchEvent("T", conditionOn("go")), input("go", bool(false))), end("E"),
      userTask("U"), end("F")],
    flows: [flow("f1", "S", "G"), flow("f2", "G", "T"), flow("f3", "T", "E"), flow("f4", "G", "U"), flow("f5", "U", "F")],
  });
  assert.deepEqual(waiting(run(program, [named("go", bool(true))])), ["T", "U"]);
  const later = run(program, [named("go", bool(false))], complete("U", 1, [["go", bool(true)]]));
  assert.deepEqual(waiting(later), ["T"]);
});

test("a variable command that writes a waiting Conditional catch's local is offered to the catch", () => {
  const program = chain([carrying(catchEvent("T", conditionOn("go")), input("go", bool(false))), userTask("N")], "none");
  const write = { ...complete("T"), action: { kind: "setVariables", values: [named("go", bool(true))] } };
  const outcome = run(program, [named("go", bool(false))], write);
  assert.deepEqual(waiting(outcome), ["N"]);
  assert.deepEqual(held(outcome), { process: { go: false } });
});

test("an input that cannot be evaluated rolls back a throw's begin and a subscribed catch's", () => {
  const failing = mapping("x", variable("missing"));
  for (const element of [carrying(throwing("T", "none" as unknown as Json), failing), carrying(catchEvent("T", conditionOn("go")), failing)]) {
    const outcome = run(chain([element], "none"), [named("go", bool(true))]);
    assert.ok(!outcome.ok);
    assert.equal(outcome.failure.tag, "rolledBack");
  }
});

const messageCatch = message({ ...channel() });
const deliver = (variables: Json[]): Json => ({
  kind: "deliver", occurrence: { processInstanceId: instance, elementId: "T", activation: 1 },
  trigger: { kind: "message", channel: { kind: "operationMessage", messageId: "M", interfaceId: "I", interfaceOperationId: "O" } },
  correlation: [], variables,
});

test("a delivered variable of a name the catch's frame holds is that local and ends with the catch", () => {
  const program = chain([carrying(catchEvent("T", messageCatch), input("who", str("own"))), userTask("N")], "none");
  const outcome = run(program, [named("who", str("process"))], deliver([named("note", str("n")), named("who", str("sender"))]));
  assert.deepEqual(waiting(outcome), ["N"]);
  assert.deepEqual(held(outcome), { process: { note: "n", who: "process" } });
});

/** Each input's started facts as `element <- parent`, in journal order. */
function parents(program: Json, stimuli: Json[]): string[][] {
  const answer = runHostView(withOptions(program, cib), { stimuli }) as { hostViews?: { journal: { started: Json[] }[] }[] };
  assert.equal(answer.hostViews?.length, stimuli.length, JSON.stringify(answer));
  return answer.hostViews!.map(({ journal }) => journal.flatMap(({ started }) => started.map((fact) => {
    const { occurrence, parent } = fact as { occurrence: { elementId: string }; parent: { elementId: string } | null };
    return `${occurrence.elementId} <- ${parent === null ? "root" : parent.elementId}`;
  })));
}

const begin = { kind: "start", commandId: "start", instanceId: instance, variables: [] };
const completing = (element: string): Json => ({ commandId: element, ...complete(element) });

test("a Compensation throw's handler writes the throw's input and not the process's variable (throw-input-handler)", () => {
  const program = chain([userTask("A", "H"), carrying(throwing("T", compensateAll), input("who", str("throw"))), userTask("N")], "none",
    { elements: [handlerTask("H")], flows: [] });
  const running = run(program, [named("who", str("process"))], complete("A"));
  assert.deepEqual(waiting(running), ["H"]);
  assert.deepEqual(held(running), { process: { who: "process" }, T: { who: "throw" } });
  const done = run(program, [named("who", str("process"))], complete("A"), complete("H", 1, [["who", str("handler")]]));
  assert.deepEqual(waiting(done), ["N"]);
  assert.deepEqual(held(done), { process: { who: "process" } });
});

test("a handler's published parent is the throw's scope and never the throw, whose frame it runs in", () => {
  const inside = parts({
    elements: [scope("P", "embedded"), start("PS", null, [], "P"), userTask("A", "H", "P"), throwing("T", compensateAll, "P"),
      end("PE", "none", "P"), handlerTask("H", "P")],
    flows: [flow("p0", "PS", "A"), flow("p1", "A", "T"), flow("p2", "T", "PE")],
  });
  const nested = chain([inside.elements[0] as Json], "none", { elements: inside.elements.slice(1), flows: inside.flows });
  assert.deepEqual(parents(nested, [begin, completing("A")])[1], ["T <- P", "H <- P"]);
  const root = chain([userTask("A", "H"), throwing("T", compensateAll)], "none", { elements: [handlerTask("H")], flows: [] });
  assert.deepEqual(parents(root, [begin, completing("A")])[1], ["T <- root", "H <- root"]);
});

test("under the standards reading an Event without inputs enters no frame, under CIB's it does", () => {
  const program = chain([userTask("A", "H"), throwing("T", compensateAll)], "none", { elements: [handlerTask("H")], flows: [] });
  assert.deepEqual(framed(driveFrom(program, [], complete("A"))), ["H"]);
  assert.deepEqual(framed(run(program, [], complete("A"))), ["H", "T"]);
  const waits = chain([catchEvent("T", duration("PT1H"))], "none");
  assert.deepEqual(framed(driveFrom(waits, [])), []);
  assert.deepEqual(framed(run(waits, [])), ["T"]);
});

test("an End Event with inputs ends its path, raising included, and its frame goes with it", () => {
  const endings: readonly (readonly [Json | string, string])[] = [["none", "completed"], [terminateThrow, "terminated"], [raiseError("boom"), "completed"]];
  for (const [record, status] of endings) {
    const outcome = run(chain([], "none"), []);
    assert.equal(committedState(outcome).status, "completed");
    const ended = run(wired({ ...chain([userTask("U")], "none"), elements: [start("S"), userTask("U"), carrying(end("E", record), input("x", str("own")))] }),
      [], complete("U"));
    assert.equal(committedState(ended).status, status, JSON.stringify(record));
    assert.deepEqual(held(ended), {});
  }
});

const receipt = named("receipt", str("r-1"));
const answered: Json = { kind: "effectResult", occurrence: { processInstanceId: instance, elementId: "T", activation: 1 },
  outcome: { kind: "success", outputs: [receipt] } };

test("a Message throw's result value is a local of the throw: its frame's, or the scope's where CIB makes it none", () => {
  const program = (implementation: string | null): Json => chain([throwing("T", messageThrow(implementation)), userTask("N")], "none");
  assert.deepEqual(held(run(program("type"), [], answered)), {});
  assert.deepEqual(held(run(program("class"), [], answered)), { process: { receipt: "r-1" } });
});

test("a Message throw's result value is refused beside another path where the throw has no frame", () => {
  const program = wired({
    ...chain([], "none"),
    elements: [start("S"), gateway("G", "parallel"), throwing("T", messageThrow("class")), end("E"), userTask("U"), end("F")],
    flows: [flow("f1", "S", "G"), flow("f2", "G", "T"), flow("f3", "T", "E"), flow("f4", "G", "U"), flow("f5", "U", "F")],
  });
  assert.deepEqual(run(program, [], answered), { ok: false, failure: { tag: "unsupported", code: "local-variable-beside-path" } });
});
