/**
 * The data dependency of BPMN 2.0.2 §13.5.5 where a run chooses the name `A` writes: a submission, a worker's report, a delivery's
 * own variables and a script's operations carry names no element of the model shows. `B` runs after `A` and reads `x`, which `A`
 * received, so `B`'s handler completes before `A`'s begins. A User Task stands between them, so no path orders the two.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admitLocated, decodeProgram } from "./lean-paired.ts";
import {
  activity, boundary, catchEvent, compensationTrigger, conditionOn, end, externalWork, gateway, hears, link as linked, literalValue, loop, mapping, message, receiveWork, scope, scriptWork, serviceWork, start, text, throwing, throws, userWork, variable,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll, complete, driveFrom, waiting } from "./compensation-support.ts";
import { along, modelOf, user } from "./occurrence-race-witnesses.ts";

const marked: Json = { forCompensation: true, incoming: [], outgoing: [] };
const inScope = (id: string, inside: Json[], env: Json = {}): Json[] => [
  scope(id, "embedded", {}, { compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false })], ...env }),
  start(`${id}s`, null, [], id), ...inside, end(`${id}x`, "none", id), user(`${id}h`, null, marked)];

const sent: Json[] = [{ name: "x", value: { kind: "string", value: "sent" } }];
const occurrence = (element: string): Json => ({ processInstanceId: "I", elementId: element, activation: 1 });
const onM = message({ messageRef: "M", name: text("M") });
const received = (element: string, variables = sent): Json =>
  ({ kind: "deliver", occurrence: occurrence(element), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, variables });
/** What a host answers for the work of `T`: that it succeeded with `outputs`, or a worker's failed attempt that leaves one more. */
const answered = (outputs = sent): Json => ({ kind: "effectResult", occurrence: occurrence("T"), outcome: { kind: "success", outputs } });
const attempted: Json = { kind: "effectResult", occurrence: occurrence("T"), outcome: { kind: "technicalFailure", worker: { retries: 1, variables: sent, locals: [] } } };
/** A Message throw a host performs, whose result may carry values. */
const performed: Json = { message: { payload: { binding: { protocol: "urn:p", operation: "urn:send" }, messageRef: null, operationRef: null, keyed: false, delegateRoot: null, fields: [], payload: [],
  implementation: null, resultVariable: null, properties: [], connector: null } } };
const locals: Json = { localValues: "activityLocals" };
/** A Service Task whose report raises its declared Error where the report's `err` is true, and that report, which also sets `x`. */
const raising = (family: string): Json => {
  const work = externalWork([{ errorRef: "Err", code: "E1", expression: variable("err"), codeVariable: null, messageVariable: null }]) as { service: { payload: { declared: Json } } };
  const declared: Json = { ...work.service.payload.declared, ...(family === "externalTask" ? {} : { family, topic: null }) };
  return { service: { payload: { ...work.service.payload, declared } } };
};
const caught: Json = { boundaries: [boundary("N", { error: { payload: { code: "E1", codeVariable: null, messageVariable: null } } }, { interrupting: true, outgoing: ["N_Ax"] })] };
const raised = answered([{ name: "err", value: { kind: "boolean", value: true } }, ...sent]);
/** A Message whose modeled key is bound to `name`, and one with no key; each delivered with the criterion that `target` holds `sent`. */
const operation: Json = { messageRef: "K", name: text("K"), interfaceRef: "I", operationRef: "O" };
const keyed = (name: string): Json => message({ ...operation, correlation: [{ key: "OrderKey", keyProperties: ["P"], property: "P", value: variable(name) }] });
const matched = (element: string, target: Json, keyless = false): Json => ({ kind: "deliver", occurrence: occurrence(element),
  trigger: { kind: "message", channel: keyless ? { kind: "directMessage", messageId: "K" } : { kind: "operationMessage", messageId: "K", interfaceId: "I", interfaceOperationId: "O" } },
  correlation: [{ target, expected: { kind: "string", value: "sent" } }] });
const byKey: Json = { kind: "processVariable", name: "OrderKey" };
/** A Signal `Go` thrown beside `A` that carries `x`. */
const carrying: Json = { signal: { payload: { ...((throws("Go").signal as Json).payload as Json), payload: [{ copy: { mapping: mapping("x", literalValue({ kind: "string", value: "sent" })) } }] } } };

const installing: Json = { submission: "installsVariables", deliveryVariables: "installs", signalPayload: "variables", scriptTask: "javascript", evaluator: "juel", undeclaredWrite: "atInstanceRoot" };

type Writer = Readonly<{ name: string; inside: Json[]; around?: Json[]; flows?: string; steps: Json[]; options?: Json; ordered?: false }>;
const writers: readonly Writer[] = [
  { name: "a User Task's submission", inside: [user("T", "A")], steps: [complete("T", 1, [["x", { kind: "string", value: "sent" }]])] },
  { name: "a Message catch's delivery", inside: [catchEvent("T", onM, [], "A")], steps: [received("T")] },
  { name: "a Signal catch's delivery", inside: [catchEvent("T", hears("Go"), [], "A")], around: [gateway("F", "parallel"), user("G"), throwing("Gt", carrying), end("Gx")],
    flows: "S>F F>A F>G G>Gt Gt>Gx", steps: [complete("G")] },
  { name: "a Receive Task's delivery", inside: [activity("T", receiveWork({ messageRef: "M", name: text("M") }), {}, "A")], steps: [received("T")] },
  { name: "the delivery of a Message boundary Event on a Receive Task", inside: [
    activity("T", receiveWork({ messageRef: "N", name: text("N") }), { boundaries: [boundary("C", onM, { interrupting: true, outgoing: ["C_Ax"] })] }, "A")], flows: "C>Ax", steps: [received("C")] },
  { name: "a script's operation", inside: [activity("T", scriptWork(), {}, "A")], steps: [{ kind: "effectResult", occurrence: occurrence("T"),
    outcome: { kind: "success", outputs: [], operations: [{ kind: "set", ...(sent[0] as Json) }] } }] },
  { name: "an external task's worker's result", inside: [activity("T", externalWork(), {}, "A")], steps: [answered()], options: locals },
  { name: "what an external task's worker reports with a failed attempt", inside: [activity("T", externalWork(), {}, "A")], steps: [attempted, answered([])],
    options: { technicalFailure: "incident" } },
  { name: "a result of a Service Task that has no frame to keep it in", inside: [activity("T", serviceWork(), {}, "A")], steps: [answered()], options: locals },
  { name: "a result of a Service Task whose frame keeps it", inside: [activity("T", serviceWork(), { inputs: [mapping("own", variable("x"))] }, "A")], steps: [answered()], options: locals, ordered: false },
  { name: "a result of a Message throw that has no frame to keep it in", inside: [throwing("T", performed, "A")], steps: [answered()], options: { ...locals, messageThrowForms: "cibForms" } },
  ...["externalTask", "javaClass"].flatMap((family): Writer[] => [
    { name: `a report of a Service Task (${family}) that raises its declared Error`, inside: [activity("T", raising(family), caught, "A")], flows: "N>Ax", steps: [raised] },
    { name: `a report of a Service Task (${family}) with a frame that raises its declared Error`, inside: [activity("T", raising(family), { ...caught, inputs: [mapping("own", variable("x"))] }, "A")],
      flows: "N>Ax", steps: [raised] },
  ]),
  { name: "a Message catch whose delivery carries no variables under the profile", inside: [catchEvent("T", onM, [], "A")], steps: [received("T", [])],
    options: { deliveryVariables: "mappedOnly" }, ordered: false },
];

for (const { name, inside, around = [], flows = "", steps, options = {}, ordered = true } of writers) {
  test(`${ordered ? "the reader's handler first" : "both handlers at once"}: ${name}`, () => {
    const model = modelOf([start("S"), ...inScope("A", inside), ...around, user("P"), ...inScope("B", [], { outputs: [mapping("saved", variable("x"))] }), user("V"), throwing("Q", compensateAll), end("E")],
      along(`${around.length === 0 ? "S>A " : ""}A>P P>B B>V V>Q Q>E As>T T>Ax Bs>Bx ${flows}`.trim()), ["saved", "x"]);
    const json: Json = { ...model, options: { ...(model.options as Json), branchSchedule: "declarationDepthFirst", ...installing, ...options } };
    const decoded = decodeProgram(json);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.equal(admitLocated(decoded.value), null);
    const outcome = driveFrom(json, [{ name: "x", value: { kind: "string", value: "before" } }], ...steps, complete("P"), complete("V"));
    assert.deepEqual(waiting(outcome), ordered ? ["Bh"] : ["Ah", "Bh"]);
  });
}

// `B` reads what `A` wrote only as its Message is delivered, through the key the model binds. What a caller names to select the recipient is no
// data dependency of `B` (§13.5.5): no part of the model refers to it, and `B` is given none of it.
type Reader = Readonly<{ name: string; inside: Json[]; flows?: string; steps: Json[]; api?: true; ordered?: false }>;
const byName: Json = { kind: "processVariable", name: "x" };
const direct = message({ messageRef: "K", name: text("K") });
const readers: readonly Reader[] = [
  { name: "a Message catch's modeled key", inside: [catchEvent("T", keyed("x"), [], "B")], steps: [matched("T", byKey)] },
  { name: "a Message catch's modeled key, bound to another name", inside: [catchEvent("T", keyed("y"), [], "B")], steps: [matched("T", byKey)], ordered: false },
  { name: "the criteria of a Message catch's delivery", inside: [catchEvent("T", direct, [], "B")], steps: [matched("T", byName, true)], api: true, ordered: false },
  { name: "the criteria of a Receive Task's delivery", inside: [activity("T", receiveWork({ messageRef: "K", name: text("K") }), {}, "B")], steps: [matched("T", byName, true)], api: true, ordered: false },
  { name: "the criteria of a Message boundary Event's delivery", inside: [activity("T", userWork(), { boundaries: [boundary("N", direct, { interrupting: true, outgoing: ["N_Bx"] })] }, "B")],
    flows: "N>Bx", steps: [matched("N", byName, true)], api: true, ordered: false },
];
for (const { name, inside, flows = "", steps, api = false, ordered = true } of readers) {
  test(`${ordered ? "the reader's handler first" : "both handlers at once"}: ${name}`, () => {
    const model = modelOf([start("S"), ...inScope("A", [], { outputs: [mapping("x", literalValue({ kind: "string", value: "sent" }))] }), user("P"), ...inScope("B", inside), user("V"), throwing("Q", compensateAll), end("E")],
      along(`S>A A>P P>B B>V V>Q Q>E As>Ax Bs>T T>Bx ${flows}`.trim()), ["x", "y"]);
    const json: Json = { ...model, options: { ...(model.options as Json), branchSchedule: "declarationDepthFirst", messageCorrelation: api ? "apiCriteria" : "modeledKey" } };
    const decoded = decodeProgram(json);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.equal(admitLocated(decoded.value), null);
    const outcome = driveFrom(json, [{ name: "x", value: { kind: "string", value: "before" } }, { name: "y", value: { kind: "string", value: "sent" } }], complete("P"), ...steps, complete("V"));
    assert.deepEqual(waiting(outcome), ordered ? ["Bh"] : ["Ah", "Bh"]);
  });
}

// `N`, a boundary Event of `A`, leads to `B`, whose Message may write every name. `B`'s handler completes before `A`'s begins, for the
// Event (§13.5.5). The data ask for the reverse only where `A` may have read after `B` wrote; then no order serves both, and the run
// refuses the trigger (`compensation-dependency-cycle`, CIB-INT-0047) and never takes one of the two orders for right. Admission refuses an
// `A` that may begin again itself, since `B`'s record does not show which of its rounds the Event occurred in.
type Host = Readonly<{ name: string; env: Json; waits?: readonly [Json, Json]; options?: Json; interrupting?: true; again?: true; rounds?: true; between?: "Activity" | "Link"; cycle: boolean }>;
const entered: Json = { inputs: [mapping("own", variable("x"))] };
const hosts: readonly Host[] = [
  { name: "reads the value only as it begins", env: entered, cycle: false },
  { name: "reads the value only as it begins, with another compensable Activity on the way", env: entered, between: "Activity", cycle: false },
  { name: "reads the value only as it begins, with a Link on the way", env: entered, between: "Link", cycle: false },
  { name: "reads the value as it completes too", env: { ...entered, outputs: [mapping("saved", variable("x"))] }, cycle: true },
  { name: "reads the value as it begins and in the key its Message is matched with", env: entered, waits: [catchEvent("T", keyed("x"), [], "A"), matched("T", byKey)], cycle: true },
  { name: "waits for a Message a caller matches by the value", env: {}, waits: [catchEvent("T", direct, [], "A"), matched("T", byName, true)], options: { messageCorrelation: "apiCriteria" }, cycle: false },
  { name: "reads the value only as it begins, and begins again after the write", env: entered, again: true, cycle: true },
  { name: "reads the value as each of its instances begins", env: { ...entered, multiInstance: loop({ mode: "sequential", count: { cardinality: { count: { literal: { value: { kind: "integer", value: 2 } } } } }, inputDataItem: null, outputDataItem: null }) }, rounds: true, cycle: true },
  { name: "would read the value as it completes, had the Event not ended it", env: { outputs: [mapping("saved", variable("x"))] }, interrupting: true, cycle: false },
];
const ambiguous = { code: "compensation.dependency.boundary", element: "B", related: [], property: null };
const cycle = { tag: "unsupported", code: "compensation-dependency-cycle" };
for (const { name, env, waits = [user("T", "A"), complete("T")], options = {}, interrupting = false, again = false, rounds = false, between = null, cycle: contradicts } of hosts) {
  test(`${contradicts ? "no order serves the Event and the data" : "the led Activity's handler first"}: an Activity whose boundary Event leads to a writer ${name}`, () => {
    const attached = [boundary("Ab", compensationTrigger, { interrupting: false }), boundary("N", hears("Go"), { interrupting, outgoing: [between === null ? "N_B" : "N_D"] })];
    const model = modelOf([start("S"), gateway("F", "parallel"), ...inScope("A", [waits[0]], { boundaries: attached, ...env }), user("G"), throwing("Gt", throws("Go")), end("Gx"),
      ...inScope("B", [catchEvent("C", onM, [], "B")]), ...(between === "Activity" ? inScope("D", []) : between === "Link" ? [linked("D", "linkThrow", "L"), linked("Dc", "linkCatch", "L")] : []), end("Be"), user("W"), end("We"), user("V"), throwing("Q", compensateAll), end("E"),
      ...(again ? [gateway("X", { exclusive: { candidates: ["X_A"], default: "X_W" } })] : [])],
    [...along(`S>F F>A F>G G>Gt Gt>Gx F>V As>T T>Ax ${between === "Activity" ? "N>D D>B Ds>Dx" : between === "Link" ? "N>D Dc>B" : "N>B"} Bs>C C>Bx B>Be ${again ? "A>X X>W" : "A>W"} W>We V>Q Q>E`),
      ...(again ? [{ id: "X_A", source: "X", target: "A", condition: { simpleBoolean: { body: { stringEquals: { name: "x", value: "sent" } } } }, immediate: true, listeners: [] }] : [])], ["own", "saved", "x"]);
    const json: Json = { ...model, options: { ...(model.options as Json), branchSchedule: "declarationDepthFirst", ...installing, ...(again ? { evaluator: "simpleBoolean" } : {}), ...(rounds ? { multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt" } : {}), ...options } };
    const decoded = decodeProgram(json);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(admitLocated(decoded.value), again ? ambiguous : null);
    const outcome = driveFrom(json, [{ name: "x", value: { kind: "string", value: "before" } }], complete("G"), received("C"),
      ...(interrupting ? [] : [waits[1]]), ...(again || rounds ? [complete("T", 2)] : []), complete("V"));
    if (contradicts) assert.deepEqual(outcome, { ok: false, failure: cycle });
    else assert.deepEqual(waiting(outcome).filter((id) => id.endsWith("h")), ["Bh"]);
  });
}

// The same Event, which never occurs: `B`, a Sub-Process without a handler that keeps `C`'s record, runs beside `A` and writes `x`, which `A` reads.
// Its record cannot show which way led to it, so admission refuses it as it does an Activity with a handler. The run, asked all the same, takes no order.
for (const attachedToo of [true, false]) {
  test(`a boundary Event that never occurs does not turn the order of the data around: ${attachedToo ? "with" : "without"} the Event`, () => {
    const led = attachedToo ? [boundary("N", hears("Go"), { interrupting: false, outgoing: ["N_B"] })] : [];
    const model = modelOf([start("S"), gateway("F", "parallel"),
      ...inScope("A", [user("T", "A")], { boundaries: [boundary("Ab", compensationTrigger, { interrupting: false }), ...led], outputs: [mapping("saved", variable("x"))] }),
      scope("B", "embedded", {}, { outputs: [mapping("x", literalValue({ kind: "string", value: "sent" }))] }), start("Bs", null, [], "B"),
      activity("C", userWork(), { compensationHandlers: ["Ch"], boundaries: [boundary("Cb", compensationTrigger, { interrupting: false })] }, "B"), user("Ch", "B", marked), end("Bx", "none", "B"),
      end("Be"), user("V"), throwing("Q", compensateAll), end("E")],
    along(`S>F F>A F>B As>T T>Ax Bs>C C>Bx B>Be ${attachedToo ? "N>B " : ""}A>V V>Q Q>E`), ["saved", "x"]);
    const json: Json = { ...model, options: { ...(model.options as Json), branchSchedule: "declarationDepthFirst", implicitCompensation: "everySubProcess" } };
    const decoded = decodeProgram(json);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(admitLocated(decoded.value), attachedToo ? ambiguous : null);
    const outcome = driveFrom(json, [{ name: "x", value: { kind: "string", value: "before" } }], complete("C"), complete("T"), complete("V"));
    if (attachedToo) assert.deepEqual(outcome, { ok: false, failure: cycle });
    else assert.deepEqual(waiting(outcome).filter((id) => id.endsWith("h")), ["Ah"]);
  });
}

// A flow enters the catching Link too, which passes its token on as CIB does (CIB-EXT-0056): `B` begins before `A`, by a way no Event of `A` leads.
test("a flow into the catching Link lets the writer begin before the reader, whose dependency stands", () => {
  const model = modelOf([start("S"), gateway("F", "parallel"), user("P"),
    ...inScope("A", [user("T", "A")], { boundaries: [boundary("Ab", compensationTrigger, { interrupting: false }), boundary("N", hears("Go"), { interrupting: false, outgoing: ["N_D"] })], ...entered }),
    linked("D", "linkThrow", "L"), linked("Dc", "linkCatch", "L"),
    scope("B", "embedded", {}, { outputs: [mapping("x", literalValue({ kind: "string", value: "sent" }))] }), start("Bs", null, [], "B"),
    activity("C", userWork(), { compensationHandlers: ["Ch"], boundaries: [boundary("Cb", compensationTrigger, { interrupting: false })] }, "B"), user("Ch", "B", marked), end("Bx", "none", "B"),
    end("Be"), user("V"), throwing("Q", compensateAll), end("E")],
  along("S>F F>P P>A F>Dc N>D Dc>B As>T T>Ax Bs>C C>Bx B>Be A>V V>Q Q>E"), ["own", "x"]);
  const json: Json = { ...model, options: { ...(model.options as Json), branchSchedule: "declarationDepthFirst", implicitCompensation: "everySubProcess", linkCatchInflow: "passesOn" } };
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(admitLocated(decoded.value), ambiguous);
  const outcome = driveFrom(json, [{ name: "x", value: { kind: "string", value: "before" } }], complete("C"), complete("P"), complete("T"), complete("V"));
  assert.deepEqual(outcome, { ok: false, failure: cycle });
});

test("refused: a writer two ways lead to, one from a boundary Event of a Sub-Process that keeps records without a handler", () => {
  for (const attached of [true, false]) {
    const model = modelOf([start("S"), gateway("F", "parallel"),
      scope("A", "embedded", {}, { boundaries: attached ? [boundary("N", hears("Go"), { interrupting: false, outgoing: ["N_B"] })] : [] }), start("As", null, [], "A"),
      activity("C", userWork(), { compensationHandlers: ["Ch"], boundaries: [boundary("Cb", compensationTrigger, { interrupting: false })] }, "A"), user("Ch", "A", marked), end("Ax", "none", "A"),
      ...inScope("B", []), end("Be"), user("V"), throwing("Q", compensateAll), end("E")],
    along(`S>F F>A F>B ${attached ? "N>B " : ""}As>C C>Ax Bs>Bx B>Be A>V V>Q Q>E`), []);
    const decoded = decodeProgram({ ...model, options: { ...(model.options as Json), branchSchedule: "declarationDepthFirst", implicitCompensation: "everySubProcess" } });
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(admitLocated(decoded.value), attached ? ambiguous : null);
  }
});

// `A` runs again after a round in which its Event led to `B`. `B`'s record shows that the Event occurred, but not in which round, so the
// second round's record, whose Event never occurred, would wait for `B`'s handler too.
test("refused: an Activity that a boundary Event of a Sub-Process that may run again leads to", () => {
  for (const again of [true, false]) {
    const model = modelOf([start("S"), ...inScope("A", [user("T", "A")],
      { boundaries: [boundary("Ab", compensationTrigger, { interrupting: false }), boundary("N", hears("Go"), { interrupting: false, outgoing: ["N_B"] })] }), ...inScope("B", []), end("Be"),
    user("V"), ...(again ? [gateway("X", { exclusive: { candidates: ["X_A"], default: "X_Q" } })] : []), throwing("Q", compensateAll), end("E")],
    along(`S>A As>T T>Ax N>B Bs>Bx B>Be A>V ${again ? "V>X X>A X>Q" : "V>Q"} Q>E`), ["again"]);
    const json: Json = again ? conditionOn(model, "X_A", { simpleBoolean: { body: { isPresent: { name: "again" } } } }) : model;
    const decoded = decodeProgram({ ...json, options: { ...(json.options as Json), branchSchedule: "declarationDepthFirst" } });
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(admitLocated(decoded.value), again ? ambiguous : null);
  }
});
