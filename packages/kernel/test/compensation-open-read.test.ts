/**
 * A value read from work that is still open (BPMN 2.0.2 §13.5.5, R-73). `A` writes `x` and stays open, or may, while `B` reads `x` and
 * completes. `B`'s handler then has to complete before `A`'s begins, yet the records say `A` completed last. So admission refuses the
 * pair (`compensation.dependency.whileOpen`), in every way an occurrence can stay open after an inner write. Each program runs too,
 * without admission: a refused one begins `A`'s handler at once, and an admitted one only `B`'s.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admitLocated, decodeProgram } from "./lean-paired.ts";
import {
  activity, boundary, callWork, catchEvent, compensationTrigger, conditionOn, end, eventEnvelope, eventSubProcess, externalWork, gateway, hears, literalValue, loop, mapping, message, scope, start,
  text as literal, throwing, throws, userWork, variable, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll, complete, driveFrom, waiting } from "./compensation-support.ts";
import { rootValue } from "./decision-support.ts";
import { along, callOf, modelOf, present, processOf, user } from "./occurrence-race-witnesses.ts";

const marked: Json = { forCompensation: true, incoming: [], outgoing: [] };
const compensable = (id: string, boundaries: Json[] = []): Json =>
  ({ compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false }), ...boundaries] });
const text = (value: string): Json => ({ kind: "string", value });
const inScope = (id: string, inside: Json[], parent: string | null, env: Json = {}, kind: Json | string = "embedded", trigger: Json | string | null = null): Json[] =>
  [scope(id, kind, {}, env, parent), start(`${id}s`, trigger, [], id), ...inside, end(`${id}x`, "none", id)];
/** `R` writes `x` in the Scope `parent`. */
const writing = (parent: string): Json[] => writer("R", "x", "made", parent)[0];
const written = writer("R", "x", "made")[1];
const instances = (mode = "parallel"): Json => ({ multiInstance: loop({ mode, outputDataItem: null }) });
const submits = (id: string, activation = 1): Json => complete(id, activation, [["x", text("made")]]);

type Way = Readonly<{
  name: string;
  /** `A` itself, by default a compensable Sub-Process around `inside`. */
  inside?: Json[];
  subject?: Json[];
  boundaries?: Json[];
  /** Beside `A` and `B`, with their flows; `flows` also holds those inside `A`. */
  around?: Json[];
  flows: string;
  extra?: Json[];
  processes?: ReturnType<typeof processOf>[];
  /** What leads to `B`, the User Task `W` by default. */
  leads?: string;
  /** What completes after `U` has begun `A`, in this order, before `V`. */
  steps: Json[];
  refused: boolean;
  /** More of `A`'s envelope, and its handler where that is not `Ah`. */
  env?: Json;
  handler?: string;
  /** What `B` reads `x` with, in place of its output, and the flows to it. */
  reader?: Readonly<{ inside: Json[]; flows: string }>;
  /** Whether both handlers begin, since `B` never reads what `A` writes. */
  unread?: true;
  /** Whether `A`'s handler begins alone, since `A` reads what instances run over. */
  alone?: true;
  /** The schedules admission does not refuse for another reason, both by default. */
  schedules?: string[];
  /** Beside the schedule; `submission = outputSet` by default. */
  options?: Json;
}>;

const depthFirst = ["declarationDepthFirst"];
const signalled = { around: [user("G"), throwing("Gt", throws("Go")), end("Gx")], flows: "F>G G>Gt Gt>Gx" };
const submitting = { schedules: depthFirst, options: { submission: "installsVariables", deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot" } };
const onM = message({ messageRef: "M", name: { literal: { value: "M" } } });
const ending = message({ messageRef: "K", name: { literal: { value: "K" } } });
/** A Message whose modeled key is bound to `x`, and the delivery to `C` that names `made` for `name`. */
const keyed = message({ messageRef: "K", name: { literal: { value: "K" } }, interfaceRef: "I", operationRef: "O", correlation: [{ key: "OrderKey", keyProperties: ["P"], property: "P", value: variable("x") }] });
const matched = (name: string, channel: Json): Json => ({ kind: "deliver", occurrence: { processInstanceId: "I", elementId: "C", activation: 1 }, trigger: { kind: "message", channel },
  correlation: [{ target: { kind: "processVariable", name }, expected: text("made") }] });
const received = (element: string, values: [string, Json][]): Json => ({ kind: "deliver", occurrence: { processInstanceId: "I", elementId: element, activation: 1 },
  trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, variables: values.map(([name, value]) => ({ name, value })) });
/** What a host answers for `element`'s work: that it succeeded, or a worker's failed attempt that reports `x` and leaves one more. */
const answered = (element: string, failed = false): Json => ({ kind: "effectResult", occurrence: { processInstanceId: "I", elementId: element, activation: 1 },
  outcome: failed ? { kind: "technicalFailure", worker: { retries: 1, variables: [{ name: "x", value: text("made") }], locals: [] } } : { kind: "success", outputs: [] } });
const jobFires = (element: string): Json => ({ kind: "timerFire", logicalTimeMs: 0, occurrence: { processInstanceId: "I", elementId: element, activation: 1, role: "job" } });
const incidents = { schedules: depthFirst, options: { technicalFailure: "incident" } };
/** A Call of `L`, which throws an Escalation nothing catches before its User Task: the Call writes `x` as it passes the Escalation on, and again as it completes. */
const calling = (id: string, env: Json, parent: string | null): Json => activity(id, callWork({ calledElement: literal("L"), outputs: [mapping("x", literalValue(text("made")))] }), env, parent);
const called = { processes: [processOf("L", [start("LS"), throwing("LX", { escalation: { payload: { code: "X" } } }), user("LU"), end("LE")], "LS>LX LX>LU LU>LE")],
  schedules: depthFirst, options: { raisedCallOutputs: "atCalledRoot" } };
const inCall = (call: string, element: string): Json => ({ ...complete(element), occurrence: { processInstanceId: call, elementId: element, activation: 1 } });
const ways: readonly Way[] = [
  { name: "a worker that reports the value with a failed attempt and goes on", subject: [activity("A", externalWork(), compensable("A"))], flows: "",
    steps: [answered("A", true), complete("W"), answered("A")], refused: true, ...incidents },
  { name: "a worker inside it that reports the value with a failed attempt and goes on", inside: [activity("T", externalWork(), {}, "A")], flows: "As>T T>Ax",
    steps: [answered("T", true), complete("W"), answered("T")], refused: true, ...incidents },
  { name: "a worker whose failed attempt reports nothing under the profile", inside: [activity("T", externalWork(), {}, "A")], flows: "As>T T>Ax",
    steps: [complete("W"), answered("T")], refused: false, schedules: depthFirst, unread: true },
  { name: "a Call that writes its outputs as it passes an Escalation on, and goes on", subject: [calling("A", compensable("A"), null)], flows: "",
    steps: [complete("W"), inCall("call:1:I:1:A:1", "LU")], refused: true, ...called },
  { name: "a Call inside it that writes its outputs as it passes an Escalation on, and goes on", inside: [calling("K", {}, "A")], flows: "As>K K>Ax",
    steps: [complete("W"), inCall("call:1:I:1:K:1", "LU")], refused: true, ...called },
  { name: "a job after the write, of the element that writes", inside: writer("R", "x", "made", "A", { asyncAfter: true })[0], flows: "As>R R>Ax", extra: written,
    steps: [complete("W"), jobFires("R")], refused: true },
  { name: "a job before the element after the write", inside: [...writing("A"), activity("T", "manual", { asyncBefore: true }, "A")], flows: "As>R R>T T>Ax", extra: written,
    steps: [complete("W"), jobFires("T")], refused: true, alone: true },
  { name: "a job of its own after it, which its record goes ahead of", inside: writing("A"), env: { asyncAfter: true }, flows: "As>R R>Ax", extra: written,
    steps: [jobFires("A"), complete("W")], refused: false },
  { name: "a token that waits after the write at a Parallel join until an Event Sub-Process ends it",
    inside: [activity("T", userWork(), { boundaries: [boundary("N", onM, { interrupting: true, outgoing: ["N_P"] }, [mapping("x", variable("payload"))])] }, "A"), gateway("P", "parallel", {}, "A"),
      ...inScope("K", [], "A", {}, eventSubProcess(ending, true), ending)], flows: "As>T T>P N>P P>Ax Ks>Kx",
    steps: [{ ...received("N", []), payload: text("made") }, complete("W"), { ...received("Ks", []), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "K" } } }], refused: true },
  { name: "a compensation handler of its own, an Event Sub-Process, which cannot run while it is open", handler: "K",
    inside: [user("T", "A"), user("Kt", "K"), ...inScope("K", [], "A", marked, eventSubProcess(compensationTrigger, true), compensationTrigger)], flows: "As>T T>Ax Ks>Kt Kt>Kx",
    steps: [submits("T"), complete("W")], refused: false, ...submitting },
  { name: "a job of the boundary Event that catches the value", inside: [activity("T", userWork(), { boundaries: [boundary("N", onM, { interrupting: true, outgoing: ["N_Ax"], envelope: eventEnvelope({ asyncAfter: true }) }, [mapping("x", variable("payload"))])] }, "A")], flows: "As>T T>Ax N>Ax",
    steps: [{ ...received("N", []), payload: text("made") }, complete("W"), jobFires("N")], refused: true },
  { name: "a job of the boundary Event that catches the value, which no flow leaves", options: { eventOutflow: "endsPath" }, schedules: depthFirst, inside: [activity("T", userWork(), { boundaries: [boundary("N", onM, { interrupting: true, outgoing: [], envelope: eventEnvelope({ asyncAfter: true }) }, [mapping("x", variable("payload"))])] }, "A")], flows: "As>T T>Ax",
    steps: [{ ...received("N", []), payload: text("made") }, complete("W"), jobFires("N")], refused: true },
  ...([["with a job, which no flow leaves", true], ["which no flow leaves", false]] as const).flatMap(([kind, job]): Way[] => {
    const attached = { boundaries: [boundary("N", onM, { interrupting: false, outgoing: [], envelope: eventEnvelope({ asyncAfter: job }) })] };
    const after = { extra: written, options: { eventOutflow: "endsPath" }, schedules: depthFirst, refused: job };
    const steps = [received("N", []), complete("T"), complete("W"), ...(job ? [jobFires("N")] : [])];
    return [
      { name: `a non-interrupting boundary Event ${kind}, of a step before the one that writes`, inside: [activity("T", userWork(), attached, "A"), ...writing("A")], flows: "As>T T>R R>Ax", steps, ...after },
      { name: `a non-interrupting boundary Event ${kind}, of a step before the Sub-Process that writes`, inside: [activity("T", userWork(), attached, "A"), ...inScope("M", writing("M"), "A")],
        flows: "As>T T>M M>Ax Ms>R R>Mx", steps, ...after },
    ];
  }),
  { name: "an interrupting boundary Event that catches the value", inside: [activity("T", userWork(), { boundaries: [boundary("N", onM, { interrupting: true, outgoing: ["N_Ax"] }, [mapping("x", variable("payload"))])] }, "A")], flows: "As>T T>Ax N>Ax",
    steps: [{ ...received("N", []), payload: text("made") }, complete("W")], refused: false },
  { name: "a wait after the write", inside: [...writing("A"), user("T", "A")], flows: "As>R R>T T>Ax", extra: written, steps: [complete("W"), complete("T")], refused: true },
  { name: "a wait beside the write", inside: [gateway("P", "parallel", {}, "A"), user("I", "A"), ...writing("A"), user("T", "A")], flows: "As>P P>I I>R R>Ax P>T T>Ax", extra: written,
    steps: [complete("I"), complete("W"), complete("T")], refused: true },
  { name: "a wait of a called process after the write", inside: [...writing("A"), callOf("L1", "L", {}, "A")], flows: "As>R R>L1 L1>Ax", extra: written,
    processes: [processOf("L", [start("LS"), user("LU"), end("LE")], "LS>LU LU>LE")],
    steps: [complete("W"), { ...complete("LU"), occurrence: { processInstanceId: "call:1:I:2:L1:1", elementId: "LU", activation: 1 } }], refused: true },
  { name: "a Compensation throw that waits for a handler after the write",
    inside: [...inScope("K", [], "A", compensable("K")), user("Kh", "A", marked), ...writing("A"), throwing("Kq", compensateAll, "A")],
    flows: "As>K K>R R>Kq Kq>Ax Ks>Kx", extra: written, steps: [complete("W"), complete("Kh")], refused: true },
  { name: "instances around the write", inside: inScope("M", [user("T", "M"), ...writing("M")], "A", instances()), flows: "As>M M>Ax Ms>T T>R R>Mx", extra: written,
    steps: [complete("T"), complete("W"), complete("T", 2)], refused: true, alone: true },
  { name: "a non-interrupting boundary Event that leads to the write",
    inside: [activity("T", userWork(), { boundaries: [boundary("N", hears("Go"), { interrupting: false, outgoing: ["N_R"] })] }, "A"), ...writing("A")],
    around: signalled.around, flows: `As>T T>Ax N>R R>Ax ${signalled.flows}`, extra: written, steps: [complete("G"), complete("W"), complete("T")], refused: true, schedules: depthFirst },
  { name: "a non-interrupting Event Sub-Process that writes",
    inside: [user("T", "A"), ...inScope("K", writing("K"), "A", {}, eventSubProcess(hears("Go"), false), hears("Go"))],
    around: signalled.around, flows: `As>T T>Ax Ks>R R>Kx ${signalled.flows}`, extra: written, steps: [complete("G"), complete("W"), complete("T")], refused: true, schedules: depthFirst },
  { name: "a boundary Event of its own that leads to the reader", inside: [...writing("A"), throwing("Z", throws("Go"), "A")],
    boundaries: [boundary("N", hears("Go"), { interrupting: false, outgoing: ["N_M"] })], around: [activity("M", "manual"), user("W"), end("Wx")], leads: "N>M M>B F>W W>Wx",
    flows: "As>R R>Z Z>Ax", extra: written, steps: [complete("W")], refused: true, schedules: depthFirst },
  { name: "a second User Task after the one that submits the value", inside: [user("T", "A"), user("T2", "A")], flows: "As>T T>T2 T2>Ax",
    steps: [submits("T"), complete("W"), complete("T2")], refused: true, ...submitting },
  { name: "parallel instances of the User Task that submits the value", inside: [activity("T", userWork(), instances(), "A")], flows: "As>T T>Ax",
    steps: [submits("T"), complete("W"), complete("T", 2)], refused: true, alone: true, ...submitting },
  { name: "sequential instances of the User Task that submits the value", inside: [activity("T", userWork(), instances("sequential"), "A")], flows: "As>T T>Ax",
    steps: [submits("T"), complete("W"), complete("T", 2)], refused: true, alone: true, ...submitting },
  { name: "a User Task whose submission meets a condition that leads to the reader", inside: [user("T", "A")], flows: "As>T T>Ax", around: [catchEvent("C", present("go"))], leads: "F>C C>B",
    steps: [complete("T", 1, [["go", text("now")], ["x", text("made")]])], refused: true, ...submitting },
  { name: "a Message catch whose delivery meets a condition that leads to the reader", inside: [catchEvent("T", onM, [], "A")], flows: "As>T T>Ax", around: [catchEvent("C", present("go"))], leads: "F>C C>B",
    steps: [received("T", [["go", text("now")], ["x", text("made")]])], refused: true, ...submitting },
  { name: "a Message its own boundary catches beside it", inside: [user("T", "A")], boundaries: [boundary("N", onM, { interrupting: false, outgoing: ["N_Nx"] })], around: [end("Nx")], flows: "As>T T>Ax N>Nx",
    steps: [received("N", [["x", text("made")]]), complete("W"), complete("T")], refused: true, ...submitting },
  { name: "instances of its own, one User Task each", subject: [activity("A", userWork(), { ...compensable("A"), ...instances() })], flows: "",
    steps: [submits("A"), complete("W"), complete("A", 2)], refused: true, alone: true, ...submitting },
  { name: "a service whose report raises its declared Error, and a wait after it",
    inside: [activity("T", externalWork([{ errorRef: "Err", code: "E1", expression: variable("err"), codeVariable: null, messageVariable: null }]), { boundaries: [
      boundary("N", { error: { payload: { code: "E1", codeVariable: null, messageVariable: null } } }, { interrupting: true, outgoing: ["N_I"] })] }, "A"), user("I", "A")], flows: "As>T T>I N>I I>Ax",
    steps: [{ kind: "effectResult", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, outcome: { kind: "success", outputs: [{ name: "err", value: { kind: "boolean", value: true } }, { name: "x", value: text("made") }] } },
      complete("W"), complete("I")], refused: true, schedules: depthFirst, options: { evaluator: "juel", undeclaredWrite: "atInstanceRoot" } },
  { name: "a wait after the write, beside a reader whose Message's key is the value", inside: [...writing("A"), user("T", "A")], flows: "As>R R>T T>Ax", extra: written, reader: { inside: [catchEvent("C", keyed, [], "B")], flows: "Bs>C C>Bx" },
    steps: [complete("W"), matched("OrderKey", { kind: "operationMessage", messageId: "K", interfaceId: "I", interfaceOperationId: "O" }), complete("T")], refused: true },
  { name: "a wait after the write, beside an Activity whose Message a caller matches by the value", inside: [...writing("A"), user("T", "A")], flows: "As>R R>T T>Ax", extra: written, reader: { inside: [catchEvent("C", ending, [], "B")], flows: "Bs>C C>Bx" },
    steps: [complete("W"), matched("x", { kind: "directMessage", messageId: "K" }), complete("T")], refused: false, unread: true, schedules: depthFirst, options: { messageCorrelation: "apiCriteria" } },
  { name: "nothing after the write", inside: writing("A"), flows: "As>R R>Ax", extra: written, steps: [complete("W")], refused: false },
  { name: "nothing after the User Task that submits the value", inside: [user("T", "A")], flows: "As>T T>Ax", steps: [submits("T"), complete("W")], refused: false, ...submitting },
];

const program = (way: Way, schedule: string): Json => {
  const model = modelOf([start("S"), gateway("F", "parallel"), user("U"), ...(way.leads === undefined ? [user("W")] : []), gateway("J", "parallel"), user("V"), throwing("Q", compensateAll), end("E"),
    ...(way.subject ?? inScope("A", way.inside ?? [], null, { ...compensable("A", way.boundaries ?? []), ...way.env, ...(way.handler === undefined ? {} : { compensationHandlers: [way.handler], boundaries: [] }) })),
    ...inScope("B", way.reader?.inside ?? [], null, { ...compensable("B"), ...(way.reader === undefined ? { outputs: [mapping("saved", variable("x"))] } : {}) }), ...(way.handler === undefined ? [user("Ah", null, marked)] : []), user("Bh", null, marked),
    ...(way.around ?? []), ...(way.processes ?? []).flatMap(({ elements }) => elements)],
  [...along(`S>F F>U U>A ${way.leads ?? "F>W W>B"} ${way.reader?.flows ?? "Bs>Bx"} A>J B>J J>V V>Q Q>E ${way.flows} ${(way.processes ?? []).map(({ flows }) => flows).join(" ")}`.trim().replace(/\s+/g, " ")), ...(way.extra ?? [])],
  ["items", "saved", "x"], (way.processes ?? []).map(({ process }) => process));
  return { ...model, options: { ...(model.options as Json), submission: "outputSet", ...way.options, branchSchedule: schedule } };
};
const initial: Json[] = [{ name: "items", value: { kind: "list", value: [text("one"), text("two")] } }, { name: "x", value: text("before") }];

for (const way of ways) {
  for (const schedule of way.schedules ?? ["declarationDepthFirst", "orderInvariant"]) {
    test(`${way.refused ? "refused, since the writer's handler begins too early" : way.unread ? "admitted, no order between the handlers" : "admitted, the reader's handler first"}: ${way.name}, ${schedule}`, () => {
      const model = program(way, schedule);
      const decoded = decodeProgram(model);
      assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
      assert.deepEqual(admitLocated(decoded.value), way.refused ? { code: "compensation.dependency.whileOpen", element: "A", related: ["B"], property: null } : null);
      const outcome = driveFrom(model, initial, complete("U"), ...way.steps, complete("V"));
      assert.deepEqual(waiting(outcome), way.alone ? ["Ah"] : way.refused || way.unread ? ["Ah", "Bh"] : ["Bh"]);
    });
  }
}

// The open task in a variable command is an address and no author (CIB-EXT-0079): `B` reads what the command set at `A`, and no handler
// waits for the other, also where the value is a draft of `A`'s own, which §13.5.5 would order and the command cannot tell. The same value
// reported as `A`'s result, before `B` runs, does order them.
const handed = (options: Json, schedule: string, ...steps: Json[]): ReturnType<typeof driveFrom> => {
  const model = program({ name: "", subject: [activity("A", userWork(), compensable("A"))], flows: "", steps: [], refused: false, options }, schedule);
  const decoded = decodeProgram(model);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admitLocated(decoded.value), null);
  return driveFrom(model, initial, complete("U"), ...steps);
};
const commanded: Json = { kind: "command", occurrence: { processInstanceId: "I", elementId: "A", activation: 1 }, action: { kind: "setVariables", values: [{ name: "x", value: text("made") }] } };
for (const [submission, options, schedule] of [["outputSet", {}, "declarationDepthFirst"], ["outputSet", {}, "orderInvariant"], ["installsVariables", submitting.options, "declarationDepthFirst"]] as const) {
  test(`admitted, no order between the handlers: a variable command addressed to the open task sets what the reader reads, ${submission}, ${schedule}`, () => {
    const outcome = handed(options, schedule, commanded, complete("W"), complete("A"), complete("V"));
    assert.deepEqual(rootValue(outcome, "saved"), { tag: "string", value: "made" });
    assert.deepEqual(waiting(outcome), ["Ah", "Bh"]);
  });
}
test("admitted, the reader's handler first: the task's result, reported before the reader runs, sets what it reads", () => {
  const steps = [submits("A"), complete("W"), complete("V")];
  const outcome = handed(submitting.options, "declarationDepthFirst", ...steps);
  assert.deepEqual(rootValue(outcome, "saved"), { tag: "string", value: "made" });
  assert.deepEqual(waiting(outcome), ["Bh"]);
  assert.deepEqual(waiting(handed(submitting.options, "declarationDepthFirst", ...steps, complete("Bh"))), ["Ah"]);
});

// Under `implicitCompensation = everySubProcess` a Sub-Process without a handler keeps its inner records as one group, which the
// trigger orders as one record: by what the whole Sub-Process reads and writes, and by when it completed.
type Grouped = Readonly<{ name: string; writer: "group" | "handler"; reader: "group" | "handler"; last?: string; steps: Json[]; refused: boolean; handlers: string[] }>;
const inner = (id: string, parent: string): Json[] => [activity(id, userWork(), compensable(id), parent), user(`${id}h`, parent, marked)];
const grouped: readonly Grouped[] = [
  { name: "a group that stays open after the write", writer: "group", reader: "handler", last: "T", steps: [submits("R"), complete("W"), complete("T")], refused: true, handlers: ["Bh", "Rh"] },
  { name: "a group that completes with the write", writer: "group", reader: "handler", steps: [submits("R"), complete("W")], refused: false, handlers: ["Bh"] },
  { name: "a reader that is a group", writer: "handler", reader: "group", last: "T", steps: [submits("R"), complete("W"), complete("K"), complete("T")], refused: true, handlers: ["Ah", "Kh"] },
  { name: "a reader that is a group, beside a writer that completes with the write", writer: "handler", reader: "group", steps: [submits("R"), complete("W"), complete("K")], refused: false, handlers: ["Kh"] },
  { name: "two groups", writer: "group", reader: "group", last: "T", steps: [submits("R"), complete("W"), complete("K"), complete("T")], refused: true, handlers: ["Kh", "Rh"] },
];
for (const { name, writer: writes, reader, last, steps, refused, handlers } of grouped) {
  test(`${refused ? "refused, since the writer's handler begins too early" : "admitted, the reader's handler first"}: ${name}, everySubProcess`, () => {
    const inside = [...(writes === "group" ? inner("R", "A") : [user("R", "A")]), ...(last === undefined ? [] : [user(last, "A")])];
    const saved: Json = { outputs: [mapping("saved", variable("x"))] };
    const model = modelOf([start("S"), gateway("F", "parallel"), user("W"), gateway("J", "parallel"), user("V"), throwing("Q", compensateAll), end("E"),
      ...inScope("A", inside, null, writes === "group" ? {} : compensable("A")), ...(writes === "group" ? [] : [user("Ah", null, marked)]),
      ...inScope("B", reader === "group" ? inner("K", "B") : [], null, { ...(reader === "group" ? {} : compensable("B")), ...saved }), ...(reader === "group" ? [] : [user("Bh", null, marked)])],
    along(`S>F F>A F>W W>B A>J B>J J>V V>Q Q>E As>R ${last === undefined ? "R>Ax" : `R>${last} ${last}>Ax`} ${reader === "group" ? "Bs>K K>Bx" : "Bs>Bx"}`), ["saved", "x"]);
    const json: Json = { ...model, options: { ...(model.options as Json), ...submitting.options, branchSchedule: "declarationDepthFirst", implicitCompensation: "everySubProcess" } };
    const decoded = decodeProgram(json);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(admitLocated(decoded.value), refused ? { code: "compensation.dependency.whileOpen", element: "A", related: ["B"], property: null } : null);
    assert.deepEqual(waiting(driveFrom(json, initial, ...steps, complete("V"))), handlers);
  });
}

// Two instances of `U` run beside each other: the one for "one" does `R`, which writes `x`, and the other `B`, which may read it. §13.5.5 lets
// the instances compensate in parallel, but `B` depends on `R` as any two Activities may. The instances' records keep the order they completed in,
// each for all its instance ran. A handler of `U`'s own, the Event Sub-Process `H`, begins `Hr` for the instance that wrote and `Hb` for the other.
type Instance = Readonly<{ name: string; last?: true; reads?: false; shared?: string; mode?: string; keeps?: "R and B" | "R and K" | "U"; thrower?: "inside"; steps: Json[]; refused: boolean; handlers: string[] }>;
const [stays, through] = [[complete("R"), complete("P"), complete("T")], [complete("R"), complete("P")]];
const removed = (elementId: string): Json => ({ kind: "command", occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "removeVariables", names: ["item"] } });
const besides: readonly Instance[] = [
  { name: "a parallel instance that reads what another, still open, wrote", last: true, steps: stays, refused: true, handlers: ["Rh"] },
  { name: "a parallel instance that reads what another wrote as it completed", steps: through, refused: false, handlers: ["Bh"] },
  { name: "a parallel instance that reads nothing", last: true, reads: false, steps: stays, refused: false, handlers: ["Rh"] },
  { name: "a sequential instance that reads what the one before wrote", last: true, mode: "sequential", steps: [complete("R"), complete("T"), complete("P")], refused: false, handlers: ["Bh"] },
  { name: "a parallel instance with a record of another Activity than the one that reads", last: true, keeps: "R and K", steps: stays, refused: true, handlers: ["Rh"] },
  { name: "a parallel instance whose own handler undoes it, that reads what another, still open, wrote", last: true, keeps: "U", steps: stays, refused: true, handlers: ["Hr"] },
  { name: "a parallel instance whose own handler undoes it, that reads what another wrote as it completed", keeps: "U", steps: through, refused: false, handlers: ["Hb"] },
  { name: "a parallel instance whose own handler undoes it, that reads nothing", last: true, keeps: "U", reads: false, steps: stays, refused: false, handlers: ["Hr"] },
  { name: "a parallel instance that reads the item's name, once a command deleted it in both instances", last: true, shared: "item", steps: [removed("R"), removed("P"), ...stays], refused: true, handlers: ["Rh"] },
  { name: "parallel instances whose records only a throw inside each of them meets", last: true, thrower: "inside", steps: [complete("R"), complete("P"), complete("T")], refused: false, handlers: ["Bh", "Rh"] },
];
for (const { name, last, reads, shared = "x", mode, keeps = "R and B", thrower, steps, refused, handlers } of besides) {
  test(`${refused ? "refused, since the writer's handler begins too early" : "admitted"}: ${name}`, () => {
    const kept = (id: string): Json => (keeps.includes(id) ? compensable(id) : {}), undo = ["R", "B", "K"].filter((id) => keeps.includes(id)).map((id) => user(`${id}h`, "U", marked));
    const own = keeps === "U" ? [...inScope("H", [gateway("Hg", { exclusive: { candidates: ["Hg_Hr"], default: "Hg_Hb" } }, {}, "H"), user("Hr", "H"), user("Hb", "H")], "U", marked,
      eventSubProcess(compensationTrigger, true), compensationTrigger)] : [];
    const model = modelOf([start("S"), ...inScope("U", [gateway("G", { exclusive: { candidates: ["G_R"], default: "G_P" } }, {}, "U"),
      activity("R", userWork(), { ...kept("R"), outputs: [mapping(shared, literalValue(text("made")))] }, "U"), ...undo, ...own, ...(last ? [user("T", "U")] : []), user("P", "U"),
      ...inScope("B", [], "U", { ...kept("B"), ...(reads === false ? {} : { outputs: [mapping("saved", variable(shared))] }) }), ...(keeps === "R and K" ? inScope("K", [], "U", compensable("K")) : []),
      ...(thrower === undefined ? [] : [throwing("Qi", compensateAll, "U")])], null, { ...instances(mode), ...(keeps === "U" ? { compensationHandlers: ["H"] } : {}) }),
    user("V"), ...(thrower === undefined ? [throwing("Q", compensateAll)] : []), end("E")],
    along([`S>U Us>G G>R G>P P>B Bs>Bx ${last ? "R>T T" : "R"}>${thrower === undefined ? "Ux" : "Qi Qi>Ux"}`, keeps === "R and K" ? "B>K Ks>Kx K>Ux" : thrower === undefined ? "B>Ux" : "B>Qi",
      thrower === undefined ? "U>V V>Q Q>E" : "U>V V>E", ...(keeps === "U" ? ["Hs>Hg Hg>Hr Hg>Hb Hr>Hx Hb>Hx"] : [])].join(" ")), ["items", "item", "saved", "x"]);
    const one: Json = { simpleBoolean: { body: { stringEquals: { name: "item", value: "one" } } } };
    const choosing = conditionOn(conditionOn(model, "G_R", one), "Hg_Hr", one);
    const json: Json = { ...choosing, options: { ...(choosing.options as Json), branchSchedule: "declarationDepthFirst", implicitCompensation: "everySubProcess" } };
    const decoded = decodeProgram(json);
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    assert.deepEqual(admitLocated(decoded.value), refused ? { code: "compensation.dependency.whileOpen", element: "U", related: ["U"], property: null } : null);
    const outcome = driveFrom(json, shared === "item" ? [{ name: "item", value: text("outer") }, ...initial] : initial, ...steps, ...(thrower === undefined ? [complete("V")] : []));
    if (refused) assert.deepEqual(rootValue(outcome, "saved"), { tag: "string", value: "made" });
    assert.deepEqual(waiting(outcome), handlers);
  });
}

test("refused, everySubProcess: a throw in an Event Sub-Process meets its own level's records and those of the level around it", () => {
  const program = modelOf([start("S"), ...inScope("P", [user("Pt", "P"),
    ...inScope("Z", [gateway("F", "parallel", {}, "Z"), ...inScope("A", [user("R", "A"), user("T", "A")], "Z", compensable("A")), user("Ah", "Z", marked), user("V", "Z"), throwing("Q", compensateAll, "Z")], "P",
      {}, eventSubProcess(ending, false), ending), activity("B", userWork(), { ...compensable("B"), outputs: [mapping("saved", variable("x"))] }, "P"), user("Bh", "P", marked)], null), end("E")],
  along("S>P P>E Ps>B B>Pt Pt>Px Zs>F F>A F>V V>Q Q>Zx A>Zx As>R R>T T>Ax"), ["saved", "x"]);
  const json: Json = { ...program, options: { ...(program.options as Json), ...submitting.options, branchSchedule: "declarationDepthFirst", implicitCompensation: "everySubProcess" } };
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(admitLocated(decoded.value), { code: "compensation.dependency.whileOpen", element: "A", related: ["B"], property: null });
});
