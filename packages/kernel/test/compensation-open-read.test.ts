/**
 * A value read from work that is still open (BPMN 2.0.2 §13.5.5, R-73). `A` writes `x` and stays open while `B` reads `x` and
 * completes. `B`'s handler then has to complete before `A`'s begins, yet the records say `A` completed last. So admission refuses the
 * pair (`compensation.dependency.whileOpen`), in every way an occurrence can stay open after an inner write. Each program runs too,
 * without admission: a refused one begins `A`'s handler at once, and an admitted one only `B`'s.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admitLocated, decodeProgram } from "./lean-paired.ts";
import {
  activity, boundary, catchEvent, compensationTrigger, end, eventSubProcess, gateway, hears, literalValue, loop, mapping, message, scope, start, throwing,
  throws, userWork, variable, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll, complete, driveFrom, waiting } from "./compensation-support.ts";
import { along, callOf, modelOf, present, processOf, user } from "./occurrence-race-witnesses.ts";

const marked: Json = { forCompensation: true, incoming: [], outgoing: [] };
const compensable = (id: string, boundaries: Json[] = []): Json =>
  ({ compensationHandlers: [`${id}h`], boundaries: [boundary(`${id}b`, compensationTrigger, { interrupting: false }), ...boundaries] });
const text = (value: string): Json => ({ kind: "string", value });
const inScope = (id: string, inside: Json[], parent: string | null, env: Json = {}, kind: Json | string = "embedded", trigger: Json | null = null): Json[] =>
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
const received = (element: string, values: [string, Json][]): Json => ({ kind: "deliver", occurrence: { processInstanceId: "I", elementId: element, activation: 1 },
  trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, variables: values.map(([name, value]) => ({ name, value })) });
const ways: readonly Way[] = [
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
  { name: "nothing after the write", inside: writing("A"), flows: "As>R R>Ax", extra: written, steps: [complete("W")], refused: false },
  { name: "nothing after the User Task that submits the value", inside: [user("T", "A")], flows: "As>T T>Ax", steps: [submits("T"), complete("W")], refused: false, ...submitting },
];

const program = (way: Way, schedule: string): Json => {
  const model = modelOf([start("S"), gateway("F", "parallel"), user("U"), ...(way.leads === undefined ? [user("W")] : []), gateway("J", "parallel"), user("V"), throwing("Q", compensateAll), end("E"),
    ...(way.subject ?? inScope("A", way.inside ?? [], null, compensable("A", way.boundaries ?? []))),
    ...inScope("B", [], null, { ...compensable("B"), outputs: [mapping("saved", variable("x"))] }), user("Ah", null, marked), user("Bh", null, marked),
    ...(way.around ?? []), ...(way.processes ?? []).flatMap(({ elements }) => elements)],
  [...along(`S>F F>U U>A ${way.leads ?? "F>W W>B"} Bs>Bx A>J B>J J>V V>Q Q>E ${way.flows} ${(way.processes ?? []).map(({ flows }) => flows).join(" ")}`.trim().replace(/\s+/g, " ")), ...(way.extra ?? [])],
  ["items", "saved", "x"], (way.processes ?? []).map(({ process }) => process));
  return { ...model, options: { ...(model.options as Json), submission: "outputSet", ...way.options, branchSchedule: schedule } };
};
const initial: Json[] = [{ name: "items", value: { kind: "list", value: [text("one"), text("two")] } }, { name: "x", value: text("before") }];

for (const way of ways) {
  for (const schedule of way.schedules ?? ["declarationDepthFirst", "orderInvariant"]) {
    test(`${way.refused ? "refused, since the writer's handler begins too early" : "admitted, the reader's handler first"}: ${way.name}, ${schedule}`, () => {
      const model = program(way, schedule);
      const decoded = decodeProgram(model);
      assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
      assert.deepEqual(admitLocated(decoded.value), way.refused ? { code: "compensation.dependency.whileOpen", element: "A", related: ["B"], property: null } : null);
      const outcome = driveFrom(model, initial, complete("U"), ...way.steps, complete("V"));
      assert.deepEqual(waiting(outcome), way.alone ? ["Ah"] : way.refused ? ["Ah", "Bh"] : ["Bh"]);
    });
  }
}
