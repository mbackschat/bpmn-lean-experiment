/**
 * The data dependency of BPMN 2.0.2 §13.5.5 where a run chooses the name `A` writes: a submission, a worker's report, a delivery's
 * own variables and a script's operations carry names no element of the model shows. `B` runs after `A` and reads `x`, which `A`
 * received, so `B`'s handler completes before `A`'s begins. A User Task stands between them, so no path orders the two.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admitLocated, decodeProgram } from "./lean-paired.ts";
import {
  activity, boundary, catchEvent, compensationTrigger, end, gateway, hears, literalValue, mapping, message, receiveWork, scope, scriptWork, start, text, throwing, throws, variable,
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
