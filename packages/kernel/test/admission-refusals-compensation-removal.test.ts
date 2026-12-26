/**
 * Refusal tests of `flow.concurrentInterference` and `flow.concurrentWrite` where a removal reaches a compensation
 * handler: the handlers a Compensation throw begins run below the throw (COMPENSATION-SEMANTICS-SPEC I2), also where
 * they are declared outside the Scope the throw lies in, as they are for a throw in an Event Sub-Process, so ending that
 * Event Sub-Process ends them with everything in them. A unit that does so beside one acting in such a handler leaves a
 * result its order decides, which BPMN 2.0.2 leaves open (§13.5.5) and no input states.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, callWork, catchEvent, compensationTrigger, definitionRef, end, escalationTrigger, eventSubProcess, flow, gateway, refusalOf,
  refusalTests, scope, signal, signalThrow, start, terminateThrow, text, throwing, userWork, withOptions, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, compensateAll, handlerScope, parts, userTask } from "./compensation-support.ts";
import type { Part } from "./compensation-support.ts";
import { whenPresent } from "./a5-pairing-witnesses.ts";

const undo = escalationTrigger({ code: "UNDO" });
const raiseUndo: Json = { escalation: { payload: { code: "UNDO" } } };

/** `ES`, started by the Escalation `UNDO` without interrupting, whose start leads to `steps` through `flows`. */
const undoing = (steps: Json[], flows: Json[]): Part => ({
  elements: [scope("ES", eventSubProcess(undo, false), {}, { incoming: [], outgoing: [] }), start("ESS", undo, [], "ES"), ...steps], flows,
});

/** `ES` compensates at `CT`; beside it the Signal ends `ES` at the Terminate End `KT`. */
const terminated = undoing(
  [gateway("G", "parallel", {}, "ES"), throwing("CT", compensateAll, "ES"), end("ESE", "none", "ES"), catchEvent("K", signal(), [], "ES"), end("KT", terminateThrow, "ES")],
  [flow("e0", "ESS", "G"), flow("e1", "G", "CT"), flow("e2", "CT", "ESE"), flow("e3", "G", "K"), flow("e4", "K", "KT")]);

/** `ES` compensates at `CT`; the Signal starts the interrupting Event Sub-Process `IN` in it, which ends the rest of `ES`. */
const interrupted = undoing(
  [throwing("CT", compensateAll, "ES"), end("ESE", "none", "ES"), scope("IN", eventSubProcess(signal(), true), {}, { incoming: [], outgoing: [] }, "ES"),
    start("INS", signal(), [], "IN"), end("INE", "none", "IN")],
  [flow("e0", "ESS", "CT"), flow("e1", "CT", "ESE"), flow("i0", "INS", "INE")]);

/** `ES` starts `ES2`, which compensates at `CT`, by the Escalation `AGAIN`; then the Signal ends `ES` and so `ES2`. */
const again = escalationTrigger({ code: "AGAIN" });
const enclosed = undoing(
  [throwing("XA", { escalation: { payload: { code: "AGAIN" } } }, "ES"), catchEvent("K", signal(), [], "ES"), end("KT", terminateThrow, "ES"),
    scope("ES2", eventSubProcess(again, false), {}, { incoming: [], outgoing: [] }, "ES"), start("ES2S", again, [], "ES2"), throwing("CT", compensateAll, "ES2"), end("ES2E", "none", "ES2")],
  [flow("e0", "ESS", "XA"), flow("e1", "XA", "K"), flow("e2", "K", "KT"), flow("e3", "ES2S", "CT"), flow("e4", "CT", "ES2E")]);

/**
 * `S -> A -> X -> B -> TS -> after... -> E`: `A` is compensable by `handler`, `X` throws the Escalation that starts `es`,
 * and `TS` throws the Signal that ends `es` again while its Compensation throw waits for the handler.
 */
const undone = (es: Part, handler: Part, after: Json[] = [userTask("Z")], inner: Part = parts()) => (): Json => ({
  ...withOptions(chain([userTask("A", "HA"), throwing("X", raiseUndo), userTask("B"), throwing("TS", signalThrow), ...after], "none", parts(es, handler, inner)),
    { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }),
  variables: ["x"],
});

const holding = (...body: Json[]): Part => handlerScope("HA", body);
const heard = catchEvent("HC", signal(), [], "HA");
const [lateInHandler, lateInHandlerFlows] = writer("W", "x", "late", "HA");
const [late, lateFlows] = writer("W", "x", "late");
const outer = (elements: Json[]): Json => elements[0] as Json;
const lateInner: Part = { elements: lateInHandler.slice(1), flows: lateInHandlerFlows };

/**
 * The handler `HA` as a Call of `Q`, whose called process waits at `waits` before a User Task; beside `interrupted`, since
 * a Call may raise, which the branches of `terminated`'s fork are refused for.
 */
const called = (waits: Json) => (): Json => ({
  ...undone(interrupted, {
    elements: [activity("HA", callWork({ calledElement: text("Q") }), { incoming: [], outgoing: [], forCompensation: true }), start("QS"), waits, activity("QT", userWork()), end("QE")],
    flows: [flow("q0", "QS", "QK"), flow("q1", "QK", "QT"), flow("q2", "QT", "QE")],
  })(),
  processes: [{ definition: definitionRef("Q"), children: ["QS", "QK", "QT", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
});

/**
 * The subject of `ES`'s throw is the Sub-Process `U`, whose Compensation Event Sub-Process `C` compensates `A` in `U` at
 * `CT2`: the record of `A` stays in `U` (BPMN 2.0.2 §13.5.5), so only `C`, which ending `ES` ends, begins `handler`.
 */
const nested = (handler: Part) => (): Json => withOptions(chain(
  [scope("U", "embedded", {}, { compensationHandlers: ["C"] }), throwing("X", raiseUndo), userTask("B"), throwing("TS", signalThrow), userTask("Z")], "none",
  parts(terminated, handler, {
    elements: [start("US", null, [], "U"), userTask("A", "HA", "U"), end("UE", "none", "U"),
      scope("C", eventSubProcess(compensationTrigger, true), {}, { forCompensation: true, incoming: [], outgoing: [] }, "U"),
      start("CS", compensationTrigger, [], "C"), throwing("CT2", compensateAll, "C"), end("CE", "none", "C")],
    flows: [flow("u0", "US", "A"), flow("u1", "A", "UE"), flow("c0", "CS", "CT2"), flow("c1", "CT2", "CE")],
  })), { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" });

const interference = "flow.concurrentInterference";
refusalTests("compensation removal", [
  { code: interference, description: "a Signal that ends an Event Sub-Process beside a catch of it in a handler the Event Sub-Process began",
    mutate: undone(terminated, holding(heard, userTask("HT", null, "HA"))), control: undone(terminated, holding(userTask("HT", null, "HA"))) },
  { code: interference, description: "the same where the handler goes on to a writer",
    mutate: undone(terminated, holding(heard, outer(lateInHandler), userTask("HT", null, "HA")), [userTask("Z")], lateInner) },
  { code: interference, description: "the same where a handler the Event Sub-Process began begins the handler holding the catch",
    mutate: nested(handlerScope("HA", [heard, userTask("HT", null, "HA")], "none", "U")), control: nested(handlerScope("HA", [userTask("HT", null, "HA")], "none", "U")) },
  { code: interference, description: "the same where the throw lies in an Event Sub-Process nested in the one the Signal ends",
    mutate: undone(enclosed, holding(heard, userTask("HT", null, "HA"))), control: undone(enclosed, holding(userTask("HT", null, "HA"))) },
  { code: "flow.concurrentWrite", description: "a Signal that ends the handler holding a Conditional catch beside a writer of what the catch reads",
    mutate: undone(terminated, holding(catchEvent("HC", whenPresent("x"), [], "HA"), userTask("HT", null, "HA")), [outer(late)], { elements: late.slice(1), flows: lateFlows }),
    control: undone(terminated, holding(userTask("HT", null, "HA")), [outer(late)], { elements: late.slice(1), flows: lateFlows }) },
  // No race: the interrupting start's removal is a queued signal, which runs before the token its broadcast takes from the
  // catch moves, so all 12 orders agree (2026-12-17). The law over-approximates it as it does a catch in the removed
  // Scope itself (`Laws.Flow.MayRemove`).
  { code: interference, description: "an interrupting Event Sub-Process beside a catch of its Signal in a handler, as beside one in the Scope it interrupts",
    mutate: undone(interrupted, holding(heard, userTask("HT", null, "HA"))), control: undone(interrupted, holding(userTask("HT", null, "HA"))) },
  { code: interference, description: "the same where the handler is a Call whose called process holds the catch",
    mutate: called(catchEvent("QK", signal())), control: called(activity("QK", userWork())) },
  // `HA`'s own throw of the Signal: the interrupting start may end `HA`, but another throw may have begun it, so its
  // continuation is not excused as one the removal surely ends (`Laws.Flow.Preempts` reads `Removes`).
  { code: interference, description: "a Signal thrown in a handler that the Signal's interrupting Event Sub-Process may end",
    mutate: undone(interrupted, holding(userTask("HQ", null, "HA"), throwing("HX", signalThrow, "HA"), userTask("HT", null, "HA"))),
    control: undone(interrupted, holding(userTask("HQ", null, "HA"), throwing("HX", "none", "HA"), userTask("HT", null, "HA"))) },
]);

test("compensation removal: a throw in the level that holds its handlers ends nothing beyond its Scope", () => {
  // `CT` at the process level: `K`'s Terminate End ends `ES` alone, and the handler is none of `ES`'s.
  const elsewhere = undoing([catchEvent("K", signal(), [], "ES"), end("KT", terminateThrow, "ES")], [flow("e0", "ESS", "K"), flow("e1", "K", "KT")]);
  assert.equal(refusalOf(undone(elsewhere, holding(heard, userTask("HT", null, "HA")), [throwing("CT", compensateAll), userTask("Z")])()), null);
});
