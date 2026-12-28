/**
 * What the mark `isForCompensation` may not switch off. The closure walk takes a marked element for a compensation handler,
 * whose end completes no parent (`handler` in `admission/flow/closure.ts`), and `deferredPosition` reads a handler's
 * asynchronous marks as none (CIB-LIM-0042). Both hold of an Event Sub-Process only when its start is a Compensation start
 * (BPMN 2.0.2 §10.7.1, §13.5.5), so any other marked one is refused under every profile.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, base, catchEvent, compensationTrigger, condition, duration, end, errorTrigger, escalationTrigger,
  eventSubProcess, flow, gateway, message, model, refusalOf, scope, signal, signalThrow, start, text, throwing, userWork, withOptions, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const told = message({ messageRef: "Told", name: text("told") });
const handlerStart = "compensation.handlerEventSubProcessStart";

/**
 * A root fork. In one branch the Sub-Process `P` runs `U` and holds the non-interrupting Message Event Sub-Process `K`,
 * which waits for the Signal at `KC` and ends; `P`'s completion leads to a writer of `x`. The second branch waits for the
 * same Signal at `C` and writes `x` too; the third throws it after `V`. Once `U` is done, that one Signal ends `K` and with
 * it `P`, so both writes run in one closure in an order no input states.
 */
const completionRace = (forCompensation: boolean): Json => {
  const [first, firstInner] = writer("W1", "x", "w1");
  const [second, secondInner] = writer("W2", "x", "w2");
  return model([
    start("S"), gateway("F", "parallel"),
    scope("P", "embedded"), start("PS", null, [], "P"), activity("U", userWork(), {}, "P"), end("PE", "none", "P"),
    scope("K", eventSubProcess(told, false), {}, { incoming: [], outgoing: [], forCompensation }, "P"),
    start("KS", told, [], "K"), catchEvent("KC", signal(), [], "K"), end("KE", "none", "K"),
    ...first, end("E1"), catchEvent("C", signal()), ...second, end("E2"),
    activity("V", userWork()), throwing("X", signalThrow), end("E3"),
  ], [
    flow("s", "S", "F"), flow("fp", "F", "P"), flow("fc", "F", "C"), flow("p0", "PS", "U"), flow("p1", "U", "PE"),
    flow("k0", "KS", "KC"), flow("k1", "KC", "KE"), flow("pw", "P", "W1"), flow("we", "W1", "E1"),
    flow("cw", "C", "W2"), flow("ce", "W2", "E2"), flow("fv", "F", "V"), flow("vx", "V", "X"),
    flow("xe", "X", "E3"), ...firstInner, ...secondInner,
  ])(base());
};

test("the mark on a Message Event Sub-Process hides no race between its Scope's completion and a sibling branch", () => {
  assert.equal(refusalOf(completionRace(false)), "flow.concurrentWrite");
  assert.equal(refusalOf(completionRace(true)), handlerStart);
});

const starts: ReadonlyArray<readonly [string, Json | string, boolean]> = [
  ["Message", told, false], ["Signal", signal(), false], ["Timer", duration("PT1H"), false], ["Conditional", condition(), false],
  ["Escalation", escalationTrigger(), false], ["Error", errorTrigger(), true], ["Compensation", compensationTrigger, true],
];

/** The Sub-Process `P` holding the Event Sub-Process `K` started by `trigger`, with `marks` on `K`. */
const holding = (trigger: Json | string, interrupting: boolean, marks: Json, schedule: string): Json =>
  withOptions(model([
    start("S"), scope("P", "embedded", {}, trigger === compensationTrigger ? { compensationHandlers: ["K"] } : {}),
    start("PS", null, [], "P"), activity("U", userWork(), {}, "P"), end("PE", "none", "P"),
    scope("K", eventSubProcess(trigger, interrupting), {}, { incoming: [], outgoing: [], ...marks }, "P"),
    start("KS", trigger, [], "K"), end("KE", "none", "K"), end("E"),
  ], [flow("s", "S", "P"), flow("p0", "PS", "U"), flow("p1", "U", "PE"), flow("k", "KS", "KE"), flow("e", "P", "E")])(base()),
  { branchSchedule: schedule, interruptedScopeEnd: "completed" });

for (const [name, trigger, interrupting] of starts) {
  test(`the mark on ${name === "Error" || name === "Escalation" ? "an" : "a"} ${name} Event Sub-Process switches off no refusal`, () => {
    for (const schedule of ["orderInvariant", "declarationDepthFirst"]) {
      for (const marks of [{}, { asyncBefore: true }, { asyncAfter: true }]) {
        const plain = refusalOf(holding(trigger, interrupting, marks, schedule));
        const marked = refusalOf(holding(trigger, interrupting, { ...marks, forCompensation: true }, schedule));
        const seen = `${schedule} ${JSON.stringify(marks)}: ${plain} unmarked, ${marked} marked`;
        if (trigger !== compensationTrigger) assert.equal(marked, handlerStart, seen);
        // CIB ends a Compensation Event Sub-Process it reads as a handler without asking its `asyncAfter` (CIB-LIM-0042).
        else if ("asyncAfter" in marks && schedule === "declarationDepthFirst") assert.equal(marked, null, seen);
        else assert.equal(marked === null, plain === null, seen);
      }
    }
  });
}

test("a marked Event Sub-Process is refused at a process level too", () => {
  const beside = (forCompensation: boolean): Json => append(base(),
    scope("K", eventSubProcess(told, false), {}, { incoming: [], outgoing: [], forCompensation }), start("KS", told, [], "K"), end("KE", "none", "K"));
  const wiredUp = (json: Json): Json => ({ ...json, flows: [...(json.flows as Json[]), flow("k", "KS", "KE")] });
  assert.equal(refusalOf(wiredUp(beside(false))), null);
  assert.equal(refusalOf(wiredUp(beside(true))), handlerStart);
});
