/**
 * An Error exit's compensation under `errorExitCompensation: compensatesContained` (R-22, CIB-BPMN relation register):
 * an interrupting catch of an Error first compensates the innermost level the Error leaves that retains records, and
 * the catch waits for the handlers; the re-raise then takes the catch the throw decided. Under `drops` and for a level
 * that retains no record the catch is taken at once. These programs reach the kernel without admission, which still
 * refuses the option.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, boundary, end, errorTrigger, eventSubProcess, flow, message, scope, serviceWork, start, text } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import {
  chain, committedState, compensateAll, complete, drive, handlerTask, instance, parts, raiseError, throwing, userTask, waiting,
} from "./compensation-support.ts";

const compensates: Json = { errorExitCompensation: "compensatesContained" };
const drops: Json = { errorExitCompensation: "drops" };

/** `P` with the Error boundary `BE` to `Caught`, running `PS -> A -> X`, where the End `X` raises `E1`; `A` is compensable by `HA` when `handled`. */
function subProcessOwner(options: Json, handled = true): Json {
  return chain([scope("P", "embedded", {}, { boundaries: [boundary("BE", errorTrigger({ code: "E1" }))] })], "none", parts({
    elements: [
      start("PS", null, [], "P"), userTask("A", handled ? "HA" : null, "P"), end("X", raiseError("E1"), "P"), handlerTask("HA", "P"),
      userTask("Caught"), end("EC"),
    ],
    flows: [flow("p0", "PS", "A"), flow("p1", "A", "X"), flow("c0", "BE", "Caught"), flow("c1", "Caught", "EC")],
  }), options);
}

test("an Error leaving a Sub-Process compensates it before its boundary catch", () => {
  const program = subProcessOwner(compensates);
  assert.deepEqual(waiting(drive(program, complete("A"))), ["HA"]);
  assert.deepEqual(waiting(drive(program, complete("A"), complete("HA"))), ["Caught"]);
});

test("an Error exit's re-raise from a Sub-Process takes its decided boundary as its host, not from inside the level it left", () => {
  // The re-raise's origin is `P` as host with `P`'s own scope occurrence still standing, the shape of a Scope's listener
  // raise (D3), which searches from inside; a decided catch fixes the whole search, so `P` leaves raised, by its completion.
  const outcome = drive(subProcessOwner(compensates), complete("A"), complete("HA"));
  assert.ok(outcome.ok);
  const endedP = outcome.value.journal.filter((transition) => transition.ended.some(([occurrence]) => occurrence.element === "P"));
  assert.deepEqual(endedP.map((transition) => transition.cause), [{ tag: "signal", name: "complete" }]);
});

// The trigger is a name no occurrence takes and no stimulus addresses, so a result publishes it with a role the input
// reference lacks (`publishedOccurrenceId`, scripts/occurrence-role-schema.test.ts).
test("a handler an Error exit's run begins that fails the instance names the run's trigger on the Error exit's counter", () => {
  const failing = activity("HA", serviceWork(), { incoming: [], outgoing: [], forCompensation: true }, "P");
  const program = chain([scope("P", "embedded", {}, { boundaries: [boundary("BE", errorTrigger({ code: "E1" }))] })], "none", parts({
    elements: [start("PS", null, [], "P"), userTask("A", "HA", "P"), end("X", raiseError("E1"), "P"), failing, userTask("Caught"), end("EC")],
    flows: [flow("p0", "PS", "A"), flow("p1", "A", "X"), flow("c0", "BE", "Caught"), flow("c1", "Caught", "EC")],
  }), compensates);
  const occurrence = { processInstanceId: instance, elementId: "HA", activation: 1 };
  const state = committedState(drive(program, complete("A"),
    { kind: "effectResult", occurrence, outcome: { kind: "businessFailure", code: "UNDO", outputs: [] } }));
  assert.equal(state.status, "failed");
  assert.deepEqual(state.failure?.related.map(([name, at]) => [name, at.element, at.role ?? "element"]),
    [["trigger", "P", "errorExit"], ["handler", "HA", "element"]]);
});

test("the boundary catch is taken at once under drops or when the Sub-Process retains no record", () => {
  assert.deepEqual(waiting(drive(subProcessOwner(drops), complete("A"))), ["Caught"]);
  assert.deepEqual(waiting(drive(subProcessOwner(compensates, false), complete("A"))), ["Caught"]);
});

test("an Error leaving an Event Sub-Process re-raises to the catch its throw decided, not to the Event Sub-Process", () => {
  // The End `X0` raises `E0`, which `P`'s interrupting catch-all Event Sub-Process `Q` takes; the End `X` in `Q` raises `E1`, which `Q`
  // itself does not take while it runs, so `P`'s boundary does. `Q` retains `A`'s record, so it compensates first; the
  // re-raise starts at `P`'s level, where nothing runs once `Q` failed, and `Q`'s catch-all start would take it if the
  // search offered it.
  const anyError = errorTrigger();
  const program = chain([scope("P", "embedded", {}, { boundaries: [boundary("BE", errorTrigger({ code: "E1" }))] })], "none", parts({
    elements: [
      start("PS", null, [], "P"), end("X0", raiseError("E0"), "P"), scope("Q", eventSubProcess(anyError, true), {}, {}, "P"),
      start("QS", anyError, [], "Q"), userTask("A", "HA", "Q"), end("X", raiseError("E1"), "Q"), handlerTask("HA", "Q"), userTask("Caught"),
      end("EC"),
    ],
    flows: [flow("p0", "PS", "X0"), flow("q0", "QS", "A"), flow("q1", "A", "X"), flow("c0", "BE", "Caught"), flow("c1", "Caught", "EC")],
  }), compensates);
  assert.deepEqual(waiting(drive(program)), ["A"]);
  assert.deepEqual(waiting(drive(program, complete("A"))), ["HA"]);
  assert.deepEqual(waiting(drive(program, complete("A"), complete("HA"))), ["Caught"]);
});

// INTERP-R-22-Q1 (accepted 2026-12-18): an Error exit compensates per left occurrence, across levels innermost first, so
// the run at a non-interrupting Event Sub-Process `N` the Error leaves takes only `N`'s records, never those of the
// Sub-Process `P` holding it, which `visibleScopes` (D15) would add for a throw. As models these witnesses run only once
// admission lifts `compensatesContained`.
const go = message({ messageRef: "M", name: text("go") });
const delivered: Json = {
  kind: "deliver", occurrence: { processInstanceId: instance, elementId: "NS", activation: 1 },
  trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
};

/** `P` running `PS -> T -> W`, `T` compensable by `HT`, beside `N`, started by `go`, running `NS -> U -> NX`, where `U` is compensable by `HU` and the End `NX` raises `err`; `caught` adds the level that catches `err`. */
function nested(caught: "eventSubProcess" | "eventSubProcessThrows" | "boundary"): Json {
  const err = errorTrigger({ code: "err" });
  const boundaries = caught === "boundary" ? [boundary("BX", err)] : [];
  const body = caught === "eventSubProcessThrows" ? throwing("XB", compensateAll, "X") : userTask("XB", null, "X");
  const handler: Json[] = caught === "boundary"
    ? [userTask("Caught"), end("EC")]
    : [scope("X", eventSubProcess(err, true), {}, {}, "P"), start("XS", err, [], "X"), body, end("XE", "none", "X")];
  const handlerFlows = caught === "boundary"
    ? [flow("c0", "BX", "Caught"), flow("c1", "Caught", "EC")]
    : [flow("x0", "XS", "XB"), flow("x1", "XB", "XE")];
  return chain([scope("P", "embedded", {}, { boundaries })], "none", parts({
    elements: [
      start("PS", null, [], "P"), userTask("T", "HT", "P"), userTask("W", null, "P"), end("PE", "none", "P"), handlerTask("HT", "P"),
      scope("N", eventSubProcess(go, false), {}, {}, "P"), start("NS", go, [], "N"), userTask("U", "HU", "N"),
      end("NX", raiseError("err"), "N"), handlerTask("HU", "N"), ...handler,
    ],
    flows: [
      flow("p0", "PS", "T"), flow("p1", "T", "W"), flow("p2", "W", "PE"), flow("n0", "NS", "U"), flow("n1", "U", "NX"), ...handlerFlows,
    ],
  }), compensates);
}

test("an Error leaving an Event Sub-Process compensates only its own level, not the Sub-Process an Event Sub-Process of which catches it", () => {
  const program = nested("eventSubProcess");
  const thrown = [complete("T"), delivered, complete("U")];
  assert.deepEqual(waiting(drive(program, ...thrown)), ["HU", "NS", "W"]);
  assert.deepEqual(waiting(drive(program, ...thrown, complete("HU"))), ["XB"]);
});

test("the catching Event Sub-Process's own Compensation throw still finds the records of the Sub-Process it handles", () => {
  const program = nested("eventSubProcessThrows");
  assert.deepEqual(waiting(drive(program, complete("T"), delivered, complete("U"), complete("HU"))), ["HT"]);
});

test("an Error leaving both an Event Sub-Process and its Sub-Process compensates the inner level before the outer", () => {
  const program = nested("boundary");
  const thrown = [complete("T"), delivered, complete("U")];
  assert.deepEqual(waiting(drive(program, ...thrown)), ["HU", "NS", "W"]);
  assert.deepEqual(waiting(drive(program, ...thrown, complete("HU"))), ["HT"]);
  assert.deepEqual(waiting(drive(program, ...thrown, complete("HU"), complete("HT"))), ["Caught"]);
});
