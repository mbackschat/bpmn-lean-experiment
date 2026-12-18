/**
 * An Error exit's compensation under `errorExitCompensation: compensatesContained` (R-22, CIB-BPMN relation register):
 * an interrupting catch of an Error first compensates the innermost level the Error leaves that retains records, and
 * the catch waits for the handlers; the re-raise then takes the catch the throw decided. Under `drops` and for a level
 * that retains no record the catch is taken at once. These programs reach the kernel without admission, which still
 * refuses the option.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { boundary, end, errorTrigger, eventSubProcess, flow, scope, start } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, complete, drive, handlerTask, parts, raiseError, userTask, waiting } from "./compensation-support.ts";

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
