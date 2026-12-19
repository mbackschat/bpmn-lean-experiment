/**
 * A handler that an Error leaves uncaught (COMPENSATION-SEMANTICS-SPEC I11, COMPH-FAIL-01): under `failsInstance` the
 * process instance fails, and an Error End Event inside a handler Sub-Process is the failure's origin, as an effect's
 * reported Error is. `S -> U -> E`, `E` a Compensation End; `U` is compensable by the Sub-Process `H`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, serviceWork } from "./admission-refusal-support.ts";
import { chain, committedState, compensateAll, complete, drive, handlerScope, handlerTask, instance, parts, raiseError, userTask } from "./compensation-support.ts";

test("an Error End inside a handler Sub-Process fails the instance and is the failure's origin", () => {
  const program = chain([userTask("U", "H")], compensateAll, handlerScope("H", [], raiseError("UNDO")));
  const state = committedState(drive(program, complete("U")));
  const at = (element: string) => ({ processInstanceId: instance, element, activation: 1 });
  assert.equal(state.status, "failed");
  assert.deepEqual(state.failure, {
    code: "UNDO", message: null, occurrence: at("HE"), related: [["trigger", at("E")], ["handler", at("H")]],
  });
});

test("the handler of an uncaught Error ends with the instance, so the run begins no handler that waited for it", () => {
  const failing = activity("HB", serviceWork(), { incoming: [], outgoing: [], forCompensation: true });
  const program = chain([userTask("A", "HA"), userTask("B", "HB")], compensateAll, parts({ elements: [handlerTask("HA"), failing], flows: [] }));
  const occurrence = { processInstanceId: instance, elementId: "HB", activation: 1 };
  const state = committedState(drive(program, complete("A"), complete("B"),
    { kind: "effectResult", occurrence, outcome: { kind: "businessFailure", code: "UNDO", outputs: [] } }));
  assert.equal(state.status, "failed");
  assert.deepEqual(state.failure?.related.map(([name, at]) => [name, at.element]), [["trigger", "E"], ["handler", "HB"]]);
  assert.deepEqual(state.journal.flatMap((transition) => transition.started.map((fact) => fact.occurrence.element)), []);
});
