/**
 * The cascade bound reached (PC-SIGNAL-04, PC-CONDITION-02): a Signal broadcast's and a Conditional evaluation's cascade
 * that never settles stops at `population-cascade-bound` once `Step.closureBound` receivers committed. Each witness runs
 * the bound to its end, so its cost follows the bound and not the suite, and guard 15 times these witnesses as their own
 * group (`kernelTestGroups` in `scripts/kernel-build-budget.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { end, flow, juel, simpleBoolean, start } from "./admission-refusal-support.ts";
import {
  amount, begin, condition, conditionStarted, conditional, delivered, echo, evaluate, model, occurrence, populator, processModel, resolutions,
  send, throwOf, type Json,
} from "./population-support.ts";

test("a cascade that never settles stops at the cascade bound, the receivers before it committed", () => {
  const result = populator("population-signals")([echo("Echo", simpleBoolean())], [begin("d1", "A"), begin("d1", "B"), send("b1")]);
  const [fanOut] = resolutions(result) as Json[];
  const entries = fanOut?.entries as Json[];
  // The bound is `Step.closureBound` (100000) receivers; each relay's own receiver is the other instance's catch.
  assert.equal(entries.length, 100001);
  assert.deepEqual(entries.slice(0, 3), [delivered("A", "C"), delivered("B", "C"), { kind: "delivered", target: { ...occurrence("A", "C"), activation: 2 } }]);
  assert.ok(entries.slice(0, -1).every((entry) => entry.kind === "delivered"));
  assert.deepEqual(entries.at(-1), {
    kind: "failed", target: { kind: "occurrence", occurrence: { ...occurrence("A", "C"), activation: 50001 } },
    outcome: "unsupported", code: "population-cascade-bound",
  });
});

test("a Conditional start's cascade stops at the cascade bound, the start spending one receiver and later starts unreached", () => {
  const relaying = model("Relay", [start("Large", condition("amount")), end("E", throwOf("Sig"))], [flow("f1", "Large", "E")], conditional);
  const beginRelay = (instanceId: string): Json =>
    ({ kind: "instance", definitionRef: "d2", instanceId, stimulus: { kind: "start", commandId: `start-${instanceId}`, instanceId, variables: [] } });
  const result = populator("population-conditions")(
    [relaying, echo("Echo", juel({ bool: { value: true } }), conditional), processModel("Audit", [["Big", condition("amount")]])],
    [beginRelay("A"), beginRelay("B"), evaluate("c1", amount(2_500))]);
  const [evaluated] = resolutions(result) as Json[];
  const entries = (evaluated as Json).entries as Json[];
  // The bound is `Step.closureBound` (100000) receivers: the start takes one, the relays the other 99999.
  assert.equal(entries.length, 100_001);
  assert.deepEqual(entries[0], conditionStarted("c1", 1, "Large"));
  assert.ok(entries.slice(1, -1).every((entry) => entry.kind === "delivered"));
  const last = entries.at(-1);
  assert.deepEqual([last?.kind, last?.outcome, last?.code], ["failed", "unsupported", "population-cascade-bound"]);
});
