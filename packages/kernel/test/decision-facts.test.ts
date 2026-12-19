/**
 * The journal holds every decision a closure evaluates (R-33): its converted inputs and the rules the hit policy selected with
 * their converted outputs, in clause order, for which CIB writes a historic decision instance with its inputs and outputs
 * (`DefaultDmnHistoryEventProducer.java:187-305`). The runner shows them as `decisions` beside each host view; the host's
 * journal does not carry them (`Host.publishedDecisions`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runStimuli } from "./lean-paired.ts";

import { wired } from "./admission-refusal-support.ts";
import {
  any, cmp, decision, grades, input, lit, n, output, resource, rule, ruleProgram, s, table, tests,
} from "./decision-support.ts";

type Json = Record<string, any>;

/** The decisions of `program`'s start with `variables`, and the whole run. */
function decided(program: Json, variables: Record<string, Json>): { decisions: Json[] | undefined; shown: Json } {
  const decoded = decodeProgram(wired(program));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const start = {
    kind: "start", commandId: "start", instanceId: "I",
    variables: Object.entries(variables).map(([name, value]) => ({ name, value })),
  };
  const shown = runStimuli(decoded.value, [start]) as Json;
  for (const view of shown.hostViews as Json[]) {
    for (const transition of view.journal as Json[]) assert.equal(transition.decisions, undefined);
  }
  return { decisions: (shown.hostViews as Json[])[0]?.decisions, shown };
}

/** An integer clause's converted value, which carries Java's `Integer`. */
const int = (value: number): Json => ({ ...n(value), carrier: "integer" });

const occurrence = { processInstanceId: "I", elementId: "T", activation: 1, role: "element" };

test("a decision's journal fact holds its inputs and each rule the hit policy selected", () => {
  const { decisions, shown } = decided(ruleProgram({ resultVariable: "out", resultMapping: "collectEntries" }, [resource([grades("d", "ruleOrder")])]), { score: n(65) });
  assert.deepEqual(decisions, [{
    occurrence,
    evaluation: {
      decision: "d", inputs: [int(65)],
      matched: [{ ruleId: "r2", outputs: [s("mid")] }, { ruleId: "r3", outputs: [s("high")] }],
    },
  }], JSON.stringify(shown.result));
});

test("a rule the hit policy drops is not recorded, as CIB's listener reads the table after it", () => {
  const { decisions } = decided(ruleProgram({ resultVariable: "out", resultMapping: "singleEntry" }, [resource([grades("d", "first")])]), { score: n(65) });
  assert.deepEqual(decisions?.map((fact) => fact.evaluation.matched), [[{ ruleId: "r2", outputs: [s("mid")] }]]);
});

test("a decision without a result variable is recorded, its outputs in clause order", () => {
  const two = decision("d", table("unique", [input("score"), input("region", "string")], [output("grade"), output("limit", "integer")], [
    rule("r1", [tests(cmp("lt", 50)), any], [lit.str("low"), lit.num(10)]),
  ]));
  const matching = decided(ruleProgram({}, [resource([two])]), { region: s("north"), score: n(40) });
  assert.deepEqual(matching.decisions?.map((fact) => fact.evaluation),
    [{ decision: "d", inputs: [int(40), s("north")], matched: [{ ruleId: "r1", outputs: [s("low"), int(10)] }] }], JSON.stringify(matching.shown.result));
  assert.equal((matching.shown.hostViews as Json[])[0]?.writes?.some((fact: Json) => fact.name === "decisionResult"), false);
  const none = decided(ruleProgram({}, [resource([two])]), { region: s("north"), score: n(60) });
  assert.deepEqual(none.decisions?.map((fact) => fact.evaluation.matched), [[]]);
});
