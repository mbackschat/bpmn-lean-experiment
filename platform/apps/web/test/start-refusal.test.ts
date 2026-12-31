import assert from "node:assert/strict";
import { test } from "node:test";

import { CompletionRefusalReason, isEngineRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal } from "@bpmn-lean/platform-contracts";

import { refusedStartMessage } from "../src/start-refusal.ts";

const reasons = Object.values(CompletionRefusalReason).filter(isEngineRefusalReason);
const refusals: readonly (EngineRefusal | null)[] = [
  null,
  ...reasons.map((reason) => ({ outcome: "rejected", code: "some.code", reason }) as const),
  ...(["rolledBack", "rejected", "semanticFailure", "unsupported"] as const).map((outcome) => ({ outcome, code: "some.code" })),
];

test("each refused start says that nothing runs, what to do and that the next one is a new start", () => {
  for (const refusal of refusals) {
    for (const input of ["values", "businessKey"] as const) {
      const message = refusedStartMessage(refusal, input);
      assert.match(message, /^Nothing was started, and nothing runs\. /u);
      assert.match(message, input === "values" ? /Starting again here makes a new start\./u : /new start under a new publication ID\./u);
      assert.equal(/with the code above/u.test(message), refusal !== null, message);
      if (input === "businessKey") assert.doesNotMatch(message, /(?:Shorten|Shorter|Other values|Check)/u, "a Message start has no values to change");
      assert.doesNotMatch(message, /undefined|null|\.\.|;;| {2}/u);
    }
  }
  assert.equal(new Set(refusals.map((refusal) => refusedStartMessage(refusal, "values"))).size, refusals.length - 1, "a kernel's failure reads the same for both of its words");
});

test("a refusal whose reason is gone, one of the values and one of a script", () => {
  assert.match(refusedStartMessage(null, "values"), /Why the engine refused this start is no longer known/u);
  assert.match(refusedStartMessage({ outcome: "rolledBack", code: "multiInstance.negativeCount" }, "values"), /cannot take what the start brings.*Check the values/u);
  assert.match(refusedStartMessage({ outcome: "rejected", code: "c", reason: CompletionRefusalReason.TooMuchForScript }, "values"),
    /The start leads to a Script that names more text.*64 KiB.*name fewer variables then\. Each of the words this/u);
  assert.doesNotMatch(refusedStartMessage({ outcome: "rejected", code: null }, "values"), /code above/u);
});
