import assert from "node:assert/strict";
import { test } from "node:test";

import { CompletionRefusalReason, decodeEngineRefusal, isEngineRefusalReason } from "@bpmn-lean/platform-contracts";

test("a refusal has an outcome and a code, and a reason where one of a completion fits that speaks of no task", () => {
  for (const refusal of [{ outcome: "rolledBack", code: "multiInstance.negativeCount" }, { outcome: "rejected", code: null, reason: "tooManyTimers" }]) {
    assert.deepEqual(decodeEngineRefusal(refusal, "refusal"), refusal);
  }
  for (const wrong of [undefined, null, "why", { outcome: "committed", code: null }, { outcome: "rejected", code: null, reason: "taskNotOpen" },
    { outcome: "rejected", code: null, reason: "entriesExpected" }, { outcome: "rolledBack", code: null, reason: "endsWithOutputs" }, { outcome: "rejected", code: null, reason: undefined }, { outcome: "rejected", code: "" },
    { outcome: "rejected" }, { outcome: "rejected", code: null, evidence: "private" }]) {
    assert.throws(() => decodeEngineRefusal(wrong, "refusal"), (error: unknown) => error instanceof TypeError && error.message.startsWith("refusal"));
  }
  assert.deepEqual(Object.values(CompletionRefusalReason).filter((reason) => !isEngineRefusalReason(reason)), ["taskNotOpen", "entriesExpected", "endsWithOutputs"]);
});
