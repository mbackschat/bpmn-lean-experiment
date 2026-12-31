import assert from "node:assert/strict";
import { test } from "node:test";

const { engineRefusal } = await import(new URL("../dist/refusal-reason.js", import.meta.url).href) as typeof import("../src/refusal-reason.ts");

test("what the engine refuses has its outcome, the word of its code and the reason of a completion that speaks of no task", () => {
  assert.deepEqual(engineRefusal("rejected", "host.capacity.pendingTimers"), { outcome: "rejected", code: "host.capacity.pendingTimers", reason: "tooManyTimers" });
  assert.deepEqual(engineRefusal("rolledBack", "multiInstance.negativeCount"), { outcome: "rolledBack", code: "multiInstance.negativeCount" });
  assert.deepEqual(engineRefusal("rejected", "malformed-stimulus: secret"), { outcome: "rejected", code: "malformed-stimulus…" });
  assert.deepEqual(engineRefusal("rejected", "unknown-user-task"), { outcome: "rejected", code: "unknown-user-task" });
  assert.deepEqual(engineRefusal("unsupported", null), { outcome: "unsupported", code: null });
  for (const outcome of ["committed", "held"]) assert.throws(() => engineRefusal(outcome, null), TypeError);
});
