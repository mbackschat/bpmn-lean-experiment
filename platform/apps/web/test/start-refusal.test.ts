import assert from "node:assert/strict";
import { test } from "node:test";

import { CompletionRefusalReason, isEngineRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal } from "@bpmn-lean/platform-contracts";

import { refusedDateMessage, refusedStartMessage } from "../src/start-refusal.ts";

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

test("a date that started nothing says what helps at a planned date and at the Timer of the process, where nobody can plan one", () => {
  const superseded = ["planned", "timer"].map((date) => refusedDateMessage("timer-start-superseded", date as "planned" | "timer"));
  for (const message of superseded) assert.match(message, /^A newer version of the process was deployed before this date, and only the newest one starts at its dates\./u);
  assert.match(superseded[0]!, / Plan a date of that version\.$/u);
  assert.doesNotMatch(superseded[1]!, /[Pp]lan/u);
  assert.match(refusedDateMessage("timer-start-occurrence-consumed", "planned"), /as by the timer of the process itself/u);
  assert.match(refusedDateMessage("timer-start-occurrence-consumed", "timer"), /as at a planned date/u);
  for (const date of ["planned", "timer"] as const) {
    const early = refusedDateMessage("timer-not-due", date);
    assert.match(early, /^The engine's clock was still before this date/u);
    assert.match(early, / Before you start the process by hand, look in the list of Process instances: if the timer of the process is active, it asks again and can still start an instance for this date\.$/u);
    assert.doesNotMatch(early, /maintains the process model/u);
    const lost = refusedDateMessage("host.population.deploymentLost", date);
    assert.match(lost, /The engine no longer has this version.*Tell whoever runs the platform, with the code host\.population\.deploymentLost\.$/u);
    assert.doesNotMatch(lost, /maintains the process model/u);
    assert.match(refusedDateMessage("some-code", date), /^Tell whoever maintains the process model, with the code some-code\.$/u);
  }
});

test("a Message start that demands content says that no other key helps and what to change in the model", () => {
  const told = refusedStartMessage({ outcome: "rejected", code: "message-payload-required" }, "businessKey");
  assert.match(told, /^Nothing was started, and nothing runs\. The Start Event stores what the Message brings, and the platform cannot send a Message with content yet\. No other business key helps: /u);
  assert.match(told, /remove the data output from the Start Event, or add a Start Event without a trigger/u);
  assert.doesNotMatch(told, /Publishing again/u);
});
