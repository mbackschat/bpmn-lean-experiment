/** What a person reads where a step is refused or held because an instance would wait for a Message without the value it is found by. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";

import { heldStepReasonText } from "../src/held-step-release.ts";
import { refusedDateMessage, refusedStartMessage } from "../src/start-refusal.ts";
import { refusalWithoutEntries } from "../src/work-refusal-without-entries.ts";

const { KeyMissing, KeyEmpty, KeyNotText } = CompletionRefusalReason;
const faults = { [KeyMissing]: "is missing", [KeyEmpty]: "is empty", [KeyNotText]: "is not a text, but for example a number" } as const;

test("each refusal says that the value is missing, empty or no text, and what has to change", () => {
  for (const reason of [KeyMissing, KeyEmpty, KeyNotText] as const) {
    const told = `would wait for a Message that finds it by a value, such as an order number, and that value ${faults[reason]}.`;
    const model = "that the model has to set this value, as a text, before the Process waits for the Message.";
    const refusal = { outcome: "unsupported", code: "engine.code", reason } as const;
    assert.equal(refusedStartMessage(refusal, "values"), `Nothing was started, and nothing runs. The Process instance ${told} If the start asks for the value, enter it; `
      + `if that does not help, tell whoever maintains the process model, with the code above. Tell them ${model} Starting again here makes a new start.`);
    for (const date of ["planned", "timer"] as const) assert.ok(refusedDateMessage("engine.code", date, reason).startsWith(`The Process instance ${told} `));
    assert.equal(refusalWithoutEntries({ kind: "semantic", outcome: "unsupported", reason }),
      `After this task the Process instance ${told} Nothing was changed, and the task stays open. Please tell whoever maintains the process model ${model}`);
  }
});

test("a held step names its own answer first, then another task, and cancelling only as what is left", () => {
  assert.match(heldStepReasonText.keyUnusable, /that value is missing, empty or no text\. If this step itself brings the value, have its handler corrected and then allow one more attempt\. If another open task of the instance sets it, complete that task first.*only if neither can bring it, cancel the Process instance under Operations/u);
});
