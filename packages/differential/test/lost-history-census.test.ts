/** The census (`lost-history-census.ts`) over every committed input of the corpus's single-instance scenarios. */
import assert from "node:assert/strict";
import { after, test } from "node:test";

// guard-exception(16): harness: `runStep` only makes the states the census reads.
import { FailureTag, decodeProgram, firingStimulusFromJson, runStep, type State } from "@bpmn-lean/kernel";
import { withScriptResults } from "@bpmn-lean/temporal-host/testing";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { Census, unseenChange } from "./lost-history-census.ts";
import { scriptTimeoutMs } from "./pipeline-target-support.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "./scenario-discovery.ts";

const wireValue = (value: unknown): JsonValue => JSON.parse(JSON.stringify(value)) as JsonValue;
// Loaded before any registration: `after` would otherwise run in the pause of this await, before the first scenario.
const scenarios = await discoverScenarios();
const census = new Census();
after(() => census.report("single instances"));

test("a stable member that changes without a journal is found, and the thrown Signals alone are not", () => {
  const before = { logicalTimeMs: 1, status: "running" };
  assert.deepEqual(unseenChange(before, { ...before, logicalTimeMs: 2 }, 0), ["logicalTimeMs"]);
  assert.deepEqual(unseenChange(before, { ...before, broadcasts: [1] }, 0), []);
  assert.deepEqual(unseenChange(before, { ...before, logicalTimeMs: 2 }, 1), []);
});

for (const scenario of scenarios) {
  if (scenario.kind !== DiscoveredKind.Scenario) continue;
  test(`the committed inputs of ${scenario.relativePath}`, async () => {
    const input = await scenarioKernelInput(scenario.relativePath, scenario.document.bpmn, scenario.document.profile);
    if (input.kind === "refused") return;
    const programJson = wireValue(input.program);
    const document = withScriptResults(programJson, wireValue(scenario.document), { timeoutMs: scriptTimeoutMs }) as { stimuli: unknown[] };
    const program = decodeProgram(programJson);
    assert.ok(program.ok);
    let state: State | null = null;
    for (const [index, item] of document.stimuli.entries()) {
      const decoded = firingStimulusFromJson(item);
      assert.ok(decoded.ok);
      const [, stimulus, firing] = decoded.value;
      const outcome = runStep(program.value, state, stimulus, firing);
      if (outcome.ok) {
        census.committed(`${scenario.relativePath} stimulus ${String(index)}`, program.value, state, outcome.value);
        state = outcome.value;
      } else if (outcome.failure.tag !== FailureTag.Rejected) break;
    }
  });
}
