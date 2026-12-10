/**
 * `Population.overrideJobPriority` (CIB-LIM-0173): a job definition's overriding priority, set with or without cascade
 * or cleared, is answered `unsupported` with `job-priority-override` while the kernel refuses priorities, and
 * changes no instance and no deployment.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runPopulation } from "./lean-paired.ts";

import { activity, base, duration, replace, start, userWork, wired } from "./admission-refusal-support.ts";

type Json = Record<string, unknown>;

const program = ((): Json => {
  const wiredProgram = wired(replace(replace(base(), "S", start("S", duration("PT1H"))), "T", activity("T", userWork())));
  return { ...wiredProgram, identity: { ...(wiredProgram.identity as Json), processId: "Batch", sourceSha256: "Batch-sha" } };
})();

const override = (commandId: string, priority: string | null, cascade: boolean): Json => ({
  kind: "overrideJobPriority", commandId, deploymentId: 1, definition: { element: "S", subject: "element", kind: "timer" }, priority, cascade,
  at: 10,
});

test("a job definition's overriding priority, set, cascaded or cleared, is unsupported and changes nothing", () => {
  const steps = [{ kind: "deploy", definitionRef: "d1", at: 0 }, override("set", "7", false), override("cascade", "-3", true), override("clear", null, false)];
  const scenario = {
    kind: "populationScenario", id: "population-job-priority", profile: "bpmn-2.0.2", steps,
    definitions: [{ definitionRef: "d1", bpmn: { id: "d1", relativePath: "scenarios/d1.bpmn", sha256: "Batch-sha", sourceOverlay: null } }],
  };
  const result = runPopulation([program], scenario, steps.map((step) => JSON.stringify(step))) as Json;
  const unsupported = { kind: "unsupported", code: "job-priority-override" };
  assert.deepEqual((result.steps as Json[]).map((step) => step.resolution), [unsupported, unsupported, unsupported]);
  assert.deepEqual(result.processStates, []);
});
