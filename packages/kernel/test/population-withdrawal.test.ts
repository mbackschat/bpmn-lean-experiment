/**
 * A population's withdrawal of a deployment, CIB's `RepositoryService#deleteDeployment`: the shape is carried and
 * refused until P2, so a withdrawal changes no registry. The expectations are the stable codes of the population
 * specification; no retained CIB answer exists, because the runner realizes no withdrawal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runPopulation } from "./lean-paired.ts";

import { activity, base, message, replace, start, text, userWork, wired } from "./admission-refusal-support.ts";

type Json = Record<string, unknown>;

/** A root Message start on `M_Order` named `Order`, then a User Task. */
const program = ((): Json => {
  const built = wired(replace(replace(base(), "S", start("S", message({ messageRef: "M_Order", name: text("Order") }))), "T",
    activity("T", userWork())));
  return { ...built, identity: { ...(built.identity as Json), processId: "Order", sourceSha256: "order-sha" } };
})();

function populate(steps: readonly Json[]): Json {
  const definitions = [{
    definitionRef: "d1", bpmn: { id: "d1", relativePath: "scenarios/d1.bpmn", sha256: "order-sha", sourceOverlay: null },
  }];
  const scenario = { kind: "populationScenario", id: "population-withdrawal", profile: "bpmn-2.0.2", definitions, steps };
  const deploys = steps.filter((step) => step.kind === "deploy").length;
  return runPopulation(Array.from({ length: Math.max(deploys, 1) }, () => program), scenario,
    steps.map((step) => JSON.stringify(step))) as Json;
}

const publish = { kind: "publish", commandId: "p1", address: { channel: { kind: "directMessage", messageId: "M_Order" } }, criteria: [],
  variables: [], mode: "startOnly" };

test("a withdrawal is unsupported until P2 and leaves the registry as it was; an unregistered deployment is rejected", () => {
  const result = populate([
    { kind: "deploy", definitionRef: "d1", at: 0 },
    { kind: "deploy", definitionRef: "d1", at: 10 },
    { kind: "withdraw", deploymentId: 2, at: 20 },
    { kind: "withdraw", deploymentId: 9 },
    publish,
  ]);
  assert.deepEqual(result.withdrawals, [
    { deploymentId: 2, at: 20, outcome: { kind: "unsupported", code: "deployment-withdrawal" } },
    { deploymentId: 9, at: 20, outcome: { kind: "rejected", code: "deployment-not-registered" } },
  ]);
  // Deployment 2 is still its key's current one: the start lands there, in version 2.
  assert.deepEqual((result.steps as Json[]).map((step) => step.resolution), [{
    kind: "fanOut", entries: [{ kind: "started", instanceId: "start:2:p1:1:2:1:S", deploymentId: 2, version: 2, startEvent: "S" }],
  }]);
});

test("a population that withdraws nothing answers no withdrawals member", () => {
  assert.ok(!("withdrawals" in populate([{ kind: "deploy", definitionRef: "d1", at: 0 }, publish])));
});
