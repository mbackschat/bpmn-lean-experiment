/**
 * That a Run ends for a new one by what its Event History holds alone. The server keeps nothing of an Update that a validator refused, so
 * a rebuild runs without it. The SDK had asked the conditions after it where something else came in the same Workflow Task, and one that
 * read there what the Task had refreshed woke its waiter before another: the Run had sent its commands in an order that its rebuild does
 * not repeat. The stand-in refuses a condition that reads such a value (`lasting-info.ts`); here each long wait meets the server's word to
 * end, but for the driver of a Timer start, which `timer-driver.test.ts` has.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { flows, user } from "./fixtures/service-tasks.ts";
import { withInstance } from "./fixtures/standing-host.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const workflows = { ...await import(new URL("../dist/workflows.js", import.meta.url).href) as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];

/** How many Runs each Workflow of `type` has, and what broke the last one. */
const runsOf = (temporal: TemporalStandIn, type: string) => [...temporal.executions.values()].filter(([first]) => first!.type === type).map((runs) => [runs.length, runs.at(-1)!.taskFailure]);
/** Tells the Run that each Workflow of `type` has now to end, as its next Workflow Task does. */
const tell = (temporal: TemporalStandIn, type: string): void => {
  for (const runs of temporal.executions.values()) if (runs[0]!.type === type) runs.at(-1)!.info.continueAsNewSuggested = true;
};

for (const [what, type, wakes] of [
  ["an instance", "runProcess", "publishing"],
  ["an ingress", "runPopulationIngress", "publishing"],
  ["a registry shard", "runRegistryShard", "starting"],
  ["a key shard", "runKeyShard", "deploying"],
] as const) test(`${what} that waits goes on in a new Run once an input it takes brings the word to end`, async () => {
  const { temporal, settled, publishing, deploying, starting } = await withInstance();
  const before = runsOf(temporal, type);
  assert.ok(before.length > 0 && before.every(([runs]) => runs === 1), JSON.stringify(before));
  tell(temporal, type);
  await settled<unknown>(wakes === "publishing" ? publishing("m1") : wakes === "starting" ? starting("Two") : deploying("first again"), true);
  await temporal.settle(() => false, { patient: false });
  const after = runsOf(temporal, type).slice(0, before.length);
  // Of the two key shards the deployment writes only the one that holds its process.
  assert.deepEqual(after.filter(([runs]) => runs !== 1), [[2, null]]);
  assert.deepEqual(after.map(([, failure]) => failure), before.map(() => null));
});

test("an instance that ended and still owes a Signal goes on in a new Run once its own Timer brings the word to end", async () => {
  const program = await wireProgram("message", [], [user("Q"), `<bpmn:intermediateThrowEvent id="T"><bpmn:signalEventDefinition id="TD" signalRef="S"/></bpmn:intermediateThrowEvent>`,
    flows(["Start", "Q"], ["Q", "T"], ["T", "End"])].join(""), "S");
  const temporal = new TemporalStandIn({ workflows, scheduler: inOrder, activities: { registerPopulation: async () => ({ kind: "current" }), offerEmit: async () => ({ kind: "deferred", run: "the ingress Run" }) } });
  temporal.begin("runProcess", { workflowId: "W", args: [{ kind: "start", program, config: { scheduling: "durable", historyEventBudget: null }, population: { population: "P", deploymentId: 1 },
    start: { kind: "start", commandId: "start", instanceId: "I", variables: [] } }] }, null);
  await temporal.settle(() => false, { patient: false });
  const completing = temporal.as("who completes", () => temporal.client().workflow.getHandle("W").executeUpdate("command", { args: [{ kind: "command", commandId: "complete",
    occurrence: { processInstanceId: "I", elementId: "Q", activation: 1 }, action: { kind: "completeUserTask", values: [] } }], updateId: "complete" }));
  await temporal.settle(() => false, { patient: false });
  await completing;
  assert.deepEqual(runsOf(temporal, "runProcess"), [[1, null]]);
  tell(temporal, "runProcess");
  await temporal.settle(() => runsOf(temporal, "runProcess")[0]![0] !== 1, { limit: 1_000 });
  assert.deepEqual(runsOf(temporal, "runProcess"), [[2, null]]);
});
