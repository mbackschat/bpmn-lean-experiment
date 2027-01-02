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

type Host = Awaited<ReturnType<typeof withInstance>>;

const workflows = { ...await import(new URL("../dist/workflows.js", import.meta.url).href) as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];

/** How many Runs each Workflow of `type` has, and what broke the last one. */
const runsOf = (temporal: TemporalStandIn, type: string) => [...temporal.executions.values()].filter(([first]) => first!.type === type).map((runs) => [runs.length, runs.at(-1)!.taskFailure]);
/** Tells the Run that each Workflow of `type` has now to end, as its next Workflow Task does. */
const tell = (temporal: TemporalStandIn, type: string): void => {
  for (const runs of temporal.executions.values()) if (runs[0]!.type === type) runs.at(-1)!.info.continueAsNewSuggested = true;
};

/** PROBE: an instance registers nowhere any more, so four of these have nothing that brings their input. They come back, or go for good, with the real step. */
const noRegistry = "PROBE: no instance registers";
const withoutSubject = new Set(["once it hears that a registration it has replaced was refused", "once an instance registers"]);

/** Each input is one that nothing but the word to end makes of interest to the wait it meets. */
const inputs: readonly (readonly [what: string, type: string, brings: (host: Host) => Promise<unknown>])[] = [
  ["an instance that waits goes on in a new Run once it hears that a Signal it no longer owes was settled", "runProcess",
    async ({ temporal }) => { temporal.signal(temporal.run("One")!, "emitSettled", [1_000]); }],
  ["an instance that waits goes on in a new Run once it hears that a registration it has replaced was refused", "runProcess",
    async ({ temporal }) => { temporal.signal(temporal.run("One")!, "registrationRefused", [{ revision: 1_000, code: "host.population.addressKeys" }]); }],
  ["an instance that waits goes on in a new Run once a command that met an old entry of its asks for its entries anew", "runProcess",
    async ({ temporal }) => { temporal.signal(temporal.run("One")!, "intakeRenew", [{ life: -1, revision: -1 }]); }],
  ["an ingress that waits goes on in a new Run once an instance registers", "runPopulationIngress", ({ settled, starting }) => settled(starting("Two"), true)],
  ["a registry shard that waits goes on in a new Run once an instance registers", "runRegistryShard", ({ settled, starting }) => settled(starting("Two"), true)],
  ["a key shard that waits goes on in a new Run once a deployment writes there", "runKeyShard", ({ settled, deploying }) => settled(deploying("first again"), true)],
];
for (const [what, type, brings] of inputs) test(what, { skip: [...withoutSubject].some((end) => what.endsWith(end)) ? noRegistry : false }, async () => {
  const host = await withInstance();
  const { temporal } = host;
  const before = runsOf(temporal, type);
  assert.ok(before.length > 0 && before.every(([runs]) => runs === 1), JSON.stringify(before));
  tell(temporal, type);
  await brings(host);
  await temporal.settle(() => false, { patient: false });
  const after = runsOf(temporal, type).slice(0, before.length);
  // Of the two key shards the deployment writes only the one that holds its process.
  assert.deepEqual(after.filter(([runs]) => runs !== 1), [[2, null]]);
  assert.deepEqual(after.map(([, failure]) => failure), before.map(() => null));
});

test("an ingress goes on in a new Run once the word to end comes while it registers an instance", { skip: noRegistry }, async () => {
  const { temporal, settled, starting, before } = await withInstance();
  before("registerAtShard", () => { tell(temporal, "runPopulationIngress"); });
  await settled(starting("Two"), true);
  await temporal.settle(() => false, { patient: false });
  assert.deepEqual(runsOf(temporal, "runPopulationIngress"), [[2, null]]);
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
