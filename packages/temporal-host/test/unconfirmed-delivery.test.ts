/**
 * Which instance the ingress hands an input to, or starts, and hears nothing from: nothing ends that by itself, so an operator
 * is told its name ([lifecycle](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself)). The compiled
 * Workflows, Activities and clients run on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause, type PopulationStand } from "@bpmn-lean/temporal-host/host";

import type { JsonValue } from "../src/port.ts";
import { boundarySequence, startedBy } from "./fixtures/boundary-sequence.ts";
import { hosted, withInstance } from "./fixtures/standing-host.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { processInstanceWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { silentIn } = await load("silent-places") as typeof import("../src/silent-places.ts");

const minute = 60_000;
type Temporal = Awaited<ReturnType<typeof hosted>>["temporal"];
const passes = async (temporal: Temporal, minutes: number): Promise<void> => {
  const until = temporal.now + minutes * minute;
  await temporal.settle(() => temporal.now >= until, { limit: 50_000 });
};
async function stands(temporal: Temporal): Promise<readonly PopulationStand[]> {
  let told: readonly PopulationStand[] | undefined;
  void temporal.as("an operator", () => new PopulationClient(temporal.client(), "P", { scheduling: "external" as never, historyEventBudget: null }).standing())
    .then((answered) => { told = answered.stands; });
  await temporal.settle(() => told !== undefined, { patient: false, limit: 5_000 });
  return told ?? assert.fail("the population tells nothing of itself");
}
/** What is told of the instance waited for, without the time. */
const named = (told: readonly PopulationStand[]) => told.map((stand) => stand.cause !== PopulationStandCause.InstanceSilent ? stand.cause
  : [stand.asked, stand.chain.workflowId, stand.others, stand.message]);
/** The Message of the model's ID `messageId`, sent to one version. */
const toVersion = (messageId: string, deploymentId: number): JsonValue => ({ channel: { kind: "directMessage", messageId }, definition: { deploymentId } });

test("an instance that does not confirm a Message is named with it after two minutes, in one line however long it lasts, and no more once it does", async () => {
  const { temporal, population, calling, before, ends, took } = await withInstance();
  ends("deliverInOrder");
  before("deliverInOrder", () => { temporal.breaks("One"); });
  const began = temporal.now;
  calling(() => population.command("publish", { commandId: "m1", address: toVersion("M", 1) as never, criteria: [], variables: [], mode: "executionsOnly" }));
  await passes(temporal, 1);
  assert.deepEqual(await stands(temporal), []);
  await passes(temporal, 2);
  const told = await stands(temporal);
  const waits = ["delivery", "One", 0, { deploymentId: 1, messageId: "M" }];
  assert.deepEqual(named(told), [waits]);
  assert.ok(told[0]!.sinceMs! >= began && told[0]!.sinceMs! < began + minute, String(told[0]!.sinceMs));
  await passes(temporal, 20);
  assert.deepEqual(named(await stands(temporal)), [waits], "nothing gives it up, and it is told once");
  temporal.mends("One");
  await temporal.settle();
  assert.deepEqual([await stands(temporal), took()], [[], 1]);
});

test("one that does not confirm a Signal is named too, and no Message with it", async () => {
  const { temporal, population, settled, deploying, starting, calling, before, ends } = await hosted();
  ends("deliverInOrder");
  const listener = await boundarySequence("signal", false, ["H1", ["S"]]);
  assert.ok("deploymentId" in await settled(deploying("listener", listener), true));
  assert.equal((await settled(starting("One", listener), true)).outcome, "committed");
  before("deliverInOrder", () => { temporal.breaks("One"); });
  calling(() => population.command("broadcast", { commandId: "all", address: { name: "S" }, variables: [] }));
  await passes(temporal, 3);
  assert.deepEqual(named(await stands(temporal)), [["delivery", "One", 0, null]]);
});

test("an instance that does not confirm its start is named with the Message that starts it", async () => {
  const { temporal, population, settled, deploying, calling, before, ends } = await hosted();
  ends("startPopulation");
  assert.ok("deploymentId" in await settled(deploying("started", await startedBy("message", "N")), true));
  let started = "";
  before("startPopulation", (request) => {
    started = processInstanceWorkflowId("P", (request as { readonly instanceId: string }).instanceId);
    temporal.breaks(started);
  });
  const sent = calling(() => population.command("publish", { commandId: "m1", address: toVersion("N", 1) as never, criteria: [], variables: [], mode: "any" }));
  await passes(temporal, 3);
  assert.deepEqual(named(await stands(temporal)), [["start", started, 0, { deploymentId: 1, messageId: "N" }]]);
  temporal.mends(started);
  assert.ok(await temporal.settle(() => sent.settled, { limit: 20_000 }));
  assert.deepEqual(await stands(temporal), []);
});

test("an instance that is asked for the first time is not named, however long the call waited for a Worker before", async () => {
  const { temporal, population, settled, deploying, calling, before, ends } = await hosted();
  ends("startPopulation");
  assert.ok("deploymentId" in await settled(deploying("started", await startedBy("message", "N")), true));
  // The second look for who takes the Message is the step before the start, which then finds no Worker.
  before("askReceivers", () => { before("askReceivers", () => { temporal.stopPolling("q"); }); });
  let asked = false;
  before("startPopulation", (request) => {
    asked = true;
    temporal.breaks(processInstanceWorkflowId("P", (request as { readonly instanceId: string }).instanceId));
  });
  calling(() => population.command("publish", { commandId: "m1", address: toVersion("N", 1) as never, criteria: [], variables: [], mode: "any" }));
  await passes(temporal, 3);
  assert.deepEqual([asked, await stands(temporal)], [false, []]);
  temporal.startPolling("q");
  await passes(temporal, 0.5);
  assert.deepEqual([asked, await stands(temporal)], [true, []], "a healthy instance may still answer the first time");
  await passes(temporal, 1);
  assert.deepEqual(named(await stands(temporal)).length, 1);
});

test("a start that never got through its first step is given up by terminating its instance: its sender reads so, and the next Message starts one", async () => {
  const { temporal, population, settled, deploying, calling, before, ends } = await hosted();
  ends("startPopulation");
  assert.ok("deploymentId" in await settled(deploying("started", await startedBy("message", "N")), true));
  let started = "";
  before("startPopulation", (request) => {
    started = processInstanceWorkflowId("P", (request as { readonly instanceId: string }).instanceId);
    temporal.breaks(started);
  });
  const publish = (commandId: string) => calling(() => population.command("publish", { commandId, address: toVersion("N", 1) as never, criteria: [], variables: [], mode: "any" }));
  const [first, behind] = [publish("m1"), publish("m2")];
  await passes(temporal, 3);
  assert.deepEqual([named(await stands(temporal)).length, first.settled, behind.settled], [1, false, false]);
  temporal.terminate(started);
  assert.ok(await temporal.settle(() => first.settled && behind.settled, { limit: 20_000 }));
  const entries = [first, behind].map(({ answer }) => (answer as unknown as { readonly resolution: { readonly entries: readonly Readonly<Record<string, unknown>>[] } }).resolution.entries
    .map(({ kind, code, deploymentId }) => [kind, code ?? deploymentId]));
  assert.deepEqual(entries, [[["failed", "workflow-closed"]], [["started", 1]]]);
  assert.deepEqual(await stands(temporal), []);
});

test("a delivery that nobody went on with for more than three minutes says nothing of its instance any more", () => {
  for (const activity of ["deliverInOrder", "startPopulation"] as const) {
    assert.deepEqual([silentIn(activity, { workflowId: "One", seenMs: 1 }, 3 * minute)?.workflowId, silentIn(activity, { workflowId: "One", seenMs: 1 }, 3 * minute + 2)], ["One", null]);
  }
});
