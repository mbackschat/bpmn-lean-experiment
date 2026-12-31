/**
 * An instance that threw Signals and then answers nobody holds up neither their receivers nor the Messages behind them: its
 * history tells what it threw, as its first offer to the ingress holds it, or the argument of its Run where an earlier Run
 * offered it. They act once, as the history also tells that they are dealt with. The population's compiled Workflows,
 * Activities and clients run on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PopulationStandCause, type PopulationStand } from "@bpmn-lean/temporal-host/host";

import type { EmitRequest } from "../src/population-contract.ts";
import { chainOf, hosted, reached, waitsAt } from "./fixtures/hosted-population.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { populationCapacity } = await load("population") as { populationCapacity: { ledger: number } };
const { populationEmitUpdate } = await load("protocol") as typeof import("../src/protocol.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const R = chainOf("R");
const asking = `pendingIntents? ${R}`;

/** The hand-off of the Signal `R` threw, as its Run offered it. */
const offered = ({ temporal }: World) => {
  const [, [request]] = temporal.run(R)!.scheduled.find(([name]) => name === "offerEmit") ?? assert.fail("R offered its Signals");
  return (request as EmitRequest).reference;
};

/** Why the population stands, as an operator hears it. */
async function stands({ temporal }: World): Promise<readonly PopulationStand[]> {
  let told: readonly PopulationStand[] | undefined;
  void temporal.as("an operator", () => new PopulationClient(temporal.client(), "P", { scheduling: "external" as never, historyEventBudget: null }).standing())
    .then((answered) => { told = answered.stands; });
  await temporal.settle(() => told !== undefined, { limit: 2_000 });
  return told ?? assert.fail("the population tells nothing of itself");
}

/** `R` throws a Signal and no Worker can replay it from the moment the ingress asks what it threw. */
async function brokenOwing({ temporal, deliver, answer, holds }: World): Promise<void> {
  holds(({ label }) => label === asking);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(asking)), "the ingress reads R's Signals");
  temporal.breaks(R);
  holds(() => false);
}

test("the Signal of an instance that no Worker can replay any more reaches its receiver, and the Message behind it goes on", async () => {
  const world = await hosted();
  const { temporal, publish, answer } = world;
  await brokenOwing(world);
  assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  assert.equal(temporal.run(R)?.status, "RUNNING");
  temporal.mends(R);
  assert.deepEqual(reached(await answer(publish("once it runs", "Q"))), ["committed", "R", undefined]);
  assert.equal(temporal.run(R)?.status, "COMPLETED", "it heard that its Signal is dealt with");
});

test("so does one that an earlier Run of the instance threw", async () => {
  const world = await hosted();
  const { temporal, publish, deliver, answer, holds, rollOver, touch } = world;
  holds(({ label }) => label === asking);
  await answer(deliver("R", "First", "N"));
  assert.ok(await temporal.settle(() => temporal.waits(asking)), "the ingress reads R's Signals");
  await rollOver("R", () => touch("R"));
  temporal.breaks(R);
  holds(() => false);
  assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
});

// Nothing but a replay tells a hand-off that no offer brought, and to take it for none would lose its Signals.
test("the ingress waits for a silent instance whose history does not tell what it threw, until a Worker can replay it, and an operator hears which one it is", async () => {
  const world = await hosted();
  const { temporal, publish, answer } = world;
  const { scheduled } = temporal.run(R)!;
  await brokenOwing(world);
  const offers = scheduled.splice(0, scheduled.length, ...scheduled.filter(([name]) => name !== "offerEmit"));
  assert.ok(offers.length > scheduled.length);
  const behind = publish("behind", "Z");
  await assert.rejects(answer(behind), { name: "PopulationStandsError", code: "host.population.receiverUnanswered" });
  const silent = (await stands(world)).find((stand) => stand.cause === PopulationStandCause.InstanceSilent);
  assert.deepEqual([silent?.chain.workflowId, silent?.others], [R, 0]);
  temporal.mends(R);
  assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  assert.deepEqual(await stands(world), []);
});

test("the refusal of a registration holds up nobody beside an instance that no Worker can replay, which halts once one can", async () => {
  const world = await hosted();
  const { temporal, publish, answer, refuses, holds } = world;
  const refusing = ({ actor }: { readonly actor: string }): boolean => actor.startsWith("refuseRegistration");
  let begun = false;
  holds((move) => refusing(move) && (begun = true));
  refuses(({ workflowId, addresses }) => workflowId === R && addresses.length > 0 ? "host.population.registryShardFull" : null);
  const first = publish("first", "N");
  assert.ok(await temporal.settle(() => begun, { patient: false }));
  temporal.breaks(R);
  holds(() => false);
  assert.deepEqual(reached(await answer(first)), ["committed", "R", [["delivered", "L"]]]);
  assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  refuses(() => null);
  temporal.mends(R);
  await temporal.settle();
  assert.equal(temporal.run(R)?.status, "COMPLETED", "it heard of the refusal, halted and withdrew");
});

test("the Signal of a silent instance reaches nobody a second time once the ingress forgot it", async (context) => {
  const { ledger } = populationCapacity;
  context.after(() => { populationCapacity.ledger = ledger; });
  populationCapacity.ledger = 1;
  const world = await hosted();
  const { temporal, start, publish, answer } = world;
  await brokenOwing(world);
  assert.deepEqual(reached(await answer(publish("performed", "nobody"))), ["noMatch", undefined, undefined]);
  assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
  await start("L2", "L");
  void temporal.as("a late request", () => temporal.client().workflow.getHandle(populationIngressWorkflowId("P"))
    .executeUpdate(populationEmitUpdate, { args: [{ reference: offered(world), behind: null }], updateId: "late" }));
  await temporal.settle();
  assert.ok(waitsAt(temporal, "L2", "Heard"), "no Signal arrived");
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined], "the ingress goes on");
});
