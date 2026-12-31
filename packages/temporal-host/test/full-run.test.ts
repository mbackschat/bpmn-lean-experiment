/**
 * An instance whose Run has taken all the Updates it may stands until what it waits for is over, which can take days. Nobody
 * else waits for it: the ingress is told so of a delivery at once and goes on, and what it sends the instance by itself is no
 * Update. The population's compiled Workflows, Activities and clients run on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import { chainOf, hosted, reached, resolutionOf, waitsAt } from "./fixtures/hosted-population.ts";
import { serverUpdates } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { chainCapacity } = await load("capacity") as { chainCapacity: { populationUpdatesPerRun: number } };
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const full = "host.capacity.updates";
const updatesOf = ({ temporal }: World, instanceId: string) => temporal.run(chainOf(instanceId))!.updates;

/** Has the Run of `instanceId` hold every Update that the server takes in one Run, of which its Workflow knows nothing. */
function fill(world: World, instanceId: string): void {
  const updates = updatesOf(world, instanceId);
  const [any] = [...updates.values()];
  for (let n = updates.size; n < serverUpdates; n += 1) updates.set(`filled ${String(n)}`, any!);
}

/** From now on the Run of `instanceId` has taken as many Updates as the population may send one, and those of others have not. */
async function atTheMark(context: TestContext, world: World, instanceId: string): Promise<void> {
  const mark = chainCapacity.populationUpdatesPerRun;
  context.after(() => { chainCapacity.populationUpdatesPerRun = mark; });
  for (let sent = 0; sent < 10; sent += 1) await world.answer(world.touch(instanceId));
  chainCapacity.populationUpdatesPerRun = updatesOf(world, instanceId).size;
}

const failure = (answer: CommandAnswer | PopulationRefusal): unknown => {
  const { kind, target, code } = resolutionOf(answer) as { readonly kind: string; readonly target: { readonly processInstanceId: string }; readonly code: string };
  return [kind, target.processInstanceId, code];
};

/** An entry of a Signal's answer: a receiver that failed is named with its kind, one that was reached is an occurrence. */
type Entry = Readonly<{ kind: string; target: Readonly<{ processInstanceId?: string; occurrence?: { readonly processInstanceId: string } }> }>;
const receivers = (entries: readonly Entry[]): unknown => entries.map(({ kind, target }) => [kind, target.processInstanceId ?? target.occurrence?.processInstanceId]).sort();

const ways: readonly (readonly [name: string, fills: (context: TestContext, world: World, instanceId: string) => unknown])[] = [
  ["as many Updates as the population may send it", atTheMark],
  ["every Update that the server takes", (_context, world, instanceId) => { fill(world, instanceId); }],
];
for (const [name, fills] of ways) {
  test(`a Message to an instance whose Run took ${name} is refused, and the next instance gets its Message`, async (context) => {
    const world = await hosted();
    const { temporal, publish, answer } = world;
    assert.deepEqual(reached(await answer(publish("first", "N"))), ["committed", "R", [["delivered", "L"]]]);
    await fills(context, world, "R");
    const taken = updatesOf(world, "R").size;
    assert.deepEqual(failure(await answer(publish("to the full one", "Q"))), ["failed", "R", full]);
    assert.ok(waitsAt(temporal, "R", "Second"), "it still waits");
    assert.equal(updatesOf(world, "R").size, taken, "the refusal took no Update");
    assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  });

  test(`a Signal that meets an instance whose Run took ${name} reaches everybody else, and the operator is told of it`, async (context) => {
    const world = await hosted();
    const { temporal, publish, broadcast, answer, start } = world;
    await start("L2", "L");
    await fills(context, world, "L");
    const { cascade } = resolutionOf(await answer(publish("first", "N"))) as unknown as { readonly cascade: readonly Entry[] };
    assert.deepEqual(receivers(cascade), [["delivered", "L2"], ["failed", "L"]]);
    let told: Awaited<ReturnType<InstanceType<typeof PopulationClient>["standing"]>> | undefined;
    void temporal.as("an operator", () => new PopulationClient(temporal.client(), "P", { scheduling: "external" as never, historyEventBudget: null }).standing())
      .then((answered) => { told = answered; });
    await temporal.settle(() => told !== undefined);
    assert.deepEqual(told?.notices.failed.map(({ code, elementId, receiver, senderId }) => [code, elementId, receiver, senderId]),
      [[full, "Heard", { kind: "waits", processInstanceId: "L" }, "R"]]);
    assert.deepEqual(told?.stands, []);
    const { entries } = resolutionOf(await answer(broadcast("again", "S"))) as unknown as { readonly entries: readonly Entry[] };
    assert.deepEqual(receivers(entries), [["failed", "L"]]);
  });
}

test("an instance that threw a Signal and whose Run is full keeps nobody from the Message behind it", async () => {
  const world = await hosted();
  const { temporal, deliver, publish, answer, holds } = world;
  const settling = `emitSettled ${chainOf("R")}`;
  holds(({ label }) => label === settling);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(settling)), "the ingress tells R that its Signal is dealt with");
  fill(world, "R");
  holds(() => false);
  assert.deepEqual(reached(await answer(publish("behind", "Z"))), ["committed", "L", undefined]);
  const { owed } = JSON.parse((temporal.peek(chainOf("R"), "hostView", 0) as { readonly text: string }).text) as { readonly owed: unknown };
  assert.equal(owed, null, "and R knows it");
});

test("a delivery that was taken is answered as it was, though the Run has taken its last Update since", async (context) => {
  const world = await hosted();
  const { temporal, publish, answer, loses } = world;
  await answer(publish("first", "N"));
  let lost = false;
  loses(({ label }) => {
    if (lost || !label.startsWith("answer of") || !label.includes(`populationDeliver ${chainOf("R")}`)) return false;
    chainCapacity.populationUpdatesPerRun = 0;
    return lost = true;
  });
  const mark = chainCapacity.populationUpdatesPerRun;
  context.after(() => { chainCapacity.populationUpdatesPerRun = mark; });
  assert.deepEqual(reached(await answer(publish("taken", "Q"))), ["committed", "R", undefined]);
  assert.equal(lost, true);
  assert.equal(temporal.run(chainOf("R"))?.status, "COMPLETED");
});
