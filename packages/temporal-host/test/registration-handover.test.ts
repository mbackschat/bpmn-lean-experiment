/**
 * The registration a chain hands to the population ingress with its answer (`Told`): the ingress makes it before it goes on,
 * the chain makes the same one itself, and the registry ends with the chain's last word whichever comes first, is repeated
 * or arrives late. The compiled Workflows, Activities and clients run on the stand-in for Temporal
 * (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { NamedRegistration } from "../src/population-contract.ts";
import type { KeyedRegistration, RegistrationRefusalCode, RegistrationVerdict } from "../src/population-registry.ts";
import { forked } from "./fixtures/closed-receiver.ts";
import { chainOf, hosted, reached, waitsAt } from "./fixtures/hosted-population.ts";

const { RegistrationOrder } = await import(new URL("../dist/registration-order.js", import.meta.url).href) as typeof import("../src/registration-order.ts");
const { populationIngressWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as typeof import("../src/population-address.ts");

type World = Awaited<ReturnType<typeof hosted>>;
const R = chainOf("R");
/** What the chain of `R` sent the ingress under the name `update`, in the ingress's current Run. */
const sentBy = ({ temporal }: World, update: string): number =>
  [...temporal.run(populationIngressWorkflowId("P"))!.updates.values()].filter(({ name, args: [given] }) =>
    name === update && (given as { readonly workflowId?: string }).workflowId === R).length;
/** What the shard was told of `R` from the registration `from` on: how many addresses each held. */
const toldOf = ({ atShard }: World, from = 0): readonly number[] => atShard.slice(from).filter(([chain]) => chain === R).map(([, , addresses]) => addresses);
const hangs = (): Promise<never> => new Promise(() => undefined);
const lets = ({ temporal }: World) => temporal.settle(() => false, { patient: false, limit: 3_000 });

test("a delivery is answered without the chain's own registration, and the next command finds the wait it opened", async () => {
  const world = await hosted();
  world.registers(hangs);
  assert.deepEqual(reached(await world.answer(world.publish("first", "N"))), ["committed", "R", [["delivered", "L"]]]);
  assert.deepEqual(reached(await world.answer(world.publish("second", "Q"))), ["committed", "R", undefined]);
});

test("the next command waits until the registration handed over is in the registry", async () => {
  const world = await hosted();
  const { temporal, publish, refuses } = world;
  world.registers(hangs);
  const { promise, resolve } = Promise.withResolvers<null>();
  refuses(({ workflowId }) => workflowId === R ? promise : null);
  const from = world.atShard.length;
  const first = publish("first", "N");
  await lets(world);
  assert.ok(waitsAt(temporal, "R", "Second"), "the chain committed");
  assert.deepEqual([first.answer, toldOf(world, from)], [undefined, []], "the caller has no answer before the registry has the wait");
  resolve(null);
  assert.deepEqual(reached(await world.answer(first)), ["committed", "R", [["delivered", "L"]]]);
  assert.deepEqual(toldOf(world, from), [1]);
});

test("a chain makes the registration it handed over by its name, and the shard is told once", async () => {
  const world = await hosted();
  const [from, whole] = [world.atShard.length, sentBy(world, "register")];
  await world.answer(world.publish("first", "N"));
  await lets(world);
  assert.deepEqual([toldOf(world, from), sentBy(world, "register") - whole, sentBy(world, "registrationVerdict")], [[1], 0, 1]);
});

test("an ingress that continues as new between the answer and the chain's own registration loses no address", async () => {
  const world = await hosted();
  const { temporal, holds, rolls, publish, answer } = world;
  const ingress = populationIngressWorkflowId("P");
  holds(({ actor }) => actor.startsWith(`registerPopulation of ${R}`));
  const first = publish("first", "N");
  assert.ok(await temporal.settle(() => first.answer !== undefined, { patient: false }));
  rolls(`task ${ingress}`);
  const none = publish("none", "Nobody");
  assert.ok(await temporal.settle(() => temporal.run(ingress)!.ordinal > 1, { limit: 2_000 }));
  rolls(null);
  assert.deepEqual(reached(await answer(none)), ["noMatch", undefined, undefined]);
  assert.equal(sentBy(world, "registrationVerdict"), 0, "the chain's own registration is still to come");
  holds(() => false);
  await lets(world);
  assert.deepEqual([sentBy(world, "registrationVerdict"), sentBy(world, "register")], [0, 1], "the new Run knows no name, writes nothing of it and is told the whole");
  assert.deepEqual(reached(await answer(publish("second", "Q"))), ["committed", "R", undefined]);
});

test("a chain that asks by name before the ingress has its answer waits for that answer", async () => {
  const world = await hosted();
  const { temporal, holds, publish, answer } = world;
  const whole = sentBy(world, "register");
  holds(({ label }) => label.startsWith("answer of populationDeliver"));
  const first = publish("first", "N");
  assert.ok(await temporal.settle(() => sentBy(world, "registrationVerdict") === 1, { patient: false }));
  await temporal.settle(() => first.answer !== undefined, { patient: false, limit: 200 }).catch(() => false);
  holds(() => false);
  assert.deepEqual(reached(await answer(first)), ["committed", "R", [["delivered", "L"]]]);
  await lets(world);
  assert.equal(sentBy(world, "register") - whole, 0);
});

test("a refused registration halts its chain before the population goes on, and the chain withdraws", async () => {
  const world = await hosted();
  const { temporal, publish, answer, refuses, holds } = world;
  holds(({ actor }) => actor.startsWith(`registerPopulation of ${R}`));
  refuses(({ workflowId, addresses }) => workflowId === R && addresses.length > 0 ? "host.population.registryShardFull" : null);
  assert.deepEqual(reached(await answer(publish("first", "N"))), ["committed", "R", [["delivered", "L"]]]);
  const { text } = temporal.peek(R, "hostView", 0) as { readonly text: string };
  assert.deepEqual((JSON.parse(text) as { readonly halt: unknown }).halt, { commandId: "host:population", outcome: "unsupported", code: "host.population.registryShardFull" });
  assert.equal(sentBy(world, "registrationVerdict"), 0, "the chain has it from the ingress, and did not ask yet");
  refuses(() => null);
  holds(() => false);
  assert.deepEqual(reached(await answer(publish("second", "Q"))), ["noMatch", undefined, undefined]);
  await lets(world);
  assert.equal(temporal.run(R)?.status, "COMPLETED");
  assert.equal(toldOf(world).at(-1), 0);
});

test("an answer that arrives after the instance ended puts no address back", async () => {
  const world = await hosted();
  const { temporal, publish, deliver, answer, loses, holds } = world;
  let losses = 0;
  loses(({ label }) => label === `answer of populationDeliver ${R}` && (losses += 1) <= 3);
  // The caller's input ends the instance in the Workflow Task that takes the delivery, so its own registration is the removal.
  const updates = () => [...temporal.run(R)!.updates.values()].map(({ name }) => name);
  let caller = false;
  holds(({ actor }) => !caller && actor === `task ${R}` && updates().includes("populationDeliver"));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => updates().includes("populationDeliver")));
  const ends = deliver("R", "Second", "Q");
  assert.ok(await temporal.settle(() => updates().includes("deliver")));
  caller = true;
  assert.equal((await answer(ends)).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.run(R)!.status === "COMPLETED"));
  assert.deepEqual([losses < 4, sent.answer, toldOf(world).at(-1)], [true, undefined, 0], "the ingress still waits for the answer");
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", [["delivered", "L"]]]);
  await lets(world);
  assert.equal(toldOf(world).at(-1), 0, "the last word at the shard is the removal");
});

const haltOf = ({ temporal }: World): unknown => (JSON.parse((temporal.peek(R, "hostView", 0) as { readonly text: string }).text) as { readonly halt: unknown }).halt;
/** Refuses the first registration of `R` that holds addresses from now on, as where key room becomes free after it. */
const refusesOnce = ({ refuses }: World): void => {
  let first: number | null = null;
  refuses(({ workflowId, revision, addresses }) => workflowId === R && addresses.length > 0 && (first ??= revision) === revision ? "host.population.registryShardFull" : null);
};

test("a refusal the ingress tells after a newer registration stands halts nobody", async () => {
  const world = await hosted(forked);
  const { temporal, publish, deliver, answer, holds } = world;
  const updates = () => [...temporal.run(R)!.updates.values()].map(({ name }) => name);
  const heard = () => temporal.run(R)!.signaled.some(({ name }) => name === "registrationRefused");
  let [caller, refused] = [false, false];
  refusesOnce(world);
  // The caller's input commits in the Workflow Task that takes the delivery, so the chain itself registers only what is due after both.
  holds(({ actor }) => !caller && actor === `task ${R}` && updates().includes("populationDeliver") ||
    actor.startsWith("refuseRegistration") || !refused && actor.startsWith(`registerPopulation of ${R}`));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => updates().includes("populationDeliver")));
  const second = deliver("R", "Second", "Q");
  assert.ok(await temporal.settle(() => updates().includes("deliver")));
  caller = true;
  assert.ok(await temporal.settle(() => world.atShard.at(-1)?.[3].kind === "refused", { patient: false }));
  refused = true;
  assert.equal((await answer(second)).outcome, "committed");
  assert.deepEqual([sent.answer, heard(), toldOf(world).at(-1)], [undefined, false, 2], "the newer registration stands before the refusal is told");
  holds(() => false);
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", undefined]);
  await lets(world);
  assert.deepEqual([heard(), haltOf(world)], [true, null]);
  assert.deepEqual(reached(await answer(publish("third", "Q2"))), ["committed", "R", undefined]);
});

test("the refusal of a chain's own registration that it hears after it handed over a newer one halts nobody", async () => {
  const world = await hosted(forked);
  const { publish, deliver, answer, registers } = world;
  const { promise, resolve } = Promise.withResolvers<void>();
  refusesOnce(world);
  registers(async (make) => {
    const verdict = await make();
    if (verdict.kind === "refused") await promise;
    return verdict;
  });
  const first = deliver("R", "First", "N");
  await lets(world);
  assert.deepEqual([first.answer, world.atShard.at(-1)?.[3].kind], [undefined, "refused"]);
  assert.deepEqual(reached(await answer(publish("second", "Q"))), ["committed", "R", undefined]);
  resolve();
  assert.equal((await answer(first)).outcome, "committed");
  await lets(world);
  assert.equal(haltOf(world), null);
  assert.deepEqual(reached(await answer(publish("third", "N2"))), ["committed", "R", undefined]);
});

/** An order over a shard that answers when told to; `reached` is the chain under way. */
function order(kept = 2) {
  const arrived: { readonly revision: number; readonly addresses: number; readonly answer: (verdict: RegistrationVerdict) => void }[] = [];
  const world = { reached: null as string | null };
  const taken = new RegistrationOrder((registration) => new Promise((answer) => {
    arrived.push({ revision: registration.revision, addresses: registration.addresses.length, answer });
  }), () => world.reached, kept);
  const named = (workflowId: string, revision: number, addresses: number): NamedRegistration =>
    ({ reach: "a reach", id: `${workflowId}#${String(revision)}#${String(addresses)}`, workflowId, processInstanceId: workflowId, revision });
  const take = (workflowId: string, revision: number, addresses: number, handedOver = false) => {
    const registration: KeyedRegistration = { workflowId, processInstanceId: workflowId, deploymentId: 1, revision,
      addresses: Array.from({ length: addresses }, (_, index) => ({ signal: String(index) })) };
    return taken.take({ id: named(workflowId, revision, addresses).id, registration }, handedOver);
  };
  return { arrived, world, take, verdict: (workflowId: string, revision: number, addresses: number) => taken.verdict(named(workflowId, revision, addresses)) };
}
const [current, superseded]: readonly [RegistrationVerdict, RegistrationVerdict] = [{ kind: "current" }, { kind: "superseded" }];
/** The order hands a refusal on as it is, whatever its code. */
const refusal = (code: string): RegistrationVerdict => ({ kind: "refused", code: code as RegistrationRefusalCode });
const turn = (): Promise<void> => new Promise((resolve) => setImmediate(resolve));
const atShard = ({ arrived }: ReturnType<typeof order>): unknown => arrived.map(({ revision, addresses }) => [revision, addresses]);

test("one chain's registrations reach the shard one at a time, in the order taken, and an older one not at all", async () => {
  const held = order();
  const verdicts = [held.take("W", 1, 1), held.take("W", 3, 2), held.take("W", 2, 1), held.take("W", 3, 2)];
  await turn();
  assert.deepEqual(atShard(held), [[1, 1]], "the second waits for the first");
  held.arrived[0]!.answer(current);
  await turn();
  assert.deepEqual(atShard(held), [[1, 1], [3, 2]]);
  held.arrived[1]!.answer(refusal("full"));
  assert.deepEqual(await Promise.all(verdicts), [superseded, refusal("full"), superseded, refusal("full")],
    "none is told what became of another, and the last one taken again is told what became of it");
  assert.equal(held.verdict("W", 3, 2), null, "forgotten, it was neither handed over nor reached");
});

test("a registration the shard took is the chain's current one until a later one is taken, whose verdict is its own", async () => {
  const held = order();
  held.world.reached = "W";
  const first = held.take("W", 1, 1);
  held.arrived[0]!.answer(current);
  assert.deepEqual([await first, await held.verdict("W", 1, 1)], [current, current]);
  const second = held.take("W", 2, 2);
  assert.deepEqual([await held.verdict("W", 1, 1), held.verdict("W", 3, 0)], [superseded, null], "though the later one is still on its way");
  await turn();
  held.arrived[1]!.answer(refusal("full"));
  assert.deepEqual([await second, await held.verdict("W", 1, 1), await held.verdict("W", 2, 2)], [refusal("full"), superseded, refusal("full")]);
});

test("a withdrawal is newer than the registration of its revision, and never the other way round", async () => {
  const held = order();
  held.world.reached = "W";
  void held.take("W", 1, 1);
  void held.take("W", 1, 0);
  void held.take("W", 1, 1);
  held.arrived[0]!.answer(refusal("full"));
  await turn();
  held.arrived[1]!.answer(current);
  await turn();
  void held.take("W", 1, 1);
  await turn();
  assert.deepEqual(atShard(held), [[1, 1], [1, 0]]);
});

test("the verdicts kept are those on what chains handed over, the newest first to stay", async () => {
  const held = order(2);
  for (const [chain, handedOver] of [["A", true], ["own", false], ["B", true], ["C", true]] as const) {
    void held.take(chain, 1, 1, handedOver);
    held.arrived.at(-1)!.answer(refusal(chain));
    await turn();
  }
  assert.deepEqual([held.verdict("A", 1, 1), held.verdict("own", 1, 1)], [null, null]);
  assert.deepEqual([await held.verdict("B", 1, 1), await held.verdict("C", 1, 1)], [refusal("B"), refusal("C")]);
  assert.equal(held.verdict("C", 1, 2), null, "other addresses at the same revision, as after a Reset, are not what the registry holds");
  assert.deepEqual(await held.verdict("C", 0, 1), superseded, "an older one is not told what became of the newer");
});

test("who only asks whether a registration is known leaves no rejection behind when the ingress is cancelled under it", async () => {
  const unhandled: unknown[] = [];
  const note = (error: unknown): void => { unhandled.push(error); };
  process.on("unhandledRejection", note);
  try {
    let cancel: (error: Error) => void = () => assert.fail();
    const order = new RegistrationOrder(() => new Promise((_, reject) => { cancel = reject; }), () => null, 1);
    const registration = { workflowId: "chain", processInstanceId: "instance", deploymentId: 1, revision: 1, addresses: [] } as unknown as KeyedRegistration;
    const asked = order.take({ id: "first", registration }, true);
    assert.notEqual(order.verdict({ workflowId: "chain", id: "first", revision: 1 }), null);
    cancel(new Error("cancelled"));
    await assert.rejects(asked, /cancelled/u);
    // Whoever waits for the verdict is told of it all the same.
    await assert.rejects(order.verdict({ workflowId: "chain", id: "first", revision: 1 }) ?? Promise.resolve(), /cancelled/u);
    await new Promise(setImmediate);
    assert.deepEqual(unhandled, []);
  } finally {
    process.off("unhandledRejection", note);
  }
});
