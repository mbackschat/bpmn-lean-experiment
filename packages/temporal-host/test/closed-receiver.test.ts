/**
 * A chain whose Workflow closes from outside, because an operator terminates or cancels it or its Run fails: before a scan
 * asks it whether it waits, before its delivery or its start is answered, or before the Signals it handed over are read.
 * An Activity runs without end until it answers, and the ingress takes one item at a time, so a chain that never answers
 * would stop every later command of the population. The compiled Workflows, Activities and clients run on the stand-in for
 * Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { startedInstanceId } from "@bpmn-lean/kernel";
import { ApplicationFailure } from "@temporalio/activity";
import { ServiceError } from "@temporalio/client";

import type { CommandAnswer, PopulationRefusal, RegistrationRequest } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { quiet, started } from "./fixtures/closed-receiver.ts";
import { chainOf, hosted, reached, resolutionOf, waitsAt, type Role } from "./fixtures/hosted-population.ts";
import type { TemporalStandIn } from "./temporal-stand-in.ts";

test("a receiver terminated after it committed a delivery, before it registered its addresses, answers what it committed", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => new Promise(() => undefined));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => waitsAt(temporal, "R", "Second")));
  temporal.terminate(chainOf("R"));
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", [["delivered", "L"]]]);
  assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["committed", "L", undefined]);
});

test("a receiver cancelled after it committed a delivery, before its addresses were registered, answers what it committed", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => new Promise(() => undefined));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => waitsAt(temporal, "R", "Second")));
  temporal.cancel(chainOf("R"));
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", [["delivered", "L"]]]);
  assert.equal(temporal.run(chainOf("R"))?.status, "CANCELLED");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["committed", "L", undefined]);
});

test("a receiver whose Run fails because its registration fails for good answers what it committed", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => Promise.reject(ApplicationFailure.create({ message: "the service refuses the registration", type: "TemporalInvalidArgument" })));
  assert.deepEqual(reached(await answer(publish("first", "N"))), ["committed", "R", [["delivered", "L"]]]);
  assert.equal(temporal.run(chainOf("R"))?.status, "FAILED");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["committed", "L", undefined]);
});

test("a receiver terminated with the delivery on its way, before it took it, is told as closed and no Signal follows", async () => {
  const { temporal, publish, answer } = await hosted();
  const sent = publish("first", "N");
  const onItsWay = () => [...temporal.run(chainOf("R"))!.updates.values()].some(({ name }) => name === "populationDeliver");
  assert.ok(await temporal.settle(onItsWay));
  assert.ok(waitsAt(temporal, "R", "First"), "nothing committed");
  temporal.terminate(chainOf("R"));
  const { kind, code } = resolutionOf(await answer(sent)) as { readonly kind: string; readonly code: string };
  assert.deepEqual([kind, code], ["failed", "workflow-closed"]);
  assert.ok(waitsAt(temporal, "L", "Heard"), "no Signal arrived");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["noMatch", undefined, undefined]);
});

/** What a broadcast reached, in its recorded order. */
const heard = (answer: CommandAnswer | PopulationRefusal): unknown =>
  (resolutionOf(answer) as { readonly entries: readonly { readonly kind: string; readonly target: { readonly processInstanceId: string } }[] })
    .entries.map((entry) => [entry.kind, entry.target.processInstanceId]);

/** How an instance that waits and is registered comes to be closed when a scan asks it. */
const closings = [
  ["terminated while it waited", async ({ temporal, start }: Awaited<ReturnType<typeof hosted>>, instanceId: string, role: Role) => {
    await start(instanceId, role);
    temporal.terminate(chainOf(instanceId));
  }],
  ["terminated before its Run's first Workflow Task", ({ startUntasked }: Awaited<ReturnType<typeof hosted>>, instanceId: string, role: Role) =>
    startUntasked(instanceId, role)],
] as const;

for (const [how, close] of closings) {
  test(`a Message finds no receiver in an instance ${how}, alone, beside a live one and beside two`, async () => {
    const world = await hosted();
    const { temporal, publish, answer, start } = world;
    temporal.terminate(chainOf("R"));
    await close(world, "Dead", "R");
    assert.deepEqual(reached(await answer(publish("alone", "N"))), ["noMatch", undefined, undefined]);
    await start("R1", "R");
    assert.deepEqual(reached(await answer(publish("beside one", "N"))), ["committed", "R1", [["delivered", "L"]]]);
    await start("R2", "R");
    await start("R3", "R");
    assert.deepEqual(reached(await answer(publish("beside two", "N"))), ["ambiguous", undefined, undefined]);
    assert.deepEqual(reached(await answer(publish("another", "Z"))), ["committed", "L", undefined]);
  });

  test(`a Signal finds no receiver in an instance ${how}, broadcast or thrown by a step`, async () => {
    const world = await hosted();
    const { broadcast, publish, answer, start } = world;
    await close(world, "Dead", "L");
    assert.deepEqual(reached(await answer(publish("thrown", "N"))), ["committed", "R", [["delivered", "L"]]]);
    await start("L1", "L");
    assert.deepEqual(heard(await answer(broadcast("broadcast", "S"))), [["delivered", "L1"]]);
    assert.deepEqual(heard(await answer(broadcast("again", "S"))), []);
  });
}

test("an instance that completes between a scan's lookup and its Query is no receiver", async () => {
  const { temporal, publish, broadcast, deliver, answer, holds } = await hosted();
  assert.deepEqual(heard(await answer(broadcast("on", "S"))), [["delivered", "L"]]);
  const query = `messageReceivers? ${chainOf("L")}`;
  // The scan found L registered and is about to ask it; the direct delivery that ends L goes first.
  let asking = false;
  holds(({ label }) => {
    asking ||= label === query;
    return label === (asking ? query : `deliver ${chainOf("L")}`);
  });
  const sent = publish("late", "Z");
  assert.equal((await answer(deliver("L", "Last", "Z"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.run(chainOf("L"))?.status === "COMPLETED"));
  assert.ok(asking && !temporal.history.includes(query), "asked only once it completed");
  assert.deepEqual(reached(await answer(sent)), ["noMatch", undefined, undefined]);
});

/** The instance the Message `N` of the command `first` starts in the deployment `deployStarted` makes. */
const startedInstance = startedInstanceId("first", 3, "Start");
/** What a publication's single start did: its entry's kind and the code of its failure. */
const startedAs = (answer: CommandAnswer | PopulationRefusal): unknown => {
  const { entries } = resolutionOf(answer) as { readonly entries: readonly { readonly kind: string; readonly code?: string }[] };
  return entries.map(({ kind, code }) => [kind, code]);
};

/** How a chain a caller started holds the identity of a population start and is closed when that start arrives. */
const holders = [
  ["terminated while it waited", async ({ temporal, start }: Awaited<ReturnType<typeof hosted>>) => {
    await start(startedInstance, "L");
    temporal.terminate(chainOf(startedInstance));
  }],
  ["whose second Run closed before its first Workflow Task", ({ startUntasked }: Awaited<ReturnType<typeof hosted>>) => startUntasked(startedInstance, "L")],
  ["whose only Run closed before its first Workflow Task", async ({ temporal, start, holds }: Awaited<ReturnType<typeof hosted>>) => {
    holds(({ actor }) => actor === `task ${chainOf(startedInstance)}`);
    start(startedInstance, "L").catch(() => undefined);
    assert.ok(await temporal.settle(() => temporal.run(chainOf(startedInstance)) !== undefined));
    temporal.terminate(chainOf(startedInstance));
  }],
] as const;

for (const [how, close] of holders) {
  test(`a population start finds its identity in use by a caller's chain ${how}`, async () => {
    const world = await hosted();
    const { temporal, publish, answer, deployStarted } = world;
    await deployStarted();
    temporal.terminate(chainOf("R"));
    await close(world);
    assert.deepEqual(startedAs(await answer(publish("first", "N", "any"))), [["failed", "host.population.instanceIdentityInUse"]]);
    assert.deepEqual(reached(await answer(publish("later", "Q"))), ["noMatch", undefined, undefined]);
  });
}

test("a population start whose answer was lost is told what it did once its chain rolled over and closed before a Workflow Task", async () => {
  const { temporal, publish, answer, deployStarted, closeUntasked, loses } = await hosted();
  await deployStarted();
  temporal.terminate(chainOf("R"));
  let losses = 0;
  loses(({ label }) => label === `answer of populationStart ${chainOf(startedInstance)}` && (losses += 1) === 1);
  let sent: ReturnType<typeof publish> | undefined;
  await closeUntasked(startedInstance, () => { sent = publish("first", "N", "any"); });
  assert.deepEqual(startedAs(await answer(sent!)), [["started", undefined]]);
  assert.equal(losses, 1);
  assert.deepEqual(reached(await answer(publish("later", "Q"))), ["noMatch", undefined, undefined]);
});

test("a population start whose chain closed before its first Workflow Task started nothing", async () => {
  const { temporal, publish, answer, deployStarted, holds } = await hosted();
  await deployStarted();
  temporal.terminate(chainOf("R"));
  holds(({ actor }) => actor === `task ${chainOf(startedInstance)}`);
  const sent = publish("first", "N", "any");
  assert.ok(await temporal.settle(() => temporal.run(chainOf(startedInstance)) !== undefined));
  temporal.terminate(chainOf(startedInstance));
  assert.deepEqual(startedAs(await answer(sent)), [["failed", "workflow-closed"]]);
  assert.deepEqual(reached(await answer(publish("later", "Q"))), ["noMatch", undefined, undefined]);
});

test("a delivery whose answer was lost is told what it did once its receiver rolled over and closed before a Workflow Task", async () => {
  const { temporal, publish, answer, closeUntasked, loses } = await hosted();
  let losses = 0;
  loses(({ label }) => label === `answer of populationDeliver ${chainOf("R")}` && (losses += 1) === 1);
  let sent: ReturnType<typeof publish> | undefined;
  await closeUntasked("R", () => { sent = publish("first", "N"); });
  assert.deepEqual(reached(await answer(sent!)), ["committed", "R", [["delivered", "L"]]]);
  assert.equal(losses, 1);
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined]);
});

test("a delivery that never reached its receiver is told that it closed, before the first Workflow Task of its Run too", async () => {
  const { temporal, publish, answer, closeUntasked, touch, holds } = await hosted();
  const delivery = `populationDeliver ${chainOf("R")}`;
  holds(({ label }) => label === delivery);
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => temporal.waits(delivery)), "the scan found R");
  await closeUntasked("R", () => touch("R"));
  const { kind, code } = resolutionOf(await answer(sent)) as { readonly kind: string; readonly code: string };
  assert.deepEqual([kind, code], ["failed", "workflow-closed"]);
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["noMatch", undefined, undefined]);
});

test("the Signals a chain handed over reach their receivers once it rolled over and closed before a Workflow Task", async () => {
  const { temporal, deliver, publish, answer, closeUntasked, touch, holds } = await hosted();
  const query = `pendingIntents? ${chainOf("R")}`;
  holds(({ label }) => label === query);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(query)), "the ingress reads R's Signals");
  await closeUntasked("R", () => touch("R"));
  holds(() => false);
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined]);
});

test("a caller's input sent again is told its first answer once its chain rolled over and closed before a Workflow Task", async () => {
  const { deliver, answer, closeUntasked, touch } = await hosted();
  const first = await answer(deliver("R", "First", "N"));
  assert.equal(first.outcome, "committed");
  await closeUntasked("R", () => touch("R"));
  assert.deepEqual(await answer(deliver("R", "First", "N")), first);
  assert.deepEqual(await answer(deliver("R", "Second", "Q")), { outcome: "rejected", code: "workflow-closed", revision: null });
});

/** How an operator comes to terminate a chain that its Worker cannot run any more, as after a deployment that breaks its replay. */
const unreadable = [
  ["whose replay fails", async ({ temporal }: Awaited<ReturnType<typeof hosted>>, instanceId: string) => {
    temporal.breaks(chainOf(instanceId));
    temporal.terminate(chainOf(instanceId));
  }],
  ["whose Workflow Task kept failing", async ({ temporal, touch }: Awaited<ReturnType<typeof hosted>>, instanceId: string) => {
    temporal.breaks(chainOf(instanceId));
    touch(instanceId);
    assert.ok(await temporal.settle(() => temporal.run(chainOf(instanceId))!.taskFailure !== null));
    temporal.terminate(chainOf(instanceId));
  }],
] as const;

for (const [how, close] of unreadable) {
  test(`a delivery that never reached a receiver ${how} is told that it closed`, async () => {
    const world = await hosted();
    const { temporal, publish, answer, holds } = world;
    const delivery = `populationDeliver ${chainOf("R")}`;
    holds(({ label }) => label === delivery);
    const sent = publish("first", "N");
    assert.ok(await temporal.settle(() => temporal.waits(delivery)), "the scan found R");
    await close(world, "R");
    const { kind, code } = resolutionOf(await answer(sent)) as { readonly kind: string; readonly code: string };
    assert.deepEqual([kind, code], ["failed", "workflow-closed"]);
    assert.deepEqual(reached(await answer(publish("later", "Z"))), ["noMatch", undefined, undefined]);
  });

  test(`a delivery an earlier Run took is told what it did by a receiver ${how}`, async () => {
    const world = await hosted();
    const { temporal, publish, answer, rollOver, loses } = world;
    let losses = 0;
    loses(({ label }) => label === `answer of populationDeliver ${chainOf("R")}` && (losses += 1) === 1);
    let sent: ReturnType<typeof publish> | undefined;
    await rollOver("R", () => { sent = publish("first", "N"); });
    assert.ok(await temporal.settle(() => temporal.run(chainOf("R"))!.tasked, { patient: false }));
    await close(world, "R");
    assert.deepEqual(reached(await answer(sent!)), ["committed", "R", [["delivered", "L"]]]);
    assert.equal(losses, 1);
    assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined]);
  });

  test(`a population start whose answer was lost is told what it did by a chain ${how}`, async () => {
    const world = await hosted();
    const { temporal, publish, answer, deployStarted, loses } = world;
    await deployStarted();
    temporal.terminate(chainOf("R"));
    let losses = 0;
    loses(({ label }) => label === `answer of populationStart ${chainOf(startedInstance)}` && (losses += 1) === 1);
    const sent = publish("first", "N", "any");
    assert.ok(await temporal.settle(() => losses === 1));
    await close(world, startedInstance);
    assert.deepEqual(startedAs(await answer(sent)), [["started", undefined]]);
    assert.deepEqual(reached(await answer(publish("later", "Q"))), ["noMatch", undefined, undefined]);
  });

  test(`a population start finds its identity in use by a caller's chain ${how}`, async () => {
    const world = await hosted();
    const { temporal, start, publish, answer, deployStarted } = world;
    await deployStarted();
    temporal.terminate(chainOf("R"));
    await start(startedInstance, "L");
    await close(world, startedInstance);
    assert.deepEqual(startedAs(await answer(publish("first", "N", "any"))), [["failed", "host.population.instanceIdentityInUse"]]);
    assert.deepEqual(reached(await answer(publish("later", "Q"))), ["noMatch", undefined, undefined]);
  });

  test(`the Signals an earlier Run handed over reach their receivers from a chain ${how}`, async () => {
    const world = await hosted();
    const { temporal, deliver, publish, answer, rollOver, touch, holds } = world;
    const query = `pendingIntents? ${chainOf("R")}`;
    holds(({ label }) => label === query);
    assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
    assert.ok(await temporal.settle(() => temporal.waits(query)), "the ingress reads R's Signals");
    await rollOver("R", () => touch("R"));
    assert.ok(await temporal.settle(() => temporal.run(chainOf("R"))!.tasked, { patient: false }));
    await close(world, "R");
    holds(() => false);
    assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined]);
  });

  test(`a caller's input an earlier Run took is told its first answer by a chain ${how}, and another that the chain closed`, async () => {
    const world = await hosted();
    const { temporal, deliver, answer, rollOver, touch } = world;
    const first = await answer(deliver("R", "First", "N"));
    assert.equal(first.outcome, "committed");
    await rollOver("R", () => touch("R"));
    assert.ok(await temporal.settle(() => temporal.run(chainOf("R"))!.tasked, { patient: false }));
    await close(world, "R");
    assert.deepEqual(await answer(deliver("R", "First", "N")), first);
    assert.deepEqual(await answer(deliver("R", "Second", "Q")), { outcome: "rejected", code: "workflow-closed", revision: null });
  });
}

/** That the caller of `sent` hears no answer but that the population stands. */
const unanswered = (world: Awaited<ReturnType<typeof hosted>>, sent: Parameters<Awaited<ReturnType<typeof hosted>>["answer"]>[0]) =>
  assert.rejects(world.answer(sent), { name: "PopulationStandsError", code: "host.population.receiverUnanswered" });

// Such a chain answered with its commit, so what it did stands in its history, which takes no Worker to read.
test("a receiver no Worker can run, terminated after it committed a delivery and before it registered its addresses, holds up nobody", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => new Promise(() => undefined));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => waitsAt(temporal, "R", "Second")));
  temporal.breaks(chainOf("R"));
  temporal.terminate(chainOf("R"));
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", [["delivered", "L"]]]);
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["committed", "L", undefined]);
});

/** Closes the chain of `R`, which no Worker can replay, while the ingress reads the Signals its commit owes. */
async function closedOwing() {
  const world = await hosted();
  const { temporal, deliver, answer, holds } = world;
  const query = `pendingIntents? ${chainOf("R")}`;
  holds(({ label }) => label === query);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(query)), "the ingress reads R's Signals");
  temporal.breaks(chainOf("R"));
  temporal.terminate(chainOf("R"));
  holds(() => false);
  return world;
}

test("the Signals the last Run threw are told by its first offer of them when no Worker can replay it", async () => {
  const { publish, answer } = await closedOwing();
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined]);
});

test("Signals the ingress was offered and no record holds are told by a replay alone, and never as none", async () => {
  const world = await closedOwing();
  const { temporal, publish, answer } = world;
  const { scheduled } = temporal.run(chainOf("R"))!;
  scheduled.splice(0, scheduled.length, ...scheduled.filter(([name]) => name !== "offerEmit"));
  const later = publish("later", "Z");
  await unanswered(world, later);
  temporal.mends(chainOf("R"));
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["committed", "L", undefined]);
});

test("a chain no Worker can run, terminated after its population start and before it registered its addresses, holds up nobody", async () => {
  const { temporal, publish, answer, deployStarted, holds } = await hosted();
  await deployStarted(started);
  temporal.terminate(chainOf("R"));
  const chain = chainOf(startedInstance);
  holds(({ actor }) => actor === `registerPopulation of ${chain}`);
  const sent = publish("first", "N", "any");
  assert.ok(await temporal.settle(() => temporal.run(chain)?.tasked === true));
  assert.deepEqual(keptBy(temporal, chain), [undefined], "its answer tells the start");
  temporal.breaks(chain);
  temporal.terminate(chain);
  assert.deepEqual(startedAs(await answer(sent)), [["started", undefined], ["delivered", undefined]]);
  assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
});

/** The kinds of the population starts that the registrations of the chain's Run keep. */
const keptBy = (temporal: TemporalStandIn, chain: string) => temporal.run(chain)!.scheduled.filter(([name]) => name === "registerPopulation")
  .map(([, [request]]) => (request as RegistrationRequest).populationStart?.kind);

/** A start that no sequence flow takes on. */
const stuck = await wireProgram("message", ["N"], `<bpmn:exclusiveGateway id="G"/><bpmn:userTask id="U"/>
  <bpmn:sequenceFlow id="a" sourceRef="Start" targetRef="G"/>${["b", "d"].map((id) => `<bpmn:sequenceFlow id="${id}" sourceRef="G" targetRef="U"><bpmn:conditionExpression>\${false}</bpmn:conditionExpression></bpmn:sequenceFlow>`).join("")}
  <bpmn:sequenceFlow id="c" sourceRef="U" targetRef="End"/>`, null, { key: "Stuck", starting: `<bpmn:messageEventDefinition id="StartD" messageRef="N"/>` });

/**
 * What the publication that starts an instance of `program` is answered: the server loses the start's Update before the
 * Run's first Workflow Task, as it does when a shard moves, and the Run is closed, and unreadable, before it is sent again.
 */
async function askedTooLate(program: JsonValue) {
  const world = await hosted();
  const { temporal, publish, answer, deployStarted, holds } = world;
  await deployStarted(program);
  temporal.terminate(chainOf("R"));
  const chain = chainOf(startedInstance);
  holds(({ actor }) => actor === `task ${chain}`);
  const sent = publish("first", "N", "any");
  assert.ok(await temporal.settle(() => temporal.run(chain)?.updates.size === 1));
  const run = temporal.run(chain)!;
  const [update] = [...run.updates.values()];
  run.updates.clear();
  run.jobs.splice(0);
  update!.answer({ error: new ServiceError("the shard moved", { cause: Object.assign(new Error("the shard moved"), { code: 14, details: "", metadata: {} }) }) });
  holds(({ actor }) => actor === `registerPopulation of ${chain}`);
  assert.ok(await temporal.settle(() => run.tasked, { patient: false }));
  assert.equal(run.updates.size, 0, "nobody asked the Run");
  temporal.breaks(chain);
  if (run.status === "RUNNING") temporal.terminate(chain);
  holds(() => false);
  return { ...world, answered: await answer(sent) };
}

for (const [what, program] of [["with waits to register", started], ["with none", await quiet("message")]] as const) {
  test(`a start ${what} whose Update the server lost before the first Workflow Task is told what it committed by its registration's request`, async () => {
    const { temporal, answered } = await askedTooLate(program);
    assert.deepEqual(startedAs(answered), [["started", undefined], ["delivered", undefined]]);
    assert.deepEqual(keptBy(temporal, chainOf(startedInstance)), ["committed"]);
    assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
  });
}

test("a start that committed nothing and whose Update the server lost is told its whole failure by its Run's result", async () => {
  const { temporal, answered, publish, answer } = await askedTooLate(stuck);
  assert.equal(temporal.run(chainOf(startedInstance))?.status, "COMPLETED");
  assert.deepEqual(resolutionOf(answered), { kind: "fanOut", entries: [
    { kind: "failed", target: { kind: "start", deploymentId: 3, startEvent: "Start" }, outcome: "rolledBack", code: "exclusive-gateway-no-outgoing-flow" }] });
  assert.deepEqual(reached(await answer(publish("later", "Z"))), ["noMatch", undefined, undefined]);
});
