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

import type { HostConfig } from "../src/host-contract.ts";
import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { startedBy } from "./fixtures/boundary-sequence.ts";
import { listener, receiver, started } from "./fixtures/closed-receiver.ts";
import { TemporalStandIn, inOrder, type Move } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { inputUpdateId, processInstanceWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], effectStartToCloseMs: 60_000, historyEventBudget: null };

/** The Process an instance runs: `receiver` or `listener`. */
type Role = "R" | "L";

const chainOf = (instanceId: string): string => processInstanceWorkflowId("P", instanceId);

/**
 * A population with the instance `R` of `receiver` and `L` of `listener`; `registering` stands for what `R`'s registration
 * does from now on, and what `held` names happens only once nothing else can.
 */
async function hosted() {
  let registering: (() => Promise<never>) | null = null;
  let rolling: string | null = null;
  let held: (move: Move) => boolean = () => false;
  let lost: (move: Move) => boolean = () => false;
  const pick = (open: readonly Move[]): number => {
    const free = open.findIndex((move) => !move.timer && !held(move));
    return free >= 0 ? free : Math.max(0, open.findIndex(({ timer }) => timer));
  };
  const real = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const temporal = new TemporalStandIn({ workflows, scheduler: { ...inOrder, pick, loses: (move) => lost(move), suggests: ({ actor }) => actor === rolling }, activities: { ...real,
    registerPopulation: (request: Parameters<typeof real.registerPopulation>[0]) =>
      registering !== null && request.registration.workflowId === chainOf("R") ? registering() : real.registerPopulation(request) } });
  const processes = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "q", "P", config);
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown } = {};
    void temporal.as("a client", call).then((answer) => { told.answer = answer; }, (error: unknown) => { told.error = error; });
    return told;
  };
  /** What `call` answers within the moves an ordinary command makes, far fewer than an Activity repeated without end. */
  const answer = async <T>(told: ReturnType<typeof calling<T>>): Promise<T> => {
    await temporal.settle(() => told.answer !== undefined || told.error !== undefined, { limit: 2_000 });
    if (told.error !== undefined) throw told.error;
    return told.answer ?? assert.fail("no answer");
  };
  const programs = { R: [1, receiver], L: [2, listener] } as const;
  const starting = (instanceId: string, role: Role) => {
    const [deploymentId, program] = programs[role];
    const start = { kind: "start", commandId: "start", instanceId, at: 1, variables: [] };
    return calling(() => processes.start({ workflowId: chainOf(instanceId), program, config, population: { population: "P", deploymentId }, start }));
  };
  const start = async (instanceId: string, role: Role) => {
    assert.equal((await answer(starting(instanceId, role))).outcome, "committed");
  };
  for (const role of ["R", "L"] as const) {
    const [deploymentId, program] = programs[role];
    const deployed = await answer(calling(() => population.registerDeployment({ deploymentRequestId: role, digest: role, program })));
    assert.equal("deploymentId" in deployed && deployed.deploymentId, deploymentId);
    await start(role, role);
  }
  /** Brings the chain of `instanceId` by what `next` causes to its second Run, before that Run's first Workflow Task. */
  const rollOver = async (instanceId: string, next: () => unknown) => {
    const chain = chainOf(instanceId);
    rolling = `task ${chain}`;
    next();
    assert.ok(await temporal.settle(() => temporal.run(chain)?.ordinal === 2, { limit: 2_000 }));
    rolling = null;
    assert.equal(temporal.run(chain)?.tasked, false);
  };
  const closeUntasked = async (instanceId: string, next: () => unknown) => {
    await rollOver(instanceId, next);
    temporal.terminate(chainOf(instanceId));
  };
  /** Starts an instance that is registered and whose chain closed before the first Workflow Task of its second Run. */
  const startUntasked = (instanceId: string, role: Role) => closeUntasked(instanceId, () => starting(instanceId, role));
  /** An Update that changes nothing, whose Workflow Task lets the chain of `instanceId` roll over. */
  const touch = (instanceId: string) => calling(() => temporal.client().workflow.getHandle(chainOf(instanceId)).executeUpdate("settle", {}));
  const publish = (commandId: string, name: string, mode = "executionsOnly") =>
    calling(() => population.command("publish", { commandId, address: { name }, criteria: [], variables: [], mode }));
  const broadcast = (commandId: string, name: string) =>
    calling(() => population.command("broadcast", { commandId, address: { name }, variables: [] }));
  /** A caller's delivery under the name of its content, the same at every call. */
  const deliver = (instanceId: string, elementId: string, messageId: string) => {
    const stimulus = { kind: "deliver", commandId: `deliver-${elementId}`, at: 2_000_000, occurrence: { processInstanceId: instanceId, elementId, activation: 1 },
      trigger: { kind: "message", channel: { kind: "directMessage", messageId } } };
    return calling(() => processes.deliver(chainOf(instanceId), stimulus, inputUpdateId("deliver", stimulus)));
  };
  /** Deploys a Process that the Message `N` starts. */
  const deployStarted = async (program?: JsonValue) => {
    program ??= await startedBy("message", "N");
    const deployed = await answer(calling(() => population.registerDeployment({ deploymentRequestId: "D", digest: "D", program })));
    assert.equal("deploymentId" in deployed && deployed.deploymentId, 3);
  };
  return { temporal, publish, broadcast, deliver, answer, start, startUntasked, closeUntasked, rollOver, touch, deployStarted,
    registers: (as: () => Promise<never>) => { registering = as; }, holds: (moves: typeof held) => { held = moves; },
    loses: (moves: typeof lost) => { lost = moves; } };
}

const resolutionOf = (answer: CommandAnswer | PopulationRefusal): JsonValue => "refused" in answer ? assert.fail(answer.refused) : answer.resolution;
/** What a publication did: the instance it reached, and those its Signals reached. */
const reached = (answer: CommandAnswer | PopulationRefusal): unknown => {
  type Entry = { readonly kind: string; readonly target?: { readonly processInstanceId: string } };
  const { kind, target, cascade } = resolutionOf(answer) as Entry & { readonly cascade?: readonly Entry[] };
  return [kind, target?.processInstanceId, cascade?.map((entry) => [entry.kind, entry.target?.processInstanceId])];
};
const waitsAt = (temporal: TemporalStandIn, instanceId: string, elementId: string): boolean => {
  const page = temporal.peek(chainOf(instanceId), "hostView", 0) as { readonly text: string } | undefined;
  return page !== undefined && (JSON.parse(page.text) as { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } | null })
    .view?.openWaits.some((wait) => wait.id.elementId === elementId) === true;
};

test("a receiver terminated after it committed a delivery, before its addresses were registered, answers what it committed", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => new Promise(() => undefined));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => waitsAt(temporal, "R", "Second")));
  assert.equal(await temporal.settle(() => sent.answer !== undefined, { patient: false }), false, "the delivery waits for the registration");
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
  registers(() => Promise.reject(ApplicationFailure.nonRetryable("the service refuses the registration")));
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

/** That `sent` gets no answer within the moves an ordinary command makes. */
const unanswered = (world: Awaited<ReturnType<typeof hosted>>, sent: Parameters<Awaited<ReturnType<typeof hosted>>["answer"]>[0]) =>
  assert.rejects(world.answer(sent), /2000 moves/u);

test("a delivery its receiver accepted and never answered is told by a replay alone, and never as one that did nothing", async () => {
  const world = await hosted();
  const { temporal, publish, answer, registers } = world;
  registers(() => new Promise(() => undefined));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => waitsAt(temporal, "R", "Second")));
  temporal.breaks(chainOf("R"));
  temporal.terminate(chainOf("R"));
  await unanswered(world, sent);
  temporal.mends(chainOf("R"));
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", [["delivered", "L"]]]);
});

test("the Signals the last Run threw are told by a replay alone, and never as none", async () => {
  const world = await hosted();
  const { temporal, deliver, publish, answer, holds } = world;
  const query = `pendingIntents? ${chainOf("R")}`;
  holds(({ label }) => label === query);
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  assert.ok(await temporal.settle(() => temporal.waits(query)), "the ingress reads R's Signals");
  temporal.breaks(chainOf("R"));
  temporal.terminate(chainOf("R"));
  holds(() => false);
  const later = publish("later", "Z");
  await unanswered(world, later);
  temporal.mends(chainOf("R"));
  assert.deepEqual(reached(await answer(later)), ["committed", "L", undefined]);
});

test("a population start its chain accepted and never answered is told by a replay alone, and never as one that did nothing", async () => {
  const world = await hosted();
  const { temporal, publish, answer, deployStarted, holds } = world;
  await deployStarted(started);
  temporal.terminate(chainOf("R"));
  const chain = chainOf(startedInstance);
  holds(({ actor }) => actor === `registerPopulation of ${chain}`);
  const sent = publish("first", "N", "any");
  assert.ok(await temporal.settle(() => temporal.run(chain)?.tasked === true));
  temporal.breaks(chain);
  temporal.terminate(chain);
  await unanswered(world, sent);
  temporal.mends(chain);
  assert.deepEqual(startedAs(await answer(sent)), [["started", undefined], ["delivered", undefined]]);
  assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
});
