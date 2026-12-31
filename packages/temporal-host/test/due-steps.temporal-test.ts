/**
 * Steps that are due and go without a Timer of Temporal (`due-steps.ts`) on the pinned server: what an outage left, what a person's input
 * opened, and loops. `due-steps.test.ts` decides the orders and the pace; here each history is replayed by the SDK. The instances of a
 * test stand beside each other, so that it takes the seconds of the longest.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, ResultKind, Scheduling, inputUpdateId, processInstanceWorkflowId, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import type { JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { createdPopulation } from "./fixtures/created-population.ts";
import { hasUserTask, probe, servedBy, until } from "./fixtures/live-instance.ts";
import { bundleOfRelease } from "./fixtures/other-release.ts";
import { asyncAfter, asyncBefore, flows, instances, model, service, user } from "./fixtures/service-tasks.ts";

const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "due-steps", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const pause = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const plain = (id: string): string => `<bpmn:manualTask id="${id}"/>`;
const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
const xor = (id: string): string => `<bpmn:exclusiveGateway id="${id}"/>`;
const split = `<bpmn:parallelGateway id="Split"/>`;
const boundary = (id: string, on: string, when: string, interrupts = false): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="${on}" cancelActivity="${String(interrupts)}"><bpmn:timerEventDefinition id="${id}D">${when}</bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
const cycle = (value: string): string => `<bpmn:timeCycle>${value}</bpmn:timeCycle>`;
const duration = (value: string): string => `<bpmn:timeDuration>${value}</bpmn:timeDuration>`;
const along = (...lines: readonly (readonly string[])[]): string => flows(...lines.flatMap((line) => line.slice(1).map((to, index) => [line[index]!, to] as const)));
const range = (count: number): readonly string[] => Array.from({ length: count }, (_, index) => String(index));
/** A loop through the automatic step `A` and `more`, beside the User Task `U`. */
const loop = (...more: readonly (readonly [id: string, element: string])[]): string => [user("U"), split, xor("X"), asyncBefore(plain("A")), ...more.map(([, element]) => element),
  along(["Start", "Split", "U", "End"], ["Split", "X", "A", ...more.map(([id]) => id), "X"])].join("");

/** An instance of `program`, which starts while a Worker serves `queue`. */
async function started(queue: string, program: JsonValue, { historyEventBudget = null as number | null, population = null as string | null } = {}) {
  const client = new ProcessClient(environment.client, queue);
  const config = { scheduling: Scheduling.Durable, historyEventBudget };
  let id = `due-steps-${randomUUID()}`;
  let scope = null;
  if (population !== null) {
    const deployed = await (await createdPopulation(environment.client, queue, population, config)).registerDeployment({ deploymentRequestId: "loops", label: null, digest: "loops", program });
    assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
    id = processInstanceWorkflowId(population, instanceId);
    scope = { population, deploymentId: deployed.deploymentId };
  }
  assert.equal((await client.start({ workflowId: id, program, config, ...scope === null ? {} : { population: scope }, start: { kind: "start", commandId: "start", instanceId, variables: [] } })).outcome, "committed");
  const view = (): Promise<HostSnapshot> => client.hostView(id);
  const complete = async (elementId: string): Promise<void> => {
    const command = completeTask(`complete-${elementId}`, elementId, 1);
    // The history names the Update by it.
    assert.equal((await client.command(id, command, inputUpdateId("command", command))).outcome, "committed");
  };
  const histories = () => chainHistories(environment.client, id);
  return {
    view, complete, client, id,
    opens: (elementId: string, withinMs?: number) => until(elementId, view, hasUserTask(elementId), withinMs),
    /** How often the element is waited for, and by what activation at last. */
    waits: async (elementId: string) => ((await view()).view?.openWaits ?? []).flatMap(({ id: wait }) => wait.elementId === elementId ? [wait.activation] : []),
    events: async (): Promise<readonly RunHistoryEvent[]> => (await histories()).toReversed().flatMap(({ events }) => events),
    runs: async (): Promise<number> => (await histories()).length,
    cancel: async (): Promise<void> => {
      assert.equal((await client.command(id, { kind: "cancelInstance", commandId: "cancel", processInstanceId: instanceId, externallyTerminated: true })).outcome, "committed");
    },
    /** Every Run of the instance, which ended, replays. */
    replays: async (): Promise<void> => {
      assert.equal((await client.result(id)).kind, ResultKind.Ended);
      await replayClosedRuns(id, await histories());
    },
  };
}
const fired = (events: readonly RunHistoryEvent[]): number => events.filter((event) => event.timerFiredEventAttributes != null).length;

/** `Asked`, which nobody serves, and the reminders of `U` in `Sub`, which `Deadline` ends. */
const silentBesideReminders = () => model(`<bpmn:subProcess id="Sub"><bpmn:startEvent id="SubStart"/><bpmn:parallelGateway id="Fork"/>${service("Asked")}${user("U")}${boundary("Tick", "U", cycle("R/PT0.2S"))}${end("End2")}${end("End3")}`,
  `${along(["SubStart", "Fork", "Asked", "End3"], ["Fork", "U", "End3"], ["Tick", "End2"]).replaceAll('id="F', 'id="I')}</bpmn:subProcess>`,
  boundary("Deadline", "Sub", duration("PT4.5S"), true), user("Late"), along(["Start", "Sub", "End"], ["Deadline", "Late", "End"]));

test("what twelve seconds without a Worker left is made up for in a few turns, a person's step beside it, and every history replays", { timeout: 150_000 }, async (context) => {
  const queue = `due-steps-${randomUUID()}`;
  const eight = range(8);
  const open: Awaited<ReturnType<typeof started>>[] = [];
  await servedBy(environment.nativeConnection, queue, [], async () => {
    open.push(...await Promise.all([
      started(queue, await model(split, user("U"), boundary("Tick", "U", cycle("R/PT0.1S")), end("End2"), user("Q"), asyncBefore(plain("A")), user("V"), end("End3"),
        along(["Start", "Split", "U", "End"], ["Tick", "End2"], ["Split", "Q", "A", "V", "End3"]))),
      started(queue, await model(user("U"), ...eight.map((n) => boundary(`T${n}`, "U", duration("PT5S")) + xor(`G${n}`) + plain(`A${n}`) + plain(`B${n}`)),
        along(["Start", "U", "End"], ...eight.map((n) => [`T${n}`, `G${n}`, `A${n}`, `B${n}`, `G${n}`])))),
      started(queue, await model(user("U"), boundary("Tick", "U", cycle("R12/PT0.5S")), user("Reminded"), end("End2"), along(["Start", "U", "End"], ["Tick", "Reminded", "End2"])), { historyEventBudget: 5 }),
      started(queue, await silentBesideReminders(), { historyEventBudget: 5 }),
      started(queue, await model(split, user("P1"), asyncBefore(plain("A")), user("V"), end("End2"), user("Q"), asyncBefore(plain("B")), user("W1"),
        along(["Start", "Split", "P1", "A", "V", "End2"], ["Split", "Q", "B", "W1", "End"]))),
    ]));
    await open[4]!.complete("P1");
  });
  const [reminded, limits, carried, full, joined] = open as [typeof open[0], typeof open[0], typeof open[0], typeof open[0], typeof open[0]];
  await pause(11_000);
  // The Timer that P1's completion set has fired by now, so one Workflow Task brings both.
  const beside = joined.complete("Q");
  await pause(1_000);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    const from = Date.now();
    const told = async (what: string, work: Promise<unknown>): Promise<void> => { await work; context.diagnostic(`${what} after ${String(Date.now() - from)} ms`); };
    const refused = reminded.client.command(reminded.id, completeTask("complete-V", "V", 1)).then(({ outcome }) => outcome, () => "refused");
    await Promise.all([
      told("the person's next step", reminded.complete("Q").then(() => reminded.opens("V", 10_000))),
      told("eight steps at the kernel's limit", until("eight held steps", limits.view, ({ holds }) => holds.length === 8, 25_000)),
      told("twelve dates in Runs of their own", until("twelve reminders", () => carried.waits("Reminded"), ({ length }) => length >= 12, 25_000)),
      told("the deadline beside a silent service", full.opens("Late", 25_000)),
      told("both steps", beside.then(() => Promise.all([joined.opens("V", 10_000), joined.opens("W1", 10_000)]))),
    ]);
    assert.notEqual(await refused, "committed");
  });
  assert.ok(await carried.runs() > 1);
  // Another Worker builds each instance again from its first Event.
  await servedBy(environment.nativeConnection, queue, [], async () => {
    assert.deepEqual([(await carried.waits("Reminded")).length, await carried.waits("Tick")], [12, []], "each date once");
    await reminded.complete("U");
    assert.equal((await reminded.client.command(reminded.id, completeTask("complete-V-again", "V", 1))).outcome, "committed");
    await limits.cancel();
    await carried.cancel();
    await full.complete("Late");
    await joined.complete("V");
    await joined.complete("W1");
    for (const instance of open) await instance.replays();
  });
  const [ofReminded, ofLimits, ofJoined] = [await reminded.events(), await limits.events(), await joined.events()];
  context.diagnostic(`${String(fired(ofReminded))} Timers for more than 120 dates`);
  assert.ok(fired(ofReminded) < 40, String(fired(ofReminded)));
  assert.equal(ofLimits.filter((event) => event.workflowTaskTimedOutEventAttributes?.timeoutType === 1).length, 0, "no Workflow Task takes too long");
  const rang = ofJoined.findIndex((event) => event.timerFiredEventAttributes != null);
  const taken = ofJoined.findLastIndex(({ workflowExecutionUpdateAcceptedEventAttributes: accepted }) => accepted?.protocolInstanceId === inputUpdateId("command", completeTask("complete-Q", "Q", 1)));
  assert.ok(rang >= 0 && taken > rang, `the Timer at ${String(rang)}, the input at ${String(taken)}`);
  assert.equal(ofJoined.slice(rang, taken).filter((event) => event.workflowTaskCompletedEventAttributes != null).length, 1, "one Workflow Task took both");
});

test("automatic steps behind an input wait for one Timer, and loops keep their pace of a step each second", { timeout: 120_000 }, async (context) => {
  const queue = `due-steps-${randomUUID()}`;
  const ids = range(10).map((n) => `A${n}`);
  let calls = 0;
  const effects = [{ ...probe, handler: async () => { calls += 1; return { kind: EffectResultKind.Success as const, outputs: [] }; } }];
  await servedBy(environment.nativeConnection, queue, effects, async () => {
    const signal = `<bpmn:intermediateThrowEvent id="T"><bpmn:signalEventDefinition id="TD" signalRef="S"/></bpmn:intermediateThrowEvent>`;
    const [ten, parallel, alone, asking, throwing] = await Promise.all([
      started(queue, await model(user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"]))),
      started(queue, await model(user("Q"), instances("M", 10, "asyncBefore"), along(["Start", "Q", "M", "End"]))),
      started(queue, await model(loop())),
      started(queue, await model(user("U"), split, xor("X"), asyncAfter(service("S1")), along(["Start", "Split", "U", "End"], ["Split", "X", "S1", "X"]))),
      started(queue, await wireProgram("message", [], loop(["T", signal]), "S"), { population: `loops-${randomUUID()}` }),
    ]);
    const from = Date.now();
    await ten.complete("Q");
    await ten.opens("V", 5_000);
    context.diagnostic(`ten steps after ${String(Date.now() - from)} ms`);
    await parallel.complete("Q");
    await until("ten tasks", parallel.view, ({ view }) => view?.openWaits.filter(({ id, userTask }) => id.elementId === "M" && userTask !== undefined).length === 10, 5_000);
    const rounds = async (): Promise<readonly number[]> => [Math.max(...await alone.waits("A")), calls, Math.max(...await throwing.waits("A"))];
    const [before, began] = [await rounds(), Date.now()];
    await pause(8_000);
    const [behind, seconds] = [await rounds(), (Date.now() - began) / 1_000];
    context.diagnostic(`rounds in ${String(seconds)} s: ${behind.map((count, index) => String(count - before[index]!)).join(", ")}`);
    for (const [index, count] of behind.entries()) {
      const went = count - before[index]!;
      assert.ok(went >= 3 && went <= seconds + 1, `loop ${String(index)} went round ${String(went)} times in ${String(seconds)} s`);
    }
    await ten.complete("V");
    for (const instance of [parallel, alone, asking, throwing]) await instance.cancel();
    for (const instance of [ten, parallel, alone, asking, throwing]) await instance.replays();
    assert.deepEqual([fired(await ten.events()), fired(await parallel.events())], [1, 1]);
  });
});

test("a fault behind a person's completion or behind a start leaves both answered, and the release without it goes on", { timeout: 90_000 }, async () => {
  const queue = `due-steps-${randomUUID()}`;
  const program = await model(user("Q"), asyncBefore(plain("Good")), asyncBefore(plain("Bad")), user("V"), along(["Start", "Q", "Good", "Bad", "V", "End"]));
  const faulty = await EngineWorker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await bundleOfRelease("failing-step") });
  const [instance, atStart] = await faulty.runUntil(async () => {
    const both = [await started(queue, program), await started(queue, await model(asyncBefore(plain("Bad")), user("V"), along(["Start", "Bad", "V", "End"])))] as const;
    await both[0].complete("Q");
    for (const { events } of both) await until("a Workflow Task that fails", events, (all) => all.some((event) => event.workflowTaskFailedEventAttributes != null), 15_000);
    return both;
  });
  const events = await instance.events();
  const accepted = events.findIndex((event) => event.workflowExecutionUpdateCompletedEventAttributes != null);
  assert.ok(accepted >= 0 && accepted < events.findIndex((event) => event.workflowTaskFailedEventAttributes != null));
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (const one of [instance, atStart]) {
      await one.opens("V", 30_000);
      await one.complete("V");
      await one.replays();
    }
  });
});
