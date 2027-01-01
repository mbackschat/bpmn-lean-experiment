/**
 * Which steps that are due go at once and which wait (`due-steps.ts`): how soon a person has their next step, how fast missed dates are
 * made up for, and how slow a loop stays. The compiled Workflows and clients run on the real kernel over the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { WithStartWorkflowOperation } from "@temporalio/client";

import type { JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { kernelPort, onLateServer } from "./fixtures/late-server.ts";
import { asyncAfter, asyncBefore, failingJob, flows, instances, model, service, timer, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, sleep, type Run } from "./temporal-stand-in.ts";

const { ProcessClient } = await import(new URL("../dist/client.js", import.meta.url).href) as typeof import("../src/client.ts");
const { populationStartedUpdate } = await import(new URL("../dist/protocol.js", import.meta.url).href) as typeof import("../src/protocol.ts");
const { populationPort } = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");
const { turnFirings } = await import(new URL("../dist/due-steps.js", import.meta.url).href) as typeof import("../src/due-steps.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as { chainCapacity: { runWeightBytes: number; callerWeightBytes: number; pendingTimers: number } };

const plain = (id: string): string => `<bpmn:manualTask id="${id}"/>`;
const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
const xor = (id: string): string => `<bpmn:exclusiveGateway id="${id}"/>`;
const split = `<bpmn:parallelGateway id="Split"/>`;
const thrower = (id: string): string => `<bpmn:intermediateThrowEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="S"/></bpmn:intermediateThrowEvent>`;
const boundary = (id: string, on: string, when: string, interrupts = false): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="${on}" cancelActivity="${String(interrupts)}"><bpmn:timerEventDefinition id="${id}D">${when}</bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
const each = (period: string): string => `<bpmn:timeCycle>R/${period}</bpmn:timeCycle>`;
const duration = (value: string): string => `<bpmn:timeDuration>${value}</bpmn:timeDuration>`;
/** The flows along each line. */
const along = (...lines: readonly (readonly string[])[]): string => flows(...lines.flatMap((line) => line.slice(1).map((to, index) => [line[index]!, to] as const)));
const throwing = (...parts: readonly string[]): Promise<JsonValue> => wireProgram("message", [], parts.join(""), "S");
const range = (count: number): readonly number[] => Array.from({ length: count }, (_, index) => index);

/** `U`, reminded of each second by `Tick`, beside `Q`, which an automatic step and then `V` follow. */
const besideReminders = () => model(split, user("U"), boundary("Tick", "U", each("PT1S")), end("End2"), user("Q"), asyncBefore(plain("A")), user("V"), end("End3"),
  along(["Start", "Split", "U", "End"], ["Tick", "End2"], ["Split", "Q", "A", "V", "End3"]));
type World = Awaited<ReturnType<typeof onLateServer>>;
const caughtUp = ({ waits, temporal }: World, id = "Tick"): boolean => waits(id).length > 0 && waits(id).every((wait) => firesAt(wait)! > temporal.now);
/** The most firings judged at one time, which is in one Workflow Task. */
const mostAtOnce = ({ judged }: World): number => Math.max(...[...Map.groupBy(judged, ([, , atMs]) => atMs).values()].map(({ length }) => length));

test("ten automatic steps behind a person's completion wait for one Timer together, and those behind services for none", async (context) => {
  const ids = range(10).map((index) => `A${String(index)}`);
  const steps = await onLateServer(context, await model(user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"])));
  await steps.pass(5_000);
  steps.complete("Q");
  const tookMs = await steps.until(() => steps.waits("V").length === 1);
  assert.ok(tookMs <= 1_001, String(tookMs));
  await steps.replays();
  const services = await onLateServer(context, await model(user("Q"), ...ids.map((id) => asyncAfter(service(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"])));
  await services.pass(5_000);
  services.complete("Q");
  assert.equal(await services.until(() => services.waits("V").length === 1), 0);
  await services.replays();
});

/** Wide work behind a person's completion: what stands at the end as often as tokens do, by when, and how many firings a Workflow Task takes at most. */
const wide = [
  ["sixty tasks with a step before each", 60, 1_001, 60, () => model(user("Q"), instances("V", 60, "asyncBefore"), along(["Start", "Q", "V", "End"]))],
  ["thirty tokens with five automatic steps each", 30, 2_100, chainCapacity.pendingTimers, () => model(user("Q"), split, ...range(30).map((n) => range(5).map((step) => asyncBefore(plain(`S${String(n)}x${String(step)}`))).join("") + user(`V${String(n)}`)),
    along(["Start", "Q", "Split"], ...range(30).map((n) => ["Split", ...range(5).map((step) => `S${String(n)}x${String(step)}`), `V${String(n)}`, "End"])))],
  ["thirty services of two seconds with a step behind each", 30, 3_001, 30, () => model(user("Q"), split, ...range(30).map((n) => service(`C${String(n)}`) + asyncBefore(plain(`D${String(n)}`)) + user(`V${String(n)}`)),
    along(["Start", "Q", "Split"], ...range(30).map((n) => ["Split", `C${String(n)}`, `D${String(n)}`, `V${String(n)}`, "End"])))],
] as const;
for (const [what, count, withinMs, firings, program] of wide) {
  test(`${what} lose no time to the turns`, async (context) => {
    const world = await onLateServer(context, await program(), { services: 2_000 });
    await world.pass(5_000);
    world.complete("Q");
    const tookMs = await world.until(() => world.snapshot()!.view!.openWaits.filter(({ id, userTask }) => id.elementId.startsWith("V") && userTask !== undefined).length === count);
    assert.ok(tookMs <= withinMs, String(tookMs));
    assert.equal(mostAtOnce(world), firings);
    await world.replays();
  });
}

test("the missed dates of a day are made up for in full turns, and one that is due only now waits for the next", async (context) => {
  const world = await onLateServer(context, await model(user("U"), boundary("Tick", "U", each("PT1M")), end("End2"), along(["Start", "U", "End"], ["Tick", "End2"])));
  await world.outage(86_400_000);
  const tookMs = await world.until(() => caughtUp(world), 200_000);
  assert.ok(tookMs > 119_000 && tookMs < 125_000, String(tookMs));
  assert.equal(mostAtOnce(world), turnFirings);
  assert.deepEqual(world.judged.map(([, dateMs]) => dateMs), world.judged.map((_, index) => world.judged[0]![1] + index * 60_000), "each date once");
  await world.replays();
});

test("a person beside a catch-up has the next task after one turn, and an input refused meanwhile changes nothing for a replay", async (context) => {
  const world = await onLateServer(context, await besideReminders());
  await world.outage(600_000);
  await world.pass(500);
  const answer = world.complete("Q");
  const refused = world.complete("V", 7);
  assert.ok(await world.until(() => world.waits("V").length === 1) <= 1_001);
  assert.ok(!caughtUp(world), "the reminders are far from made up for");
  assert.equal(answer(), "committed");
  await world.until(() => caughtUp(world), 90_000);
  assert.notEqual(refused(), "committed");
  assert.equal(world.judged.filter(([id]) => id === "Tick").length, new Set(world.judged.map(([id, dateMs]) => `${id} ${String(dateMs)}`)).size - 1, "each date once");
  await world.replays();
});

/** `U`, reminded of each second by `count` Timers, beside `rest`, which follows `Split`. */
const manyReminders = (count: number, line: readonly string[], ...rest: readonly string[]) => model(split, user("U"), ...range(count).map((index) => boundary(`Tick${String(index)}`, "U", each("PT1S"))), end("End2"), end("End3"),
  ...rest, along(["Start", "Split", "U", "End"], ...range(count).map((index) => [`Tick${String(index)}`, "End2"]), ["Split", ...line]));

test("a row of ten steps behind a person's completion does not wait for the missed dates of sixty reminders, nor take their firings", async (context) => {
  const ids = range(10).map((index) => `A${String(index)}`);
  const world = await onLateServer(context, await manyReminders(60, ["Q", ...ids, "V", "End3"], user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V")));
  await world.outage(60_000);
  await world.pass(3_500);
  const before = world.judged.length;
  world.complete("Q");
  assert.ok(await world.until(() => world.waits("V").length === 1) <= 1_100);
  await world.pass(5_000);
  const dates = Map.groupBy(world.judged.slice(before).filter(([id]) => id.startsWith("Tick")), ([, , atMs]) => Math.floor(atMs / 1_000));
  assert.deepEqual([...dates.values()].slice(0, -1).map(({ length }) => length), Array.from({ length: dates.size - 1 }, () => turnFirings));
  await world.replays();
});

test("a person's service and the steps behind it go beside thirty reminders that each lead through a step, and nothing is held", async (context) => {
  const [ids, ticks] = [range(5).map((index) => `A${String(index)}`), range(30).map(String)];
  const world = await onLateServer(context, await model(split, user("U"), ...ticks.map((id) => boundary(`Tick${id}`, "U", each("PT1M")) + asyncBefore(plain(`Then${id}`))), end("End2"),
    user("Q"), asyncBefore(service("S1")), ...ids.map((id) => asyncBefore(plain(id))), user("V"), end("End3"),
    along(["Start", "Split", "U", "End"], ...ticks.map((id) => [`Tick${id}`, `Then${id}`, "End2"]), ["Split", "Q", "S1", ...ids, "V", "End3"])), { services: 30 });
  await world.outage(1_800_000);
  await world.pass(3_300);
  world.complete("Q");
  const tookMs = await world.until(() => world.waits("V").length === 1);
  assert.ok(tookMs < 2_000, String(tookMs));
  await world.until(() => ticks.every((id) => caughtUp(world, `Tick${id}`)), 900_000);
  assert.deepEqual(world.snapshot()!.holds, []);
  await world.replays();
});

test("steps behind an input that are so heavy that two fill a turn leave each turn a missed date", async (context) => {
  // Each step loops until it has published too much, so that it is held.
  const loops = range(6).map(String);
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1S")), end("End2"), user("Q"), `<bpmn:parallelGateway id="Fan"/>`,
    ...loops.map((n) => asyncBefore(plain(`J${n}`)) + xor(`G${n}`) + plain(`A${n}`) + plain(`B${n}`)),
    along(["Start", "Split", "U", "End"], ["Tick", "End2"], ["Split", "Q", "Fan"], ...loops.map((n) => ["Fan", `J${n}`, `G${n}`, `A${n}`, `B${n}`, `G${n}`]))));
  await world.outage(600_000);
  world.complete("Q");
  await world.until(() => world.snapshot()?.holds.length === loops.length);
  const from = world.judged.findIndex(([id]) => id === "J0");
  const turns = [...Map.groupBy(world.judged.slice(from), ([, , atMs]) => atMs).values()].map((turn) => turn.map(([id]) => id));
  assert.deepEqual(turns.slice(0, 3), [["J0", "J1"], ["Tick", "J2", "J3"], ["Tick", "J4", "J5"]]);
  await world.replays();
});

/** What each date of a reminder leads through before it ends. */
const chains: readonly (readonly [string, readonly string[], readonly string[]])[] = [
  ["one automatic step", ["A"], [asyncBefore(plain("A"))]],
  ["two automatic steps", ["A", "B"], ["A", "B"].map((id) => asyncBefore(plain(id)))],
  ["three automatic steps", ["A", "B", "C"], ["A", "B", "C"].map((id) => asyncBefore(plain(id)))],
  ["a service between automatic steps", ["A", "S1", "B", "C"], [service("S1"), ...["A", "B", "C"].map((id) => asyncBefore(plain(id)))]],
  ["a Timer of a second between automatic steps", ["A", "Wait", "B", "C"], [`<bpmn:intermediateCatchEvent id="Wait">${timer("PT1S")}</bpmn:intermediateCatchEvent>`, ...["A", "B", "C"].map((id) => asyncBefore(plain(id)))]],
];
for (const [what, line, elements] of chains) {
  test(`three hours of a reminder each minute that leads through ${what} are made up for, and none of it is held`, async (context) => {
    const world = await onLateServer(context, await model(user("U"), boundary("Tick", "U", each("PT1M")), ...elements, end("End2"), along(["Start", "U", "End"], ["Tick", ...line, "End2"])), { services: 30 });
    await world.outage(3 * 3_600_000);
    let most = 0;
    const tookMs = await world.until(() => {
      const { holds, view } = world.snapshot()!;
      assert.deepEqual(holds, [], `held after ${String(world.judged.length)} firings`);
      most = Math.max(most, view!.openWaits.length);
      return caughtUp(world) && view!.openWaits.length === 2;
    }, 120_000);
    context.diagnostic(`${String(tookMs)} ms, at most ${String(most)} open waits`);
    assert.ok(most < 32, String(most));
    await world.replays();
  });
}

/** `U`, reminded by `count` Timers each `period`, of which each date leads through `line`, whose elements are numbered as the Timers are. */
const remindersThrough = (count: number, period: string, line: readonly (readonly [string, (id: string) => string])[], ...rest: readonly string[]) => model(user("U"), end("End2"),
  ...range(count).flatMap((index) => [boundary(`Tick${String(index)}`, "U", each(period)), ...line.map(([id, element]) => element(`${id}${String(index)}`))]), ...rest,
  along(["Start", "U", "End"], ...range(count).map((index) => [`Tick${String(index)}`, ...line.map(([id]) => `${id}${String(index)}`), "End2"])));
const remindersBeforeDeadline = (count: number, length: string, due: string) => model(user("U"), boundary("Deadline", "U", duration(due), true), user("Late"), end("End2"),
  ...range(count).map((index) => boundary(`Tick${String(index)}`, "U", each("PT1M")) + pause(length)[1](`Wait${String(index)}`)),
  along(["Start", "U", "End"], ["Deadline", "Late", "End"], ...range(count).map((index) => [`Tick${String(index)}`, `Wait${String(index)}`, "End2"])));
const pause = (length: string) => ["Wait", (id: string): string => `<bpmn:intermediateCatchEvent id="${id}">${timer(length)}</bpmn:intermediateCatchEvent>`] as const;
const steps = (...ids: readonly string[]) => ids.map((id) => [id, (its: string): string => asyncBefore(plain(its))] as const);

/** More than all the places for Timers, were the dates made up for at the full pace; before 2027 the host held one within seconds. */
const floods = [
  [1, "PT1M", "a Timer of fifty seconds", [pause("PT50S")], 3, 230],
  [1, "PT1M", "a Timer that is longer than the time between two dates", [pause("PT70S")], 3, 310],
  [4, "PT1M", "a Timer of twenty seconds", [pause("PT20S")], 1, 120],
  [20, "PT10M", "three steps", steps("A", "B", "C"), 1, 60],
  [40, "PT10M", "one step", steps("A"), 1, 60],
  [60, "PT10M", "one step", steps("A"), 0.5, 220],
] as const;
for (const [count, period, what, line, hours, withinS] of floods) {
  test(`the dates that ${String(count)} reminders each ${period} missed in ${String(hours)} h, each with ${what} behind it, wait for places, and none is held`, async (context) => {
    const world = await onLateServer(context, await remindersThrough(count, period, line));
    await world.outage(hours * 3_600_000);
    const ids = range(count).map((index) => `Tick${String(index)}`);
    let most = 0;
    const tookMs = await world.until(() => {
      const { holds, view } = world.snapshot()!;
      assert.deepEqual(holds, [], `held after ${String(world.judged.length)} firings`);
      most = Math.max(most, view!.openWaits.length - 1);
      return ids.every((id) => caughtUp(world, id));
    }, withinS * 1_000);
    context.diagnostic(`${String(tookMs)} ms, at most ${String(most)} Timers`);
    assert.ok(most <= chainCapacity.pendingTimers, String(most));
    const periodMs = period === "PT1M" ? 60_000 : 600_000;
    for (const id of ids) {
      // One that waited for a place is judged twice.
      const dates = [...new Set(world.judged.filter(([judged]) => judged === id).map(([, dateMs]) => dateMs))];
      assert.deepEqual(dates, dates.map((_, index) => dates[0]! + index * periodMs), `each date of ${id} in turn`);
    }
    await world.replays();
  });
}

test("while dates wait for a place, the page tells what for, and a person beside them has the next task after one turn", async (context) => {
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1M")), pause("PT50S")[1]("Wait"), end("End2"), user("Q"), ...steps("A", "B").map(([id, element]) => element(id)), user("V"),
    along(["Start", "Split", "U", "End"], ["Tick", "Wait", "End2"], ["Split", "Q", "A", "B", "V", "End"])));
  await world.outage(3 * 3_600_000);
  await world.pass(20_000);
  const { waitingSteps, view } = world.snapshot()!;
  assert.deepEqual(waitingSteps?.steps.map(({ occurrence, cause }) => [occurrence.elementId, cause]), [["Tick", "freePlace"]]);
  const [step] = waitingSteps!.steps;
  assert.ok(step.cause === "freePlace" && step.follows.elementId === "Wait" && step.followsDueMs > world.temporal.now, JSON.stringify(step));
  const firings = world.judged.length;
  await world.pass(10_000);
  assert.equal(world.judged.length, firings, "nothing is asked again before one of the Timers ends");
  assert.ok(view!.openWaits.length <= 60, String(view!.openWaits.length));
  const answer = world.complete("Q");
  assert.ok(await world.until(() => world.waits("V").length === 1) <= 1_001);
  assert.equal(answer(), "committed");
  await world.replays();
});

test("an instance that always has nearly all places taken, by Timers that end much later, makes up for its dates at once", async (context) => {
  const late = range(56).map((index) => `Late${String(index)}`);
  const world = await onLateServer(context, await model(user("U"), boundary("Tick", "U", each("PT10M")), pause("PT30M")[1]("Wait"), end("End2"), ...late.map((id) => boundary(id, "U", duration("PT110M"))),
    along(["Start", "U", "End"], ["Tick", "Wait", "End2"], ...late.map((id) => [id, "End2"]))));
  await world.outage(3_600_000);
  assert.ok(await world.until(() => caughtUp(world)) <= 1_001);
  assert.deepEqual(world.snapshot()!.holds, []);
  await world.replays();
});

/** What a reminder of each minute leads to, and whether its step is held, as nothing ends within an hour of its date. */
const withoutOutage = [["PT30M", false], ["PT70M", false], ["PT110M", true], ["PT3H", true]] as const;
for (const [length, isHeld] of withoutOutage) {
  test(`a deadline after six hours comes on its date beside a reminder each minute that leads to a Timer of ${length}`, async (context) => {
    const world = await onLateServer(context, await remindersBeforeDeadline(1, length, "PT6H"));
    const dueMs = firesAt(world.waits("Deadline")[0]!)!;
    let held = false;
    await world.until(() => {
      // A Run that has just begun tells nothing yet.
      held ||= (world.snapshot()?.holds.length ?? 0) > 0;
      return world.waits("Late").length === 1;
    }, 7 * 3_600_000);
    assert.ok(world.temporal.now - dueMs <= 1_001, String(world.temporal.now - dueMs));
    assert.equal(held, isHeld);
    await world.replays();
  });
}

/** Reminders of each minute, what each leads to, and whether all their dates find a place, so that all of them go before the deadline. */
const afterOutage = [[1, "PT5S", true], [1, "PT50S", true], [4, "PT20S", true], [1, "PT110S", false]] as const;
for (const [count, length, areAllMadeUp] of afterOutage) {
  test(`a deadline that was missed with ${String(count)} reminders each minute that lead to a Timer of ${length} comes ${areAllMadeUp ? "once their earlier dates are made up for" : "before those that are refused a place"}, and nothing is held`, async (context) => {
    const world = await onLateServer(context, await remindersBeforeDeadline(count, length, "PT179M30S"));
    await world.outage(3 * 3_600_000);
    await world.until(() => {
      assert.deepEqual(world.snapshot()?.holds ?? [], []);
      return world.waits("Late").length === 1;
    }, 3_600_000);
    for (const id of range(count).map((index) => `Tick${String(index)}`)) {
      const dates = [...new Set(world.judged.filter(([judged]) => judged === id).map(([, dateMs]) => dateMs))];
      assert.deepEqual(dates, dates.map((_, index) => dates[0]! + index * 60_000), `each date of ${id} in turn`);
      if (areAllMadeUp) assert.equal(dates.length, 179);
      else assert.ok(dates.length < 179, String(dates.length));
    }
    await world.replays();
  });
}

test("a reminder finds no place behind Timers that repeat in loops, is held an hour after its date, and lets the deadline come on its own", async (context) => {
  const loops = range(61).map(String);
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT10M")), `<bpmn:parallelGateway id="Both"/>`, ...["One", "Two"].map(pause("PT5H")[1]), end("End2"), boundary("Deadline", "U", duration("PT2H"), true), user("Late"),
    ...loops.map((n) => xor(`X${n}`) + pause("PT20M")[1](`Again${n}`)),
    along(["Start", "Split", "U", "End"], ["Tick", "Both", "One", "End2"], ["Both", "Two", "End2"], ["Deadline", "Late", "End"], ...loops.map((n) => ["Split", `X${n}`, `Again${n}`, `X${n}`]))));
  const [dateMs, dueMs] = [firesAt(world.waits("Tick")[0]!)!, firesAt(world.waits("Deadline")[0]!)!];
  await world.pass(3_600_000);
  assert.deepEqual([world.snapshot()!.holds, world.snapshot()!.waitingSteps?.steps.map(({ occurrence }) => occurrence.elementId)], [[], ["Tick"]]);
  await world.until(() => world.snapshot()!.holds.length === 1, 3_600_000);
  assert.ok(world.temporal.now - dateMs <= 3_605_000, String(world.temporal.now - dateMs));
  await world.until(() => world.waits("Late").length === 1, 3_600_000);
  assert.ok(world.temporal.now - dueMs <= 1_001, String(world.temporal.now - dueMs));
  await world.replays();
});

test("a person's next step waits for no place behind the dates that lead through the same step", async (context) => {
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1M")), xor("Join"), asyncBefore(plain("A")), `<bpmn:parallelGateway id="Both"/>`, pause("PT50S")[1]("One"), pause("PT40S")[1]("Two"), end("End2"), user("Q"),
    along(["Start", "Split", "U", "End"], ["Tick", "Join", "A", "Both", "One", "End2"], ["Both", "Two", "End2"], ["Split", "Q", "Join"])));
  await world.outage(3 * 3_600_000);
  await world.pass(20_300);
  const ofDates = new Set(world.waits("A").map(({ id }) => id.activation));
  assert.ok(ofDates.size > 0, "a step of a date waits");
  world.complete("Q");
  await world.pass(1_001);
  assert.deepEqual(world.waits("A").filter(({ id }) => !ofDates.has(id.activation)), []);
  await world.replays();
});

test("the next Run takes the dates it finds missed by date, though the last one due was opened first", async (context) => {
  const ids = range(24).map((index) => `Once${String(index)}`);
  const world = await onLateServer(context, await model(user("U"), ...ids.map((id, index) => boundary(id, "U", duration(`PT${String((24 - index) * 10)}M`))), end("End2"),
    along(["Start", "U", "End"], ...ids.map((id) => [id, "End2"]))));
  await world.outage(5 * 3_600_000);
  world.rolls(true);
  await world.until(() => world.temporal.run("W")!.ordinal > 1);
  world.rolls(false);
  assert.ok(world.judged.length < ids.length, "the first Run left some");
  await world.until(() => world.judged.length === ids.length);
  assert.deepEqual(world.judged.map(([id]) => id), [...ids].reverse());
  await world.replays();
});

test("dates and an input that lead through the same steps go through them side by side, and none goes twice or is left", async (context) => {
  const ids = ["A", "B", "C"];
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1M")), user("Q"), xor("Join"), ...ids.map((id) => asyncBefore(plain(id))), end("End2"),
    along(["Start", "Split", "U", "End"], ["Tick", "Join", ...ids, "End2"], ["Split", "Q", "Join"])));
  await world.outage(3 * 3_600_000);
  await world.pass(5_500);
  world.complete("Q");
  const dates = world.judged.filter(([id]) => id === "Tick").length;
  const tookMs = await world.until(() => world.judged.filter(([id]) => id === "C").length > dates);
  assert.ok(tookMs < 5_000, String(tookMs));
  await world.until(() => caughtUp(world) && world.snapshot()!.view!.openWaits.length === 2, 120_000);
  assert.deepEqual(world.snapshot()!.holds, []);
  const count = (id: string): number => world.judged.filter(([judged]) => judged === id).length;
  assert.deepEqual(ids.map(count), ids.map(() => count("Tick") + 1));
  await world.replays();
});

test("a person's next step that would end the reminders of another task still waits for those due before it", async (context) => {
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1S")), end("End2"), user("Q"), asyncBefore(plain("A")), `<bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent>`,
    along(["Start", "Split", "U", "End"], ["Tick", "End2"], ["Split", "Q", "A", "Stop"])));
  await world.outage(60_000);
  const answer = world.complete("Q");
  await world.until(() => world.temporal.run("W")!.status === "COMPLETED");
  assert.equal(answer(), "committed");
  const [dates, step] = [world.judged.filter(([id]) => id === "Tick").map(([, dateMs]) => dateMs), world.judged.find(([id]) => id === "A")!];
  assert.deepEqual(dates, dates.map((_, index) => dates[0]! + index * 1_000), "each date once");
  assert.ok(dates.at(-1)! <= step[1] && dates.at(-1)! >= step[1] - 1_000, `the last date ${String(dates.at(-1))}, the step's ${String(step[1])}`);
  await world.replays();
});

test("two reminders take turns by their dates", async (context) => {
  const world = await onLateServer(context, await model(user("U"), boundary("Tick", "U", each("PT1S")), boundary("Tock", "U", each("PT2S")), end("End2"), end("End3"),
    along(["Start", "U", "End"], ["Tick", "End2"], ["Tock", "End3"])));
  await world.outage(20_000);
  const begunMs = world.judged.length;
  assert.equal(begunMs, 0);
  await world.until(() => caughtUp(world) && caughtUp(world, "Tock"));
  const first = world.judged[0]![1] - 1_000;
  assert.deepEqual(world.judged.slice(0, 6).map(([id, dateMs]) => [id, (dateMs - first) / 1_000]), [["Tick", 1], ["Tock", 2], ["Tick", 2], ["Tock", 4], ["Tick", 3], ["Tock", 6]]);
  await world.replays();
});

const loops: readonly (readonly [string, () => Promise<JsonValue>, Parameters<typeof onLateServer>[2], (world: World) => number, number])[] = [
  ["through one automatic step", () => model(user("U"), split, xor("X"), asyncBefore(plain("A")), along(["Start", "Split", "U", "End"], ["Split", "X", "A", "X"])), {},
    ({ judged }) => judged.length, 21],
  ["through five automatic steps", () => model(user("U"), split, xor("X"), ...range(5).map((index) => asyncBefore(plain(`A${String(index)}`))),
    along(["Start", "Split", "U", "End"], ["Split", "X", ...range(5).map((index) => `A${String(index)}`), "X"])), {}, ({ judged }) => judged.length, 25],
  ["that asks a service", () => model(user("U"), split, xor("X"), asyncAfter(service("S1")), along(["Start", "Split", "U", "End"], ["Split", "X", "S1", "X"])), { services: 50 },
    ({ calls }) => calls(), 21],
  ["that throws a Signal", () => throwing(user("U"), split, xor("X"), asyncBefore(plain("A")), thrower("T"), along(["Start", "Split", "U", "End"], ["Split", "X", "A", "T", "X"])), { offers: 30, signals: true },
    ({ thrown }) => thrown(), 21],
  ["beside a service that answers all the time", () => model(user("U"), split, xor("X"), asyncBefore(plain("A")), xor("Y"), service("S1"),
    along(["Start", "Split", "U", "End"], ["Split", "X", "A", "X"], ["Split", "Y", "S1", "Y"])), { services: 50 }, ({ judged }) => judged.length, 21],
];
for (const [what, program, options, rounds, most] of loops) {
  test(`a loop ${what} goes on, and no faster than a step each second`, async (context) => {
    const world = await onLateServer(context, await program(), options);
    await world.pass(20_000);
    assert.ok(rounds(world) <= most && rounds(world) >= most - 3, String(rounds(world)));
    await world.replays();
  });
}

test("a loop that another party answers at once goes no faster than a step each second", async (context) => {
  const world = await onLateServer(context, await model(split, user("Z"), xor("X"), asyncBefore(plain("A")), user("U"), along(["Start", "Split", "Z", "End"], ["Split", "X", "A", "U", "X"])));
  const from = world.temporal.now;
  let rounds = 0;
  while (world.temporal.now < from + 20_000) {
    await world.until(() => world.waits("U").length === 1);
    rounds += 1;
    const answer = world.complete("U", rounds);
    await world.until(() => answer() === "committed");
  }
  assert.ok(rounds > 17 && rounds < 23, String(rounds));
  await world.replays();
});

test("a hundred instances one after another end one a second as the steps of a loop do", async (context) => {
  const world = await onLateServer(context, await model(user("Q"),
    service("M").replace("/>", `><bpmn:multiInstanceLoopCharacteristics isSequential="true" camunda:asyncAfter="true"><bpmn:loopCardinality>100</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:serviceTask>`),
    user("V"), along(["Start", "Q", "M", "V", "End"])));
  await world.pass(5_000);
  world.complete("Q");
  const tookMs = await world.until(() => world.waits("V").length === 1, 200_000);
  assert.ok(tookMs > 95_000 && tookMs < 105_000, String(tookMs));
  await world.replays();
});

test("ten automatic steps that throw Signals are done in seconds beside twenty completions a second", async (context) => {
  const ids = range(10).map(String);
  const world = await onLateServer(context, await throwing(split, user("Q"), xor("Y"), user("U"), ...ids.map((id) => asyncBefore(plain(`A${id}`)) + thrower(`T${id}`)), user("V"),
    along(["Start", "Split", "Q", ...ids.flatMap((id) => [`A${id}`, `T${id}`]), "V", "End"], ["Split", "Y", "U", "Y"])), { offers: 30, signals: true });
  await world.pass(5_000);
  let round = 0;
  const completes = (): void => {
    if (world.waits("V").length === 1) return;
    round += 1;
    world.complete("U", round);
    world.temporal.after(50, "the test", "the next person", completes);
  };
  completes();
  await world.pass(500);
  world.complete("Q");
  const tookMs = await world.until(() => world.waits("V").length === 1);
  assert.ok(tookMs < 2_000, String(tookMs));
  assert.ok(round > 10, String(round));
  await world.replays();
});

test("Timers that each lead into a step at the kernel's limit are spread over Workflow Tasks", async (context) => {
  const ids = range(6).map(String);
  const world = await onLateServer(context, await model(user("U"), ...ids.map((id) => boundary(`T${id}`, "U", duration("PT10S")) + xor(`G${id}`) + plain(`A${id}`) + plain(`B${id}`)),
    along(["Start", "U", "End"], ...ids.map((id) => [`T${id}`, `G${id}`, `A${id}`, `B${id}`, `G${id}`]))));
  await world.outage(20_000);
  await world.until(() => world.snapshot()?.holds.length === 6);
  assert.equal(mostAtOnce(world), 1);
  await world.replays();
});

/** `Q`, then the step `Bad` in a job, then `V`. */
const badBehind = (...more: readonly string[]): string => [user("Q"), asyncBefore(plain("Bad")), user("V"), ...more, along(["Start", "Q", "Bad", "V", "End"])].join("");
const message = (id: string, on: string): string => `<bpmn:boundaryEvent id="${id}" attachedToRef="${on}"><bpmn:messageEventDefinition id="${id}D" messageRef="M"/></bpmn:boundaryEvent>`;
const makesReady = (world: World, elementId: string, value = true) =>
  world.command(`ready ${String(value)}`, world.waits(elementId)[0]!.id, { kind: "setVariables", values: [{ name: "ready", value: { kind: "boolean", value } }] });

/** Each input that a step follows: its model, how long the others take, and how it comes, with the answers it is to have at once or after its registration. */
const inputs: readonly (readonly [string, () => Promise<JsonValue>, Parameters<typeof onLateServer>[2], (world: World) => Promise<readonly (() => string | null)[]>, readonly string[]])[] = [
  ["a completion", () => model(badBehind()), {}, async (world) => [world.complete("Q")], ["committed"]],
  ["a completion that changes what the instance waits for", () => wireProgram("message", ["M"], badBehind(message("ByM", "Q"), end("End2"), along(["ByM", "End2"]).replaceAll('id="F', 'id="G'))), { signals: true, registers: 20 },
    async (world) => [world.complete("Q")], ["committed"]],
  ["a completion that waits for its registration while reminders go on", () => wireProgram("message", ["M"], [split, user("U"), boundary("Tick", "U", each("PT1S")), end("End3"), user("Q"), message("ByM", "Q"), end("End2"),
    asyncBefore(plain("Bad")), user("V"), along(["Start", "Split", "U", "End"], ["Tick", "End3"], ["Split", "Q", "Bad", "V", "End2"], ["ByM", "End2"])].join("")), { signals: true, registers: 3_500 },
  async (world) => [world.complete("Q")], ["committed"]],
  ["a completion that throws a Signal", () => throwing(user("Q"), thrower("T"), asyncBefore(plain("Bad")), user("V"), along(["Start", "Q", "T", "Bad", "V", "End"])), { signals: true, offers: 30 },
    async (world) => [world.complete("Q")], ["committed"]],
  ["a completion that comes to one Workflow Task with a Timer", () => model(split, user("Q"), `<bpmn:intermediateCatchEvent id="Wait">${timer("PT6S")}</bpmn:intermediateCatchEvent>`, asyncBefore(plain("Bad")), user("V"),
    along(["Start", "Split", "Q", "End"], ["Split", "Wait", "Bad", "V", "End"])), {}, async (world) => {
    const answer = world.complete("Q");
    await world.outage(3_000);
    return [answer];
  }, ["committed"]],
  ["a Message's delivery", () => wireProgram("message", ["M"], badBehind(message("ByM", "Q"), along(["ByM", "Bad"]).replaceAll('id="F', 'id="G'))), { signals: true }, async (world) => {
    const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: "M", address: { name: "M" }, criteria: [], variables: [], mode: "any" });
    const program = kernelPort.decodeProgram(world.program);
    const state = JSON.parse((world.temporal.peek("W", "state", 0) as { readonly text: string }).text) as JsonValue;
    const scan = populationPort.messageReceivers(program, kernelPort.decodeState(program, state), populationPort.publication(command));
    assert.ok(scan.kind === "receivers" && scan.receivers.length === 1);
    const [target, channel] = scan.receivers[0]!;
    return [world.asks("the ingress", () => world.temporal.client().workflow.getHandle("W").executeUpdate("populationDeliver",
      { args: [{ deliveryId: "M#1", performing: null, reach: "the reach", delivery: populationPort.messageDelivery(command, target, channel) }] }))];
  }, ["committed"]],
  ["a variable and the retry of an incident", () => model(failingJob(null).replaceAll("Check", "Bad"), along(["Start", "Bad"])), {}, async (world) => {
    const [wait] = world.waits("Bad");
    return [makesReady(world, "Bad"), world.command("retry", wait!.id, { kind: "retryIncident", generation: 1 })];
  }, ["committed", "committed"]],
  ["the release of a step that was held at the kernel's limit", () => model(user("U"), boundary("Tick", "U", duration("PT8S")), xor("Check").replace("/>", ' default="Again"/>'), plain("A"), asyncBefore(plain("Bad")), end("End2"),
    `<bpmn:sequenceFlow id="Again" sourceRef="Check" targetRef="A"/><bpmn:sequenceFlow id="Out" sourceRef="Check" targetRef="Bad"><bpmn:conditionExpression>\${ready}</bpmn:conditionExpression></bpmn:sequenceFlow>`,
    along(["Start", "U", "End"], ["Tick", "Check"], ["A", "Check"], ["Bad", "End2"])), {}, async (world) => {
    makesReady(world, "U", false);
    await world.until(() => world.snapshot()?.holds.length === 1);
    const [ready, step] = [makesReady(world, "U"), world.snapshot()!.holds[0]!];
    await world.until(() => ready() === "committed");
    return [world.asks("a person", () => new ProcessClient(world.temporal.client(), "q").release("W",
      { life: world.temporal.run("W")!.info.firstExecutionRunId, number: step.number, occurrence: step.occurrence, commandId: "release" }, Infinity))];
  }, ["released"]],
  ["a start", () => model(user("Q"), along(["Start", "Q", "End"])), {}, async (world) =>
    [world.asks("the starter", await model(asyncBefore(plain("Bad")), user("V"), along(["Start", "Bad", "V", "End"])).then((program) => () => new ProcessClient(world.temporal.client(), "q").start({ workflowId: "W2", program,
      config: world.config, start: { kind: "start", commandId: "start", instanceId: "I2", variables: [] } })))], ["committed"]],
  ["a start by the population", () => model(user("Q"), along(["Start", "Q", "End"])), {}, async (world) => {
    const program = await wireProgram("message", [], [asyncBefore(plain("Bad")), user("V"), along(["Start", "Bad", "V", "End"])].join(""), null,
      { starting: `<bpmn:timerEventDefinition id="StartD">${duration("PT1S")}</bpmn:timerEventDefinition>` });
    const start = new WithStartWorkflowOperation("runProcess", { workflowId: "W2", taskQueue: "q", workflowIdConflictPolicy: "USE_EXISTING",
      args: [{ kind: "populationStart", program, config: world.config, population: { population: "P", deploymentId: 1 }, request: populationPort.timerStartRequest("I2", "Start") }] });
    return [world.asks("the ingress", () => world.temporal.client().workflow.executeUpdateWithStart(populationStartedUpdate, { args: ["the reach"], startWorkflowOperation: start }))];
  }, ["committed"]],
];
for (const [what, program, options, comes, answers] of inputs) {
  test(`${what} is answered though the step behind it fails its Workflow Task each time`, async (context) => {
    const world = await onLateServer(context, await program(), options);
    await world.pass(5_000);
    world.breaks("Bad");
    const given = await comes(world);
    await world.pass(30_000);
    assert.deepEqual(given.map((answer) => answer()), answers);
    assert.match(String(world.temporal.run(what.startsWith("a start") ? "W2" : "W")!.taskFailure), /a fault of ours/u, "the step was to go");
  });
}

test("a deadline that a completion frees of the reminders before it goes in a later Workflow Task than the completion", async (context) => {
  const world = await onLateServer(context, await throwing(`<bpmn:subProcess id="Sub"><bpmn:startEvent id="SubStart"/>${user("U")}${boundary("Tick", "U", each("PT1S"))}${thrower("T")}${user("V")}${end("End2")}${end("End3")}`,
    `${along(["SubStart", "U", "V", "End3"], ["Tick", "T", "End2"]).replaceAll('id="F', 'id="I')}</bpmn:subProcess>`,
    boundary("Deadline", "Sub", duration("PT5.5S"), true), user("Late"), along(["Start", "Sub", "End"], ["Deadline", "Late", "End"])), { signals: true, offers: 30, settles: 4_000 });
  await world.outage(20_000);
  await world.pass(2_000);
  assert.ok(world.judged.some(([id]) => id === "Deadline"), "it was found to wait");
  world.breaks("Deadline");
  const answer = world.complete("U");
  await world.pass(30_000);
  assert.deepEqual([answer(), world.waits("V").length], ["committed", 1]);
  assert.match(String(world.temporal.run("W")!.taskFailure), /a fault of ours/u);
});

test("a reminder whose Signals settle while its turn is full goes on with the next turn", async (context) => {
  for (const before of [6, 4, 2]) {
    const world = await onLateServer(context, await throwing(user("U"), boundary("Remind", "U", each("PT1S")), thrower("T"), end("End2"),
      boundary("Quiet", "U", `<bpmn:timeCycle>R${String(turnFirings - before)}/PT0.1S</bpmn:timeCycle>`), end("End3"), along(["Start", "U", "End"], ["Remind", "T", "End2"], ["Quiet", "End3"])),
    { signals: true, offers: 30, settles: 300 });
    await world.outage(20_000);
    await world.until(() => caughtUp(world, "Remind"));
  }
});

/** The silent service `Asked` and the reminders of `U` in `Sub`, which `Deadline` ends after 200.5 seconds. */
const silentBesideReminders = () => model(`<bpmn:subProcess id="Sub"><bpmn:startEvent id="SubStart"/><bpmn:parallelGateway id="Fork"/>${service("Asked")}${user("U")}${boundary("Tick", "U", each("PT1S"))}${end("End2")}${end("End3")}`,
  `${along(["SubStart", "Fork", "Asked", "End3"], ["Fork", "U", "End3"], ["Tick", "End2"]).replaceAll('id="F', 'id="I')}</bpmn:subProcess>`,
  boundary("Deadline", "Sub", duration("PT200.5S"), true), user("Late"), along(["Start", "Sub", "End"], ["Deadline", "Late", "End"]));

function markAt(context: TestContext, bytes: number): void {
  const { runWeightBytes } = chainCapacity;
  context.after(() => { chainCapacity.runWeightBytes = runWeightBytes; });
  chainCapacity.runWeightBytes = bytes;
}

test("a full Run that waits for a silent service makes up for the reminders and then lets the deadline free it", async (context) => {
  const world = await onLateServer(context, await silentBesideReminders(), { services: 1e12 });
  await world.until(() => world.waits("U").length === 1);
  markAt(context, 30 * 1_024);
  await world.outage(400_000);
  const tookMs = await world.until(() => world.waits("Late").length === 1);
  // 200 reminders, after each of which the deadline is judged again.
  assert.ok(tookMs < 40_000, String(tookMs));
  assert.ok(world.temporal.run("W")!.ordinal > 1);
  await world.replays();
});

test("the next Run goes on with the dates that its predecessor had not made up for, each once", async (context) => {
  const world = await onLateServer(context, await besideReminders());
  await world.outage(300_000);
  await world.until(() => world.judged.length >= turnFirings);
  world.rolls(true);
  world.complete("Q");
  await world.until(() => world.temporal.run("W")!.ordinal > 1);
  world.rolls(false);
  await world.until(() => caughtUp(world) && world.waits("V").length === 1);
  const dates = world.judged.filter(([id]) => id === "Tick").map(([, dateMs]) => dateMs);
  assert.deepEqual(dates, dates.map((_, index) => dates[0]! + index * 1_000));
  await world.replays();
});

test("an input and the Timer for what waits come to one Workflow Task, and the step behind that input waits for a later one", async (context) => {
  const world = await onLateServer(context, await model(split, user("P1"), asyncBefore(plain("A")), user("V"), end("End2"), user("Q"), asyncBefore(plain("B")), user("W1"),
    along(["Start", "Split", "P1", "A", "V", "End2"], ["Split", "Q", "B", "W1", "End"])));
  await world.pass(5_000);
  const first = world.complete("P1");
  await world.until(() => first() === "committed");
  world.complete("Q");
  await world.outage(2_000);
  await world.until(() => world.waits("V").length === 1);
  assert.deepEqual(world.judged.map(([id]) => id), ["A"]);
  await world.until(() => world.waits("W1").length === 1);
  await world.replays();
});

test("a replay on the stand-in tells of a Run that decided by what its history does not hold", async () => {
  let asked = 0;
  const temporal = new TemporalStandIn({ activities: {}, workflows: { sleeps: async (args: unknown) => {
    asked += 1;
    await sleep((args as { readonly ms: number }).ms * asked);
  } } });
  const run = temporal.begin("sleeps", { workflowId: "W", args: [{ ms: 5 }] }, null) as Run;
  assert.ok(await temporal.settle(() => run.status === "COMPLETED"));
  assert.deepEqual(await temporal.replay(run), { sent: [["timer of 5 ms"], []], again: [["timer of 10 ms"], []] });
});
