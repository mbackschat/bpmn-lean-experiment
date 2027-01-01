/**
 * Which steps go without a Timer of Temporal (`due-steps.ts`): how soon a person has their next step, beside missed dates too, which keep
 * the pace of Temporal, and how slow a loop stays. The compiled Workflows and clients run on the real kernel over the stand-in for Temporal.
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
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");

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
/** The longest that a Timer of a second takes on the stand-in's server. */
const aTurnMs = 1_250;
const caughtUp = ({ waits, temporal }: World): boolean => waits("Tick").length > 0 && waits("Tick").every((wait) => firesAt(wait)! > temporal.now);
/** The most firings judged at one time, which is in one Workflow Task. */
const mostAtOnce = ({ judged }: World): number => Math.max(...[...Map.groupBy(judged, ([, , atMs]) => atMs).values()].map(({ length }) => length));

test("ten automatic steps behind a person's completion wait for one Timer together, and those behind services for none", async (context) => {
  const ids = range(10).map((index) => `A${String(index)}`);
  const steps = await onLateServer(context, await model(user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"])));
  await steps.pass(5_000);
  steps.complete("Q");
  const tookMs = await steps.until(() => steps.waits("V").length === 1);
  assert.ok(tookMs <= aTurnMs, String(tookMs));
  await steps.replays();
  const services = await onLateServer(context, await model(user("Q"), ...ids.map((id) => asyncAfter(service(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"])));
  await services.pass(5_000);
  services.complete("Q");
  assert.equal(await services.until(() => services.waits("V").length === 1), 0);
  await services.replays();
});

/** Wide work behind a person's completion: what stands at the end as often as tokens do, by when, and how many firings a Workflow Task takes at most. */
const wide = [
  ["sixty tasks with a step before each", 60, aTurnMs, 60, () => model(user("Q"), instances("V", 60, "asyncBefore"), along(["Start", "Q", "V", "End"]))],
  ["thirty tokens with five automatic steps each", 30, 3 * aTurnMs, chainCapacity.pendingTimers, () => model(user("Q"), split, ...range(30).map((n) => range(5).map((step) => asyncBefore(plain(`S${String(n)}x${String(step)}`))).join("") + user(`V${String(n)}`)),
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

test("a person beside a catch-up has the next task after one turn, and an input refused meanwhile changes nothing for a replay", async (context) => {
  const world = await onLateServer(context, await besideReminders());
  await world.outage(600_000);
  await world.pass(500);
  const answer = world.complete("Q");
  const refused = world.complete("V", 7);
  assert.ok(await world.until(() => world.waits("V").length === 1) <= aTurnMs);
  assert.equal(answer(), "committed");
  await world.pass(10_000);
  assert.ok(!caughtUp(world), "the reminders are far from made up for");
  assert.notEqual(refused(), "committed");
  const dates = world.judged.filter(([id]) => id === "Tick").map(([, dateMs]) => dateMs);
  assert.ok(dates.length >= 8, String(dates.length));
  assert.deepEqual(dates, dates.map((_, index) => dates[0]! + index * 1_000), "each date once");
  await world.replays();
});

/** `U`, reminded of each second by `count` Timers, beside `rest`, which follows `Split`. */
const manyReminders = (count: number, line: readonly string[], ...rest: readonly string[]) => model(split, user("U"), ...range(count).map((index) => boundary(`Tick${String(index)}`, "U", each("PT1S"))), end("End2"), end("End3"),
  ...rest, along(["Start", "Split", "U", "End"], ...range(count).map((index) => [`Tick${String(index)}`, "End2"]), ["Split", ...line]));

test("a row of ten steps behind a person's completion does not wait for the missed dates of sixty reminders, nor do those wait for it", async (context) => {
  const ids = range(10).map((index) => `A${String(index)}`);
  const world = await onLateServer(context, await manyReminders(60, ["Q", ...ids, "V", "End3"], user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V")));
  await world.outage(60_000);
  await world.pass(3_500);
  const before = world.judged.length;
  world.complete("Q");
  assert.ok(await world.until(() => world.waits("V").length === 1) <= aTurnMs);
  await world.pass(5_000);
  const dates = Map.groupBy(world.judged.slice(before).filter(([id]) => id.startsWith("Tick")), ([id]) => id);
  assert.equal(dates.size, 60);
  for (const [id, { length }] of dates) assert.ok(length >= 4, `${id} went ${String(length)} times in six seconds`);
  await world.replays();
});

test("a person's service and the steps behind it go beside thirty reminders that each lead through a step", async (context) => {
  const [ids, ticks] = [range(5).map((index) => `A${String(index)}`), range(30).map(String)];
  const world = await onLateServer(context, await model(split, user("U"), ...ticks.map((id) => boundary(`Tick${id}`, "U", each("PT1M")) + asyncBefore(plain(`Then${id}`))), end("End2"),
    user("Q"), asyncBefore(service("S1")), ...ids.map((id) => asyncBefore(plain(id))), user("V"), end("End3"),
    along(["Start", "Split", "U", "End"], ...ticks.map((id) => [`Tick${id}`, `Then${id}`, "End2"]), ["Split", "Q", "S1", ...ids, "V", "End3"])), { services: 30 });
  await world.outage(1_800_000);
  await world.pass(3_300);
  world.complete("Q");
  const tookMs = await world.until(() => world.waits("V").length === 1);
  assert.ok(tookMs < 2_000, String(tookMs));
  await world.replays();
});

test("steps side by side behind an input go together however heavy they are, as Temporal would fire them", async (context) => {
  // Each step loops until it has published too much, so that it is held.
  const loops = range(6).map(String);
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1S")), end("End2"), user("Q"), `<bpmn:parallelGateway id="Fan"/>`,
    ...loops.map((n) => asyncBefore(plain(`J${n}`)) + xor(`G${n}`) + plain(`A${n}`) + plain(`B${n}`)),
    along(["Start", "Split", "U", "End"], ["Tick", "End2"], ["Split", "Q", "Fan"], ...loops.map((n) => ["Fan", `J${n}`, `G${n}`, `A${n}`, `B${n}`, `G${n}`]))));
  await world.outage(600_000);
  world.complete("Q");
  await world.until(() => world.snapshot()?.holds.length === loops.length);
  assert.equal(new Set(world.judged.filter(([id]) => id.startsWith("J")).map(([, , atMs]) => atMs)).size, 1);
  await world.replays();
});

test("sixty steps in a row behind an input go in one Workflow Task, and in several beside much data", async (context) => {
  const ids = range(60).map((index) => `A${String(index)}`);
  const program = await model(user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"]));
  const most: number[] = [];
  // Equal values would stand in the state once.
  for (const isLarge of [false, true]) {
    const world = await onLateServer(context, program);
    if (isLarge) for (const part of range(3)) {
      const answer = world.command(`data ${String(part)}`, world.waits("Q")[0]!.id, { kind: "setVariables", values: range(8).map((index) => ({ name: `data${String(part)}x${String(index)}`, value: { kind: "string", value: String(part * 8 + index).padEnd(7_500, "x") } })) });
      await world.until(() => answer() === "committed");
    }
    await world.pass(5_000);
    world.complete("Q");
    await world.until(() => world.waits("V").length === 1);
    most.push(mostAtOnce(world));
    await world.replays();
  }
  assert.equal(most[0], ids.length);
  assert.ok(most[1]! > 30 && most[1]! < 50, String(most[1]));
});

/** Eleven Timers that one missed date opens beside `count` long ones, and a Timer due soon after the outage. */
const crowd = (count: number) => {
  const [further, long] = [range(10).map((index) => `Further${String(index)}`), range(count).map((index) => `Long${String(index)}`)];
  return { elements: [user("UX"), boundary("X", "UX", duration("PT70M")), `<bpmn:parallelGateway id="FanX"/>`, pause("PT180M30S")("Soon"), end("End2"), ...further.map(pause("PT5H")), ...long.map(pause("PT20H"))],
    lines: [["Split", "UX", "End"], ["X", "FanX"], ["Split", "Soon", "End2"], ...further.map((id) => ["FanX", id, "End2"]), ...long.map((id) => ["Split", id, "End2"])] };
};
const pause = (length: string) => (id: string): string => `<bpmn:intermediateCatchEvent id="${id}">${timer(length)}</bpmn:intermediateCatchEvent>`;
const four = range(4).map((index) => `Four${String(index)}`);

test("of two missed dates at a gateway the earlier one decides, also where its step finds no place for what it opens", async (context) => {
  const { elements, lines } = crowd(52);
  const world = await onLateServer(context, await model(split, `<bpmn:eventBasedGateway id="Gate"/><bpmn:parallelGateway id="Fan"/>`, pause("PT1H")("Early"), pause("PT2H")("TooLate"), user("Wrong"), ...four.map(pause("PT5H")), ...elements,
    along(["Start", "Split", "Gate", "Early", "Fan"], ["Gate", "TooLate", "Wrong", "End"], ...four.map((id) => ["Fan", id, "End2"]), ...lines)));
  await world.outage(3 * 3_600_000);
  await world.pass(60_000);
  assert.deepEqual([world.waits("Wrong").length, ...four.map((id) => world.waits(id).length)], [0, 1, 1, 1, 1]);
  await world.replays();
});

test("a missed reminder goes before the deadline that ends its task, also where its step finds no place for what it opens", async (context) => {
  const { elements, lines } = crowd(52);
  const world = await onLateServer(context, await model(split, user("U"), boundary("Remind", "U", duration("PT1H")), boundary("Deadline", "U", duration("PT2H"), true), `<bpmn:parallelGateway id="Fan"/>`, user("Told"), user("Over"), ...four.slice(1).map(pause("PT5H")), ...elements,
    along(["Start", "Split", "U", "End"], ["Remind", "Fan", "Told", "End2"], ["Deadline", "Over", "End"], ...four.slice(1).map((id) => ["Fan", id, "End2"]), ...lines)));
  await world.outage(3 * 3_600_000);
  await world.pass(60_000);
  assert.deepEqual([world.waits("Told").length, world.waits("Over").length], [1, 1]);
  await world.replays();
});

for (const [what, length, missedMs, passedMs] of [["a Timer of seventy minutes, without an outage", "PT70M", 0, 100 * 60_000], ["a Timer of fifty seconds, after three hours", "PT50S", 3 * 3_600_000, 0]] as const) {
  test(`a person whose next step is a Timer is never refused beside a reminder each minute that leads to ${what}`, async (context) => {
    const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1M")), pause(length)("Wait"), end("End2"), xor("Again"), user("Q"), pause("PT5S")("After"),
      along(["Start", "Split", "U", "End"], ["Tick", "Wait", "End2"], ["Split", "Again", "Q", "After", "Again"])));
    await world.outage(missedMs);
    await world.pass(passedMs);
    const answers: (() => string | null)[] = [];
    for (let second = 0; second < 180; second += 1) {
      await world.pass(1_000);
      const [wait] = world.waits("Q");
      if (wait !== undefined) answers.push(world.command(`again ${String(second)}`, wait.id, { kind: "completeUserTask", values: [] }));
    }
    await world.pass(2_000);
    assert.deepEqual(new Set(answers.map((answer) => answer())), new Set(["committed"]));
    // The Timer behind each takes five to six and a quarter seconds.
    assert.ok(answers.length > 20, String(answers.length));
  });
}

for (const afterMs of [8_000, 20_000]) {
  test(`a person's next step through the element that missed dates lead through goes ${String(afterMs / 1_000)} s after the outage as at any time`, async (context) => {
    const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", `<bpmn:timeCycle>R100/PT0.2S</bpmn:timeCycle>`), xor("Join"), asyncBefore(plain("A")), `<bpmn:parallelGateway id="Both"/>`, pause("PT40S")("One"), pause("PT50S")("Two"), end("End2"), user("Q"),
      along(["Start", "Split", "U", "End"], ["Tick", "Join", "A", "Both", "One", "End2"], ["Both", "Two", "End2"], ["Split", "Q", "Join"])));
    await world.outage(22_000);
    await world.pass(afterMs);
    const ofDates = new Set(world.waits("A").map(({ id }) => id.activation));
    const answer = world.complete("Q");
    await world.until(() => answer() !== null);
    assert.equal(answer(), "committed");
    const own = world.waits("A").map(({ id }) => id.activation).filter((activation) => !ofDates.has(activation));
    await world.pass(aTurnMs);
    assert.deepEqual(world.waits("A").filter(({ id }) => own.includes(id.activation)), []);
    await world.replays();
  });
}

test("the next Run leaves the steps it finds open to Temporal, and each goes once", async (context) => {
  const ids = range(5).map((index) => `A${String(index)}`);
  const world = await onLateServer(context, await model(user("Q"), ...ids.map((id) => asyncBefore(plain(id))), user("V"), along(["Start", "Q", ...ids, "V", "End"])));
  await world.pass(5_000);
  world.rolls(true);
  world.complete("Q");
  await world.until(() => world.temporal.run("W")!.ordinal > 1);
  world.rolls(false);
  const tookMs = await world.until(() => world.waits("V").length === 1);
  assert.ok(tookMs > 4_000, String(tookMs));
  assert.deepEqual(world.judged.map(([id]) => id), ids);
  await world.replays();
});

test("dates and an input that lead through the same steps go through them side by side, and none goes twice or is left", async (context) => {
  const ids = ["A", "B", "C"];
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1M")), user("Q"), xor("Join"), ...ids.map((id) => asyncBefore(plain(id))), end("End2"),
    along(["Start", "Split", "U", "End"], ["Tick", "Join", ...ids, "End2"], ["Split", "Q", "Join"])));
  await world.outage(1_800_000);
  await world.pass(5_500);
  world.complete("Q");
  await world.until(() => caughtUp(world) && world.snapshot()!.view!.openWaits.length === 2, 120_000);
  assert.deepEqual(world.snapshot()!.holds, []);
  const count = (id: string): number => world.judged.filter(([judged]) => judged === id).length;
  assert.deepEqual(ids.map(count), ids.map(() => count("Tick") + 1));
  await world.replays();
});

test("a person's next step that would end the reminders of another task still waits for those due before it", async (context) => {
  const world = await onLateServer(context, await model(split, user("U"), boundary("Tick", "U", each("PT1S")), end("End2"), user("Q"), asyncBefore(plain("A")), `<bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent>`,
    along(["Start", "Split", "U", "End"], ["Tick", "End2"], ["Split", "Q", "A", "Stop"])));
  await world.outage(20_000);
  const answer = world.complete("Q");
  await world.until(() => world.temporal.run("W")!.status === "COMPLETED");
  assert.equal(answer(), "committed");
  const [dates, step] = [world.judged.filter(([id]) => id === "Tick").map(([, dateMs]) => dateMs), world.judged.find(([id]) => id === "A")!];
  assert.deepEqual(dates, dates.map((_, index) => dates[0]! + index * 1_000), "each date once");
  assert.ok(dates.at(-1)! <= step[1] && dates.at(-1)! >= step[1] - 1_000, `the last date ${String(dates.at(-1))}, the step's ${String(step[1])}`);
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
    assert.ok(rounds(world) <= most && rounds(world) >= most - 6, String(rounds(world)));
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
  assert.ok(rounds > 14 && rounds < 23, String(rounds));
  await world.replays();
});

test("a hundred instances one after another end one a second as the steps of a loop do", async (context) => {
  const world = await onLateServer(context, await model(user("Q"),
    service("M").replace("/>", `><bpmn:multiInstanceLoopCharacteristics isSequential="true" camunda:asyncAfter="true"><bpmn:loopCardinality>100</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:serviceTask>`),
    user("V"), along(["Start", "Q", "M", "V", "End"])));
  await world.pass(5_000);
  world.complete("Q");
  const tookMs = await world.until(() => world.waits("V").length === 1, 200_000);
  assert.ok(tookMs > 95_000 && tookMs < 100 * aTurnMs, String(tookMs));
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
  assert.ok(tookMs < 2_500, String(tookMs));
  assert.ok(round > 10, String(round));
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
