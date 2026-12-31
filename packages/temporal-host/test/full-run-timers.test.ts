/**
 * What the Timers of a Run do that has done nearly as much as one may while a service does not answer (`run-room.ts`): one
 * set before the first mark fires on its date, a later one waits for the next Run, and whatever ends the wait for the
 * service goes at once. The compiled Workflow and client run on the real kernel over the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import type { CommandResult, HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { EmitRequest } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import type { RunProcessArgs } from "../src/protocol.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { hosted, reached, resolutionOf, waitsAt } from "./fixtures/hosted-population.ts";
import { asyncBefore, failingJob, flows, service, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { chainCapacity } = await load("capacity") as { chainCapacity: { runWeightBytes: number; callerWeightBytes: number; populationWeightBytes: number } };

const durable = { scheduling: "durable", historyEventBudget: null } as unknown as HostConfig;
const boundary = (id: string, on: string, when: string, interrupts: boolean): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="${on}" cancelActivity="${String(interrupts)}"><bpmn:timerEventDefinition id="${id}D">${when}</bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
const each = (period: string): string => `<bpmn:timeCycle>R/${period}</bpmn:timeCycle>`;
const after = (duration: string): string => `<bpmn:timeDuration>${duration}</bpmn:timeDuration>`;
const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
const throwing = (id: string): string => `<bpmn:intermediateThrowEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="Z"/></bpmn:intermediateThrowEvent>`;
type Way = readonly [string, string];
/** The Service Task `S`, whose service answers only when a test says so, beside the User Task `U`, with `parts` and `ways` for each test's Timers. */
const beside = (parts: string, ...ways: readonly Way[]) => wireProgram("message", [], [service("S"), user("U"),
  '<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>', parts,
  flows(["Start", "Split"], ["Split", "S"], ["Split", "U"], ["U", "Join"], ["S", "Join"], ["Join", "End"], ...ways)].join(""), "Z");

/** From here on a Run that took anything is past its `first` mark, or past `both`. */
function full(which: "first" | "both"): void {
  chainCapacity.callerWeightBytes = 0;
  if (which === "both") chainCapacity.populationWeightBytes = 0;
}
/** Puts the marks back after the test, and lets a next Run have its room again. */
function marks(context: TestContext): { readonly back: () => void } {
  const { runWeightBytes, callerWeightBytes, populationWeightBytes } = chainCapacity;
  const back = (): void => { Object.assign(chainCapacity, { runWeightBytes, callerWeightBytes, populationWeightBytes }); };
  context.after(back);
  return { back };
}

/** The instance `I` of `program`, whose service has been asked; each Signal it throws is settled when `delivers` says so. */
async function open(program: JsonValue, delivers = true) {
  const asked: (() => void)[] = [];
  const thrown: number[] = [];
  let away = false;
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: {
      executeEffect: () => new Promise((resolve) => { asked.push(() => { resolve({ kind: "success", outputs: [] }); }); }),
      registerPopulation: async () => ({ kind: "current" }),
      offerEmit: async ({ reference: { revision } }: EmitRequest) => {
        thrown.push(revision);
        if (delivers) void temporal.as("the ingress", () => temporal.client().workflow.getHandle("W").signal("emitSettled", revision));
        return { kind: "accepted" };
      },
    },
    scheduler: { ...inOrder, pick: (moves) => {
      const free = moves.filter((move) => !away || move.actor !== "task W");
      return free.length === 0 ? inOrder.pick(moves) : moves.indexOf(free[inOrder.pick(free)]!);
    } },
  });
  temporal.begin("runProcess", { workflowId: "W", args: [{ kind: "start", program, config: durable, population: { population: "P", deploymentId: 1 },
    start: { kind: "start", commandId: "start", instanceId: "I", variables: [] } } as unknown as RunProcessArgs] }, null);
  const quiet = async (): Promise<void> => { await temporal.settle(undefined, { patient: false }); };
  const until = async (seconds: number): Promise<void> => {
    let over = false;
    temporal.after(begun + seconds * 1_000 - temporal.now, "the test", "the test waited", () => { over = true; });
    assert.ok(await temporal.settle(() => over, { limit: 20_000 }));
  };
  await quiet();
  assert.equal(asked.length, 1);
  const begun = temporal.now;
  const run = () => {
    const current = temporal.run("W")!;
    assert.equal(current.taskFailure, null, "no Workflow Task fails");
    return current;
  };
  const snapshot = (): HostSnapshot => JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as HostSnapshot;
  return {
    temporal, asked, thrown, run, snapshot, quiet,
    /** Lets time pass until `seconds` after the start. */
    until: async (seconds: number): Promise<void> => {
      await until(seconds);
      await quiet();
      run();
    },
    /** The same, and no Worker runs the instance meanwhile. */
    awayUntil: async (seconds: number): Promise<void> => {
      away = true;
      await until(seconds);
      away = false;
      await quiet();
    },
    /** The service of `S` answers, which ends the full Run, and the next one has the marks that `back` puts back. */
    goesOn: async (back: () => void): Promise<void> => {
      asked[0]!();
      assert.ok(await temporal.settle(() => temporal.run("W")!.ordinal === 2, { limit: 2_000 }));
      back();
      await quiet();
    },
    send: async (stimulus: Readonly<Record<string, unknown>>): Promise<CommandResult | Error | null> => {
      let answered: CommandResult | Error | null = null;
      void temporal.as("a client", () => new ProcessClient(temporal.client(), "q").command("W", { commandId: "sent", ...stimulus } as JsonValue, JSON.stringify(stimulus)))
        .then((result) => { answered = result; }, (error: unknown) => { answered = error as Error; });
      await quiet();
      return answered;
    },
    waits: (elementId: string): boolean => snapshot().view!.openWaits.some(({ id }) => id.elementId === elementId),
    /** How many instances of the User Task `elementId` are open. */
    tasks: (elementId: string): number => snapshot().view!.openWaits.filter(({ id }) => id.elementId === elementId).length,
    /** The seconds after the start at which the Timer `elementId` is due next. */
    due: (elementId: string): number => Math.round((firesAt(snapshot().view!.openWaits.find(({ id }) => id.elementId === elementId)) ?? assert.fail(`no ${elementId}`)) / 1_000 - begun / 1_000),
  };
}
const completing = (elementId: string) => ({ kind: "command", occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });

test("a repeating Timer beside a silent service stops at the weight's first mark, and the next Run makes up for each date", async (context) => {
  const { back } = marks(context);
  chainCapacity.callerWeightBytes = 50 * 1_024;
  const { until, due, run, goesOn, waits, tasks } = await open(await beside([boundary("Tick", "U", each("PT10S"), false), user("Reminded")].join(""), ["Tick", "Reminded"], ["Reminded", "End"]));
  await until(300);
  const stoodAt = due("Tick");
  assert.ok(stoodAt > 20 && stoodAt < 250, `it stands at ${String(stoodAt)} seconds`);
  await until(400);
  assert.deepEqual([due("Tick"), run().ordinal, waits("U")], [stoodAt, 1, true]);
  await goesOn(back);
  await until(401);
  assert.equal(run().ordinal, 2);
  assert.deepEqual([due("Tick"), tasks("Reminded")], [410, 40], "each date came once");
});

test("a Timer set before the first mark fires on its date, and from the second mark on it waits for the next Run", async (context) => {
  for (const which of ["first", "both"] as const) {
    const { back } = marks(context);
    const { until, waits, goesOn, run } = await open(await beside([boundary("Once", "U", after("PT60S"), false), user("Reminded")].join(""), ["Once", "Reminded"], ["Reminded", "End"]));
    await until(10);
    full(which);
    await until(100);
    assert.equal(waits("Reminded"), which === "first");
    await goesOn(back);
    await until(101);
    assert.deepEqual([waits("Reminded"), waits("Once"), run().ordinal], [true, false, 2]);
  }
});

test("a deadline that withdraws the silent service goes on its date, before the reminders that wait for the full Run", async (context) => {
  for (const which of ["first", "both"] as const) {
    const { back } = marks(context);
    const { until, waits, due, run } = await open(await beside([boundary("Tick", "S", each("PT1S"), false), end("End2"), boundary("Deadline", "S", after("PT30S"), true), user("Late")].join(""),
      ["Tick", "End2"], ["Deadline", "Late"], ["Late", "Join"]));
    await until(5);
    full(which);
    await until(20);
    assert.ok(due("Tick") < 8, `the reminder waits, due at ${String(due("Tick"))} seconds`);
    await until(29);
    assert.equal(waits("Late"), false);
    await until(31);
    back();
    assert.deepEqual([waits("Late"), waits("S"), run().ordinal], [true, false, 2]);
  }
});

const terminating = '<bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition id="StopD"/></bpmn:endEvent>';
/** The task `W`, which `Begin` opens after 5 seconds beside the silent service, with `deadlines` that interrupt it. */
const handedOver = (parts: string, deadlines: readonly (readonly [id: string, seconds: number, leadsTo: string])[], ...ways: readonly Way[]) =>
  beside([boundary("Begin", "U", after("PT5S"), false), user("W"), user("Colleague"), terminating, parts, ...deadlines.map(([id, seconds]) => boundary(id, "W", after(`PT${String(seconds)}S`), true))].join(""),
    ["Begin", "W"], ["W", "End"], ["Colleague", "End"], ...deadlines.map(([id, , leadsTo]): Way => [id, leadsTo]), ...ways);
const arm = (id: string, seconds: number): string => `<bpmn:intermediateCatchEvent id="${id}"><bpmn:timerEventDefinition id="${id}D">${after(`PT${String(seconds)}S`)}</bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>`;
/** Past the first mark before `Begin` sets the Timers of these tests, or past both once they are set. */
const passing = [["first", 1], ["both", 10]] as const;

test("a deadline that would end the full Run does not overtake an earlier one that takes it away, on a task or at an Event-Based Gateway", async (context) => {
  const atGateway = beside([boundary("Begin", "U", after("PT5S"), false), '<bpmn:eventBasedGateway id="W"/>', arm("HandOver", 20), arm("Cancel", 30), user("Colleague"), terminating].join(""),
    ["Begin", "W"], ["W", "HandOver"], ["W", "Cancel"], ["HandOver", "Colleague"], ["Cancel", "Stop"], ["Colleague", "End"]);
  const onTask = handedOver("", [["HandOver", 20, "Colleague"], ["Cancel", 30, "Stop"]]);
  const three = handedOver("", [["HandOver", 20, "Colleague"], ["Again", 25, "Colleague"], ["Cancel", 30, "Stop"]]);
  for (const program of [onTask, atGateway, three]) for (const [which, at] of passing) {
    const { back } = marks(context);
    const { until, run, snapshot, goesOn, waits, tasks } = await open(await program);
    await until(at);
    full(which);
    await until(40);
    assert.deepEqual([run().closed, run().ordinal, waits("Colleague")], [null, 1, false]);
    const told = snapshot().waitingSteps!.steps.map((step) => [step.occurrence.elementId, step.cause, "follows" in step ? step.follows.elementId : null]);
    assert.deepEqual([told[0], told.at(-1)], [["HandOver", "calls", null], ["Cancel", "earlierDates", "HandOver"]]);
    await goesOn(back);
    await until(41);
    assert.deepEqual([run().closed, tasks("Colleague"), waits("Cancel")], [null, 1, false], "the colleague has the task");
    back();
  }
});

test("a deadline that an earlier one takes away does not hold up the one at the silent service, which it alone would take away", async (context) => {
  for (const [which, at] of passing) {
    const { back } = marks(context);
    const { until, run, waits } = await open(await handedOver(`${boundary("Deadline", "S", after("PT45S"), true)}${user("Late")}`,
      [["HandOver", 20, "Colleague"], ["Cancel", 30, "Stop"]], ["Deadline", "Late"], ["Late", "Join"]));
    await until(at);
    full(which);
    await until(44);
    assert.deepEqual([run().closed, waits("S"), waits("Late")], [null, true, false]);
    await until(46);
    back();
    await until(47);
    assert.deepEqual([run().closed, waits("S"), waits("Late"), waits("Colleague")], [null, false, true, true]);
  }
});

test("a Timer set before the first mark does not pass one set later and due before it that ends the Sub-Process of both", async (context) => {
  const { back } = marks(context);
  const { until, waits, goesOn } = await open(await beside([`<bpmn:subProcess id="Around"><bpmn:startEvent id="PStart"/><bpmn:parallelGateway id="PSplit"/>`, user("V"), arm("Soon", 5), user("W"), user("Boss"), end("PEnd"),
    boundary("Out", "W", after("PT20S"), true), boundary("Early", "V", after("PT40S"), true), '<bpmn:endEvent id="PStop"><bpmn:terminateEventDefinition id="PStopD"/></bpmn:endEvent>',
    flows(["PStart", "PSplit"], ["PSplit", "V"], ["PSplit", "Soon"], ["Soon", "W"], ["W", "PEnd"], ["V", "PEnd"], ["Out", "PStop"], ["Early", "Boss"], ["Boss", "PEnd"]).replaceAll('id="F', 'id="PF'), "</bpmn:subProcess>", user("Colleague")].join(""),
    ["Split", "Around"], ["Around", "Colleague"], ["Colleague", "End"]));
  await until(1);
  full("first");
  await until(45);
  assert.deepEqual([waits("W"), waits("V"), waits("Boss")], [true, true, false]);
  await goesOn(back);
  await until(46);
  assert.deepEqual([waits("V"), waits("Boss"), waits("Colleague")], [false, false, true]);
});

test("of two deadlines at the same instant a full Run goes the way that a Run with room goes, after an outage too", async (context) => {
  for (const order of [["HandOver", "Cancel"], ["Cancel", "HandOver"]]) for (const away of [false, true]) {
    const ways: string[] = [];
    for (const which of [null, "both"] as const) {
      const { back } = marks(context);
      const { until, awayUntil, run, goesOn, waits } = await open(await handedOver("", order.map((id) => [id, 20, id === "Cancel" ? "Stop" : "Colleague"] as const)));
      await until(10);
      if (which !== null) full(which);
      await (away ? awayUntil : until)(40);
      if (which !== null && run().closed === null) await goesOn(back);
      if (run().closed === null) await until(41);
      ways.push(run().closed !== null ? "ended" : waits("Colleague") ? "handed over" : "neither");
      back();
    }
    assert.equal(ways[1], ways[0], `${order.join(" before ")}${away ? " after an outage" : ""}`);
    assert.notEqual(ways[0], "neither");
  }
});

test("a deadline that leads back to its task fires no step in a full Run, however often the one after it comes", async (context) => {
  marks(context);
  const { until, due, run } = await open(await handedOver("", [["HandOver", 20, "W"], ["Cancel", 21, "Stop"]]));
  await until(10);
  full("both");
  await until(300);
  assert.deepEqual([run().closed, due("HandOver"), due("Cancel")], [null, 25, 26]);
});

test("a deadline that withdraws the silent service of a full Run waits neither for Signals nor for the dates before it", async (context) => {
  marks(context);
  const { until, awayUntil, waits, thrown, due } = await open(await beside([boundary("Tick", "S", each("PT1S"), false), throwing("Throw"), end("End2"), boundary("Deadline", "S", after("PT30S"), true),
    throwing("Tell"), user("Late")].join(""), ["Tick", "Throw"], ["Throw", "End2"], ["Deadline", "Tell"], ["Tell", "Late"], ["Late", "Join"]), false);
  await awayUntil(10);
  assert.equal(thrown.length, 1, "a Signal that nobody delivers");
  assert.equal(due("Tick"), 2, "the next missed date waits for it");
  full("first");
  await until(29);
  assert.deepEqual([due("Tick"), waits("Late")], [2, false]);
  await until(31);
  assert.equal(waits("Late"), true);
});

test("what waits for the service of a full Run is told with that service, a service step too, which waits for no free slot", async (context) => {
  const { back } = marks(context);
  const { until, snapshot, send, goesOn, asked, temporal } = await open(await beside([boundary("Tick", "U", each("PT10S"), false), end("End2"), user("V"), service("T")].join(""),
    ["Tick", "End2"], ["Split", "V"], ["V", "T"], ["T", "Join"]));
  await until(1);
  assert.equal("waitingSteps" in snapshot(), false);
  const begun = temporal.now - 1_000;
  await until(3);
  // The Run has to go on in the next one, and is not full yet.
  chainCapacity.runWeightBytes = 0;
  assert.equal((await send(completing("V")) as CommandResult).outcome, "committed");
  await until(5);
  full("first");
  await until(35);
  const { waitingSteps, slots, lookAgainAtMs } = snapshot();
  const occurrence = (elementId: string) => ({ processInstanceId: "I", elementId, activation: 1 });
  assert.deepEqual(waitingSteps?.steps.map(({ occurrence: { elementId }, dueMs, cause }) => [elementId, Math.round((dueMs - begun) / 1_000), cause]), [["T", 3, "calls"], ["Tick", 20, "calls"]]);
  assert.deepEqual([waitingSteps?.awaitedCalls, waitingSteps?.moreSteps, waitingSteps?.moreAwaitedCalls], [[occurrence("S")], 0, 0]);
  assert.deepEqual([slots, lookAgainAtMs, asked.length], [{ waiting: 0, givenBack: [] }, undefined, 1]);
  await goesOn(back);
  assert.deepEqual(["waitingSteps" in snapshot(), asked.length], [false, 2], "the next Run asks the service of `T`");
});

test("a Timer, a job and a job that failed once are told with the very date that the state of the same moment gives them", async (context) => {
  marks(context);
  const { until, send, snapshot, temporal } = await open(await beside([boundary("Once", "U", after("PT20.007S"), false), end("End2"), user("V"), asyncBefore(user("Automatic")), failingJob("R3/PT30S")].join(""),
    ["Once", "End2"], ["Split", "V"], ["V", "Automatic"], ["Automatic", "End2"], ["Split", "Check"]));
  await until(2);
  // Callers are still taken, so the job that `V` leads to opens in a Run whose Timers wait.
  chainCapacity.populationWeightBytes = 0;
  assert.equal((await send(completing("V")) as CommandResult).outcome, "committed");
  await until(40);
  const state = JSON.parse((temporal.peek("W", "observation", 0) as { readonly text: string }).text) as {
    readonly openWaits: readonly { readonly id: { readonly elementId: string }; readonly detail: Readonly<Record<string, unknown>> }[] };
  const dates = state.openWaits.flatMap(({ id: { elementId }, detail }) =>
    detail["kind"] === "timer" ? [[elementId, detail["deadlineMs"]]] : detail["kind"] === "job" ? [[elementId, detail["dueMs"]]] : []);
  assert.deepEqual(dates.map(([elementId]) => elementId).sort(), ["Automatic", "Check", "Once"]);
  assert.deepEqual(snapshot().waitingSteps?.steps.map(({ occurrence: { elementId }, dueMs }) => [elementId, dueMs]).sort(), dates.sort());
});

test("a missed date that waits for Signals is told so, and a deadline behind it with the date that it follows", async () => {
  const { awayUntil, until, snapshot } = await open(await beside([boundary("Tick", "U", each("PT1S"), false), throwing("Throw"), end("End2"), boundary("Deadline", "U", after("PT30S"), true)].join(""),
    ["Tick", "Throw"], ["Throw", "End2"], ["Deadline", "Join"]), false);
  await awayUntil(10);
  await until(11);
  const { waitingSteps, lookAgainAtMs } = snapshot();
  const [first] = waitingSteps!.steps;
  assert.deepEqual([first.occurrence.elementId, first.cause, waitingSteps!.steps.length, lookAgainAtMs], ["Tick", "earlierSignals", 1, first.dueMs + 60_000]);
  await until(31);
  assert.deepEqual(snapshot().waitingSteps?.steps.map(({ occurrence: { elementId }, ...step }) => [elementId, step.cause, "follows" in step ? step.follows.elementId : null]),
    [["Tick", "earlierSignals", null], ["Deadline", "earlierDates", "Tick"]]);
});

test("the kernel judges a Timer that waits for the next Run once, whatever else the instance does", async (context) => {
  marks(context);
  const { until, waits, send } = await open(await beside([boundary("Tick", "U", each("PT1S"), false), end("End2"), boundary("Once", "S", after("PT60S"), false), user("Reminded")].join(""),
    ["Tick", "End2"], ["Once", "Reminded"], ["Reminded", "End"]));
  await until(3);
  full("first");
  const port = kernelPort as unknown as { timerInput: (timer: { readonly elementId: string }, ...rest: never[]) => unknown };
  const { timerInput } = port;
  context.after(() => { port.timerInput = timerInput; });
  const judged: string[] = [];
  port.timerInput = (timer, ...rest) => {
    judged.push(timer.elementId);
    return timerInput(timer, ...rest);
  };
  await until(50);
  // The one set before the mark, then the next date, which waits.
  assert.deepEqual(judged, ["Tick", "Tick"]);
  await until(61);
  assert.ok(waits("Reminded"));
  assert.ok(await send(completing("U")) instanceof NotTakenError);
  await until(90);
  assert.deepEqual(judged, ["Tick", "Tick", "Once"]);
});

test("an automatic step waits as a Timer does", async (context) => {
  const { back } = marks(context);
  const { until, waits, due, goesOn, snapshot } = await open(await beside([boundary("Once", "U", after("PT10S"), false), asyncBefore(user("Automatic"))].join(""), ["Once", "Automatic"], ["Automatic", "End"]));
  full("first");
  await until(20);
  assert.deepEqual([waits("Once"), due("Automatic")], [false, 10], "the Timer was set before the mark, its step's job after it");
  await goesOn(back);
  await until(21);
  assert.equal(firesAt(snapshot().view!.openWaits.find(({ id }) => id.elementId === "Automatic")), undefined, "the job ran, and the task is open");
});

test("past the first mark by weight a caller is refused what does not end the wait for the service, and past the second a cancellation is still taken", async (context) => {
  marks(context);
  const { until, send, run } = await open(await beside(""));
  await until(1);
  full("first");
  const refused = await send(completing("U"));
  assert.ok(refused instanceof NotTakenError);
  assert.deepEqual([refused.code, refused.waitsForService], ["host.capacity.history", true]);
  full("both");
  const cancelled = await send({ kind: "cancelInstance", processInstanceId: "I", externallyTerminated: true });
  assert.equal((cancelled as CommandResult).outcome, "committed");
  assert.notEqual(run().closed, null);
});

test("past the second mark by weight a Message is refused, but for one that withdraws the silent service", async (context) => {
  marks(context);
  const catching = (element: string, id: string, attached: string, name: string): string =>
    `<bpmn:${element} id="${id}"${attached}><bpmn:messageEventDefinition id="${id}D" messageRef="${name}"/></bpmn:${element}>`;
  const { temporal, publish, answer } = await hosted(await wireProgram("message", ["Other", "Cancel"], [service("S"), user("Late"), catching("boundaryEvent", "Out", ' attachedToRef="S"', "Cancel"),
    '<bpmn:parallelGateway id="Split"/>', catching("intermediateCatchEvent", "Beside", "", "Other"), catching("intermediateCatchEvent", "Again", "", "Other"),
    flows(["Start", "Split"], ["Split", "S"], ["Split", "Beside"], ["Beside", "Again"], ["Again", "End"], ["S", "End"], ["Out", "Late"], ["Late", "End"])].join(""), null, { key: "Weighing" }), { config: durable });
  full("first");
  assert.deepEqual(reached(await answer(publish("first", "Other"))), ["committed", "R", undefined]);
  full("both");
  const { kind, code } = resolutionOf(await answer(publish("second", "Other"))) as unknown as { readonly kind: string; readonly code: string };
  assert.deepEqual([kind, code], ["failed", "host.capacity.history"]);
  assert.deepEqual(reached(await answer(publish("out", "Cancel"))), ["committed", "R", undefined]);
  assert.ok(waitsAt(temporal, "R", "Late"));
});
