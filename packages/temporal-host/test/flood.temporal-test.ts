/**
 * Reads on the pinned server what `due-steps.test.ts` shows on the stand-in: that dates missed wait for a place for what they open instead
 * of being held, with real Timers of 10 and 20 s behind them, also across a second Worker that rebuilds the Run while they wait.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, inputUpdateId, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";

import type { JsonValue } from "../src/port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { hasUserTask, servedBy, until } from "./fixtures/live-instance.ts";
import { asyncBefore, flows, model, timer, user } from "./fixtures/service-tasks.ts";

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "flood", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const pause = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const range = (count: number): readonly string[] => Array.from({ length: count }, (_, index) => String(index));
const step = (id: string): string => asyncBefore(`<bpmn:manualTask id="${id}"/>`);
const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
const reminds = (id: string, cycle: string): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition id="${id}D"><bpmn:timeCycle>${cycle}</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
const along = (...lines: readonly (readonly string[])[]): string => flows(...lines.flatMap((line) => line.slice(1).map((to, index) => [line[index]!, to] as const)));
const atMs = ({ eventTime }: RunHistoryEvent): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1_000_000;

function instanceOf(queue: string) {
  const client = new ProcessClient(environment.client, queue);
  const id = `flood-${randomUUID()}`;
  const view = (): Promise<HostSnapshot> => client.hostView(id);
  return {
    id, view,
    start: async (program: JsonValue, variables: readonly JsonValue[] = []): Promise<void> => {
      assert.equal((await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start: { kind: "start", commandId: "start", instanceId, variables } })).outcome, "committed");
    },
    complete: async (elementId: string, values: readonly JsonValue[] = []): Promise<void> => {
      const command = completeTask(`complete-${elementId}`, elementId, 1, values);
      assert.equal((await client.command(id, command, inputUpdateId("command", command))).outcome, "committed");
    },
    length: async (): Promise<number> => (await environment.client.workflow.getHandle(id).describe()).historyLength,
    events: async (): Promise<readonly RunHistoryEvent[]> => (await chainHistories(environment.client, id)).toReversed().flatMap(({ events }) => events),
  };
}
type Instance = ReturnType<typeof instanceOf>;

/** Reads the instance until `done`: how long that took and the most waits it had open meanwhile. */
async function watched({ view }: Instance, done: (shot: HostSnapshot) => boolean, withinMs: number): Promise<readonly [tookMs: number, most: number, held: number]> {
  const from = Date.now();
  let most = 0;
  let held = 0;
  await until("the end of the dates missed", async () => {
    const shot = await view();
    most = Math.max(most, shot.view?.openWaits.length ?? 0);
    held = Math.max(held, shot.holds.length);
    return shot;
  }, (shot) => held > 0 || done(shot), withinMs);
  return [Date.now() - from, most, held];
}
const say = (context: TestContext, what: string): void => { context.diagnostic(`READING ${what}`); };

const pauses = (id: string, seconds: number): string => `<bpmn:intermediateCatchEvent id="${id}">${timer(`PT${String(seconds)}S`)}</bpmn:intermediateCatchEvent>`;
const ranOut = async ({ events }: Instance): Promise<number> => (await events()).filter((event) => event.workflowTaskTimedOutEventAttributes != null).length;

/** Reminders, the dates of each and the seconds between them, the seconds of the Timer behind each date or none for an automatic step, and the outage. */
const rows = [[1, 180, 0.1, 10, 40], [4, 45, 0.5, 20, 45], [40, 6, 2, null, 20], [60, 2, 2, null, 20]] as const;
for (const [count, dates, every, seconds, outageS] of rows) {
  test(`${String(count)} reminders with ${String(dates)} missed dates each and ${seconds === null ? "a step" : `a Timer of ${String(seconds)} s`} behind them`, { timeout: 175_000 }, async (context) => {
    const queue = `flood-${randomUUID()}`;
    const one = instanceOf(queue);
    const ticks = range(count);
    const program = await model(user("U"), end("End2"), ...ticks.flatMap((n) => [reminds(`Tick${n}`, `R${String(dates)}/PT${String(every)}S`), seconds === null ? step(`Then${n}`) : pauses(`Then${n}`, seconds)]),
      along(["Start", "U", "End"], ...ticks.map((n) => [`Tick${n}`, `Then${n}`, "End2"])));
    await servedBy(environment.nativeConnection, queue, [], () => one.start(program));
    await pause(outageS * 1_000);
    const began = Date.now();
    let told = "";
    await servedBy(environment.nativeConnection, queue, [], async () => {
      await one.view();
      await pause(7_000);
      const { waitingSteps, view } = await one.view();
      told = `${String(waitingSteps?.steps.length ?? 0)} told as waiting, the first ${waitingSteps?.steps[0].cause ?? "none"}, ${String(view!.openWaits.length)} waits open`;
    });
    say(context, `${String(count)} reminders x ${String(dates)}: after 7 s ${told}; now another Worker`);
    await servedBy(environment.nativeConnection, queue, [], async () => {
      const [, most, held] = await watched(one, ({ view }) => view?.openWaits.length === 1, 120_000);
      const fired = (await one.events()).filter((event) => event.workflowTaskCompletedEventAttributes != null).length;
      say(context, `${String(count)} reminders x ${String(dates)}: made up for ${String(Date.now() - began)} ms after the outage, the change of Workers among them, at most ${String(most)} open waits, ${String(held)} held, ${String(fired)} Tasks, ${String(await ranOut(one))} ran out`);
      assert.equal(held, 0);
    });
  });
}

test("a person beside dates that wait for a place behind Timers of 20 s has the next task", { timeout: 175_000 }, async (context) => {
  const queue = `flood-${randomUUID()}`;
  const one = instanceOf(queue);
  const program = await model(`<bpmn:parallelGateway id="Split"/>`, user("U"), reminds("Tick", "R180/PT0.1S"), pauses("Then", 20), end("End2"), user("Q"), step("A"), step("B"), user("V"), end("End3"),
    along(["Start", "Split", "U", "End"], ["Tick", "Then", "End2"], ["Split", "Q", "A", "B", "V", "End3"]));
  await servedBy(environment.nativeConnection, queue, [], () => one.start(program));
  await pause(45_000);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await one.view();
    const began = Date.now();
    await pause(10_000);
    const waits = (await one.view()).view!.openWaits.length;
    const from = Date.now();
    await one.complete("Q");
    const answeredMs = Date.now() - from;
    await until("V", one.view, hasUserTask("V"), 60_000);
    say(context, `a person beside ${String(waits)} open waits: answered after ${String(answeredMs)} ms, two steps later after ${String(Date.now() - from)} ms`);
    const [, most, held] = await watched(one, ({ view }) => view?.openWaits.length === 2, 110_000);
    say(context, `180 dates through 20 s: made up for after ${String(Date.now() - began)} ms, at most ${String(most)} open waits, ${String(held)} held, ${String(await ranOut(one))} Tasks ran out`);
    assert.equal(held, 0);
  });
});

test("a person's row of ten steps goes beside thirty reminders that each lead through a step", { timeout: 170_000 }, async (context) => {
  const queue = `flood-${randomUUID()}`;
  const one = instanceOf(queue);
  const [ticks, row] = [range(30), range(10).map((n) => `A${n}`)];
  const program = await model(`<bpmn:parallelGateway id="Split"/>`, user("U"), ...ticks.map((n) => reminds(`Tick${n}`, "R20/PT1S") + step(`Then${n}`)), end("End2"), user("Q"), ...row.map(step), user("V"), end("End3"),
    along(["Start", "Split", "U", "End"], ...ticks.map((n) => [`Tick${n}`, `Then${n}`, "End2"]), ["Split", "Q", ...row, "V", "End3"]));
  await servedBy(environment.nativeConnection, queue, [], () => one.start(program));
  await pause(21_000);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await one.view();
    await pause(3_000);
    const from = Date.now();
    await one.complete("Q");
    const answeredMs = Date.now() - from;
    await until("V", one.view, hasUserTask("V"), 60_000);
    say(context, `a person beside thirty reminders with a step each: answered after ${String(answeredMs)} ms, ten steps later after ${String(Date.now() - from)} ms, ${String((await one.view()).view!.openWaits.length)} waits open then`);
    const [tookMs, most, held] = await watched(one, ({ view }) => view?.openWaits.length === 2, 130_000);
    say(context, `the reminders: made up for ${String(tookMs)} ms later, at most ${String(most)} open waits, ${String(held)} held`);
    assert.equal(held, 0);
  });
});
