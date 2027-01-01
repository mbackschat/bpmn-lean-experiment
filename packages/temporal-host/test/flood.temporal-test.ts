/**
 * Reads on the pinned server what `due-steps.test.ts` shows on the stand-in: a reminder that leads through two automatic steps after an
 * outage, and a person's row of ten steps beside thirty such reminders; and how a Run of 3,000 Events is rebuilt beside others' missed dates.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, inputUpdateId, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import type { JsonValue } from "../src/port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { hasUserTask, probe, servedBy, until } from "./fixtures/live-instance.ts";
import { manyDates } from "./fixtures/missed-dates.ts";
import { asyncBefore, flows, model, service, user } from "./fixtures/service-tasks.ts";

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

test("a reminder that leads through two automatic steps makes up for 180 dates, and none is held", { timeout: 170_000 }, async (context) => {
  const queue = `flood-${randomUUID()}`;
  const one = instanceOf(queue);
  const program = await model(user("U"), reminds("Tick", "R180/PT0.1S"), step("A"), step("B"), end("End2"), along(["Start", "U", "End"], ["Tick", "A", "B", "End2"]));
  await servedBy(environment.nativeConnection, queue, [], () => one.start(program));
  await pause(20_000);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    const [tookMs, most, held] = await watched(one, ({ view }) => view?.openWaits.length === 1, 120_000);
    say(context, `180 dates through two steps: made up for after ${String(tookMs)} ms, at most ${String(most)} open waits, ${String(held)} held`);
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

test("a Run of 3,000 Events is rebuilt beside ten instances that make up for missed dates", { timeout: 170_000 }, async (context) => {
  const queue = `flood-${randomUUID()}`;
  const loops = range(8);
  const quiet = (value: boolean): readonly JsonValue[] => [{ name: "quiet", value: { kind: "boolean", value } }];
  const effects = [{ ...probe, handler: async () => ({ kind: EffectResultKind.Success as const, outputs: [] }) }];
  const program = await model(`<bpmn:parallelGateway id="Split"/>`, user("Stop"), user("Rest"), end("Rested"),
    ...loops.map((n) => `<bpmn:exclusiveGateway id="Again${n}" default="On${n}"/>${service(`Asks${n}`)}<bpmn:sequenceFlow id="On${n}" sourceRef="Again${n}" targetRef="Asks${n}"/>
      <bpmn:sequenceFlow id="Off${n}" sourceRef="Again${n}" targetRef="Rest"><bpmn:conditionExpression>\${quiet}</bpmn:conditionExpression></bpmn:sequenceFlow>`),
    flows(["Start", "Split"], ["Split", "Stop"], ["Stop", "End"], ["Rest", "Rested"], ...loops.flatMap((n) => [["Split", `Again${n}`], [`Asks${n}`, `Again${n}`]] as const)));
  const [long, others] = [instanceOf(queue), range(10).map(() => instanceOf(queue))];
  const dates = await manyDates(6);
  const grownMs = Date.now();
  await servedBy(environment.nativeConnection, queue, effects, async () => {
    await long.start(program, quiet(false));
    await until("3,000 Events", long.length, (length) => length >= 3_000, 90_000);
    await long.complete("Stop", quiet(true));
    await until("rest", long.view, ({ view }) => view?.openWaits.length === loops.length, 20_000);
    await Promise.all(others.map((one) => one.start(dates)));
  }, 8);
  say(context, `grown to ${String(await long.length())} Events, ${String((await chainHistories(environment.client, long.id)).length)} Runs, after ${String(Date.now() - grownMs)} ms`);
  await pause(12_000);
  const began = Date.now();
  await servedBy(environment.nativeConnection, queue, effects, async () => {
    await Promise.all([
      environment.client.workflow.getHandle(long.id).signal("wake"),
      ...others.map(({ view }) => until("the end of the dates missed", view, (shot) => shot.view?.openWaits.every(({ id }) => !id.elementId.startsWith("Often")) === true, 90_000)),
    ]);
    say(context, `the dates of the others were made up for after ${String(Date.now() - began)} ms`);
    await until("an answer of the long one", long.events, (events) => events.some((event) => event.workflowTaskCompletedEventAttributes != null && atMs(event) > began), 60_000);
  });
  const since = (await long.events()).filter((event) => atMs(event) > began);
  const [started, completed] = [since.find((event) => event.workflowTaskStartedEventAttributes != null), since.find((event) => event.workflowTaskCompletedEventAttributes != null)];
  const ranOut = [long, ...others].map(async ({ events }) => (await events()).filter((event) => event.workflowTaskTimedOutEventAttributes != null && atMs(event) > began + 1_000).length);
  say(context, `the long one's Task, with its line and its rebuild, took ${String(Math.round(atMs(completed!) - atMs(started!)))} ms, begun ${String(Math.round(atMs(started!) - began))} ms after the Worker; ${(await Promise.all(ranOut)).join(", ")} Tasks ran out`);
});
