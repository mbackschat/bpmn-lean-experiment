/** Reads on the pinned server how long ordinary parallel work behind a person's completion takes, and how long its Workflow Tasks are, also where a hundred instances get theirs at once. */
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
import * as models from "./fixtures/flood-models.ts";
import { probe, servedBy, until } from "./fixtures/live-instance.ts";

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "flood", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const pause = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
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
const say = (context: TestContext, what: string): void => { context.diagnostic(`READING ${what}`); };
/** The longest Workflow Task, from its start to its completion, how many there were, how many a Worker took too long for (timeout type 1, START_TO_CLOSE), and how many no Worker took (type 2, as in the queue of one that has left). */
function tasksOf(events: readonly RunHistoryEvent[]): readonly [longestMs: number, tasks: number, tooLong: number, untaken: number] {
  let longest = 0, tasks = 0, tooLong = 0, untaken = 0, startedMs = 0;
  for (const event of events) {
    if (event.workflowTaskStartedEventAttributes != null) startedMs = atMs(event);
    if (event.workflowTaskTimedOutEventAttributes != null) { if (Number(event.workflowTaskTimedOutEventAttributes.timeoutType) === 1) tooLong += 1; else untaken += 1; }
    if (event.workflowTaskCompletedEventAttributes != null) { tasks += 1; longest = Math.max(longest, atMs(event) - startedMs); }
  }
  return [Math.round(longest), tasks, tooLong, untaken];
}
const mostOf = (all: readonly (readonly [number, number, number, number])[]): string =>
  `longest Task ${String(Math.max(...all.map(([ms]) => ms)))} ms of ${String(all.reduce((sum, [, tasks]) => sum + tasks, 0))}, ${String(all.reduce((sum, [, , tooLong]) => sum + tooLong, 0))} took too long, ${String(all.reduce((sum, [, , , untaken]) => sum + untaken, 0))} taken by no Worker`;

const effects = [{ ...probe, handler: async () => { await pause(2_000); return { kind: EffectResultKind.Success as const, outputs: [] }; } }];
const atEnd = ({ view }: HostSnapshot): number => view?.openWaits.filter(({ id }) => id.elementId.startsWith("V")).length ?? 0;

for (const [what, program] of Object.entries(models.wide)) {
  test(what, { timeout: 120_000 }, async (context) => {
    const queue = `wide-${randomUUID()}`;
    const one = instanceOf(queue);
    const count = what.startsWith("60") ? 60 : 30;
    const wire = await program();
    await servedBy(environment.nativeConnection, queue, effects, async () => {
      await one.start(wire);
      const from = Date.now();
      await one.complete("Q");
      const answeredMs = Date.now() - from;
      await until("the end of the parallel work", one.view, (shot) => atEnd(shot) === count, 60_000);
      const tookMs = Date.now() - from;
      say(context, `${what}: answered after ${String(answeredMs)} ms, all there after ${String(tookMs)} ms, ${mostOf([tasksOf(await one.events())])}`);
    }, 40);
  });
}

for (const [what, count] of [["60 tasks with a step before each", 60], ["30 tokens with five steps each", 30]] as const) {
  test(`a hundred instances at once of ${what}`, { timeout: 178_000 }, async (context) => {
    const queue = `wide-${randomUUID()}`;
    const all = Array.from({ length: 100 }, () => instanceOf(queue));
    const wire = await models.wide[what]();
    await servedBy(environment.nativeConnection, queue, [], async () => {
      for (let index = 0; index < all.length; index += 10) await Promise.all(all.slice(index, index + 10).map((one) => one.start(wire)));
      const from = Date.now();
      const answered = await Promise.all(all.map(async (one) => { await one.complete("Q"); return Date.now() - from; }));
      await until("the end of all", async () => await Promise.all(all.map((one) => one.view())), (shots) => shots.every((shot) => atEnd(shot) === count), 120_000);
      const tookMs = Date.now() - from;
      const tasks = (await Promise.all(all.map((one) => one.events()))).map(tasksOf);
      say(context, `100 instances at once of ${what}: the last answered after ${String(Math.max(...answered))} ms, all there after ${String(tookMs)} ms, ${mostOf(tasks)}`);
    });
  });
}
