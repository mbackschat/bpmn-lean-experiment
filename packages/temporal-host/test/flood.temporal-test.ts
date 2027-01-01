/** Reads on the pinned server that a deadline comes on its date while the reminders of its task find no place, and that a person's step waits for none. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, inputUpdateId, type HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";

import type { JsonValue } from "../src/port.ts";
import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import * as models from "./fixtures/flood-models.ts";
import { firesAt } from "./fixtures/host-views.ts";
import { hasUserTask, servedBy, until } from "./fixtures/live-instance.ts";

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

/** What is told from now until the deadline went, and by how much it went late. */
async function deadlineOf(context: TestContext, what: string, program: JsonValue): Promise<void> {
  const queue = `flood-${randomUUID()}`;
  const one = instanceOf(queue);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await one.start(program);
    const dueMs = firesAt((await one.view()).view!.openWaits.find(({ id }) => id.elementId === "Deadline"));
    assert.ok(dueMs !== undefined);
    let heldSteps = 0, cause = "none", most = 0;
    const came = await until("the step after the deadline", async () => {
      const shot = await one.view();
      heldSteps = Math.max(heldSteps, shot.holds.length);
      most = Math.max(most, shot.view?.openWaits.length ?? 0);
      const [first] = shot.waitingSteps?.steps ?? [];
      if (first !== undefined) cause = first.cause;
      return shot;
    }, hasUserTask("Late"), 160_000).then(() => true, () => false);
    const lateMs = Date.now() - dueMs;
    say(context, `${what}: the deadline ${came ? "came" : "had NOT come"} ${String(lateMs)} ms after its date, at most ${String(most)} open waits, ${String(heldSteps)} held, last told as waiting for ${cause}, ${mostOf([tasksOf(await one.events())])}`);
    assert.ok(came && lateMs < 3_000, String(lateMs));
  });
}

for (const [every, seconds, due] of [[1, 70, 120], [0.5, 30, 60]] as const) {
  test(`a deadline after ${String(due)} s beside a reminder each ${String(every)} s with a Timer of ${String(seconds)} s`, { timeout: 175_000 }, async (context) => {
    await deadlineOf(context, `reminder each ${String(every)} s, Timer of ${String(seconds)} s`, await models.crowded(every, seconds, due));
  });
}

test("a deadline after 80 s beside a reminder without a place among 61 loops", { timeout: 175_000 }, async (context) => {
  await deadlineOf(context, "61 tokens that look again every 20 s", await models.looped(30, 20, 80));
});

test("a person's next step through the element that missed dates lead through", { timeout: 175_000 }, async (context) => {
  const queue = `flood-${randomUUID()}`;
  const one = instanceOf(queue);
  const program = await models.shared(100, 0.2);
  await servedBy(environment.nativeConnection, queue, [], () => one.start(program));
  await pause(22_000);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await one.view();
    await pause(8_000);
    const activations = async (): Promise<readonly number[]> => (await one.view()).view!.openWaits.flatMap(({ id }) => id.elementId === "A" ? [id.activation] : []);
    const ofDates = await activations();
    const waits = (await one.view()).view!.openWaits.length;
    const from = Date.now();
    const refused = await one.complete("Q").then(() => null, (error: unknown) => String((error as Error).message).split("\n").slice(0, 6).join(" "));
    if (refused !== null) say(context, `a person beside ${String(ofDates.length)} steps of dates and ${String(waits)} open waits: REFUSED, ${refused}`);
    assert.equal(refused, null);
    const answeredMs = Date.now() - from;
    // Nothing of the dates moves before a Timer ends, so the one step that is new is the person's.
    const [own] = (await activations()).filter((activation) => !ofDates.includes(activation));
    if (own !== undefined) await until("the person's step to go", activations, (open) => !open.includes(own), 100_000);
    say(context, `a person beside ${String(ofDates.length)} steps of dates and ${String(waits)} open waits: answered after ${String(answeredMs)} ms, the next step gone after ${String(Date.now() - from)} ms`);
  });
});

/** Reminders, the dates of each and the seconds between them, the seconds of the Timer behind each date or none for an automatic step, and the outage. */
for (const [count, dates, every, seconds, outageS] of [[4, 45, 0.5, 20, 45], [60, 2, 2, null, 20]] as const) {
  test(`${String(count)} reminders with ${String(dates)} missed dates each and ${seconds === null ? "a step" : `a Timer of ${String(seconds)} s`} behind them`, { timeout: 175_000 }, async (context) => {
    const queue = `flood-${randomUUID()}`;
    const one = instanceOf(queue);
    const program = await models.missed(count, dates, every, seconds);
    await servedBy(environment.nativeConnection, queue, [], () => one.start(program));
    await pause(outageS * 1_000);
    const from = Date.now();
    await servedBy(environment.nativeConnection, queue, [], async () => {
      let heldSteps = 0;
      await until("the end of the dates missed", async () => {
        const shot = await one.view();
        heldSteps = Math.max(heldSteps, shot.holds.length);
        return shot;
      }, ({ view }) => heldSteps > 0 || view?.openWaits.length === 1, 110_000);
      say(context, `${String(count)} reminders x ${String(dates)}: made up for after ${String(Date.now() - from)} ms, ${String(heldSteps)} held, ${mostOf([tasksOf(await one.events())])}`);
      assert.equal(heldSteps, 0);
    });
  });
}
