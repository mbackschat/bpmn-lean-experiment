/** A reading for bundle 172, on a branch that is never merged: what a round of forty Timers and what a missed date costs on a real server, and where the time goes. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";

import type { JsonValue } from "../../src/port.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { servedBy } from "../fixtures/live-instance.ts";
import { looping, manyDates } from "../fixtures/missed-dates.ts";

let environment: TestWorkflowEnvironment;
before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "missed-dates", downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(() => environment.teardown(), { timeout: 60_000 });

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const atMs = ({ eventTime }: RunHistoryEvent): number => Number(String(eventTime?.seconds ?? 0)) * 1_000 + (eventTime?.nanos ?? 0) / 1_000_000;
const told = (values: readonly number[]): string => {
  const sorted = [...values].sort((one, other) => one - other);
  const at = (part: number): string => (sorted[Math.floor(part * (sorted.length - 1))] ?? 0).toFixed(1);
  return `mean ${(values.reduce((total, value) => total + value, 0) / Math.max(1, values.length)).toFixed(1)} / median ${at(0.5)} / p90 ${at(0.9)} / max ${at(1)}`;
};
const handleOf = (id: string) => environment.client.workflow.getHandle(id);
/** Waits for `events` Events in each Run, 90 s at most, and looks once a second. */
async function reached(ids: readonly string[], events: number): Promise<void> {
  for (const stop = Date.now() + 90_000; Date.now() < stop; await sleep(1_000)) {
    if ((await Promise.all(ids.map(async (id) => (await handleOf(id).describe()).historyLength))).every((length) => length >= events)) return;
  }
}
/** Of the Workflow Tasks from the Event `from` on that at least one Timer woke: how long each part of the way took. */
async function parts(id: string, from: number): Promise<string> {
  const events = (await handleOf(id).fetchHistory()).events as readonly RunHistoryEvent[];
  const [due, scheduled, started, thread, rounds, timers]: number[][] = [[], [], [], [], [], []];
  let fired: RunHistoryEvent[] = []; let last: number | null = null; let planned = 0; let begun = 0;
  const byId = new Map(events.map((event) => [String(event.eventId), event]));
  for (const event of events.slice(from)) {
    if (event.timerFiredEventAttributes != null) fired.push(event);
    if (event.workflowTaskScheduledEventAttributes != null) planned = atMs(event);
    if (event.workflowTaskStartedEventAttributes != null) begun = atMs(event);
    if (event.workflowTaskCompletedEventAttributes == null || fired.length === 0) continue;
    const start = byId.get(String(fired[0]!.timerFiredEventAttributes!.startedEventId))!;
    due!.push(atMs(fired[0]!) - atMs(start) - Number(String(start.timerStartedEventAttributes!.startToFireTimeout?.seconds ?? 0)) * 1_000 - (start.timerStartedEventAttributes!.startToFireTimeout?.nanos ?? 0) / 1_000_000);
    scheduled!.push(planned - atMs(fired[0]!)); started!.push(begun - planned); thread!.push(atMs(event) - begun); timers!.push(fired.length);
    if (last !== null) rounds!.push(atMs(event) - last);
    last = atMs(event); fired = [];
  }
  return `${String(events.length)} Events, ${String(timers!.length)} rounds of ${told(timers!)} Timers; a round ${told(rounds!)} ms: late fired ${told(due!)}; to its Task ${told(scheduled!)}; until a Worker began ${told(started!)}; until it answered ${told(thread!)}`;
}

async function begun(queue: string, count: number, program: JsonValue, inPopulation: boolean): Promise<{ readonly ids: readonly string[]; readonly client: ProcessClient }> {
  const client = new ProcessClient(environment.client, queue);
  const population = `measure-${randomUUID()}`;
  let deploymentId = 0;
  if (inPopulation) {
    const deployed = await (await createdPopulation(environment.client, queue, population, config)).registerDeployment({ deploymentRequestId: "d", label: null, digest: "d", program });
    assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
    deploymentId = deployed.deploymentId;
  }
  const ids = Array.from({ length: count }, () => `measured-${randomUUID()}`);
  for (const id of ids) {
    const { outcome } = await client.start({ workflowId: id, program, config, ...inPopulation ? { population: { population, deploymentId } } : {},
      start: { kind: "start", commandId: "start", instanceId: id, variables: [{ name: "quiet", value: { kind: "boolean", value: false } }] } });
    assert.equal(outcome, "committed");
  }
  return { ids, client };
}
const ended = async (ids: readonly string[]): Promise<void> => { for (const id of ids) await handleOf(id).terminate("read").catch(() => undefined); };

for (const [name, count, listens] of [["one alone", 1, false], ["four without a population", 4, false], ["four that listen in a population", 4, true]] as const) {
  test(`forty Timers at a time: ${name}`, { timeout: 150_000 }, async (context) => {
    const queue = `measure-${randomUUID()}`;
    const program = await looping(listens);
    await servedBy(environment.nativeConnection, queue, [], async () => {
      const { ids } = await begun(queue, count, program, listens);
      const from = performance.now();
      await reached(ids, 1_700);
      context.diagnostic(`${name}: ${((performance.now() - from) / 1_000).toFixed(1)} s until 1,700 Events`);
      for (const id of ids) context.diagnostic(await parts(id, 60));
      await ended(ids);
    });
  });
}

const dates = 200;
for (const [name, count, looksMs] of [["one alone", 1, null], ["four beside each other", 4, null], ["four that a client looks at every 50 ms", 4, 50], ["four that a client looks at every second", 4, 1_000]] as const) {
  test(`missed dates: ${name}`, { timeout: 150_000 }, async (context) => {
    const queue = `measure-${randomUUID()}`;
    const program = await manyDates(dates);
    let ids: readonly string[] = [];
    let client!: ProcessClient;
    await servedBy(environment.nativeConnection, queue, [], async () => { ({ ids, client } = await begun(queue, count, program, true)); });
    const before = (await Promise.all(ids.map(async (id) => (await handleOf(id).describe()).historyLength)));
    await sleep(12_000);
    await servedBy(environment.nativeConnection, queue, [], async () => {
      const from = performance.now();
      let over = false;
      const looks = looksMs === null ? [] : ids.map(async (id) => { while (!over) { await client.hostView(id); await sleep(looksMs); } });
      await reached(ids, 5 * dates);
      over = true;
      await Promise.all(looks);
      context.diagnostic(`${name}: ${((performance.now() - from) / 1_000).toFixed(1)} s; Events before ${before.join(", ")}`);
      for (const id of ids) context.diagnostic(await parts(id, Math.max(...before) + 5));
      await ended(ids);
    });
  });
}
