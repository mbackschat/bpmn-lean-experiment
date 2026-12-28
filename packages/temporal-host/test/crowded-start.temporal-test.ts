/**
 * Many instances of one population that start at once on one Worker, run in hosted CI only. Each registers its wait by an
 * Activity that keeps its place until the population ingress answered, and for that answer the ingress needs an Activity of
 * its own. So this measures how long the ingress's Activities wait for a place: while they do, the whole population stands.
 * It also counts the attempts that failed because the server holds only ten unfinished Updates of the ingress, each of
 * which an operator reads as a warning.
 * The file has a server and a Worker to itself, so nothing else takes the places.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { PopulationClient, ProcessClient, Scheduling, type HostConfig } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistory, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker, type HostWorker } from "@bpmn-lean/temporal-host/worker";

import { Order, orderInstances, orderProgram } from "./fixtures/order-burst.ts";

const { populationIngressWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");

const projectRoot = new URL("../../../", import.meta.url);
const taskQueue = "bpmn-lean-crowded-start-test";
const config: HostConfig = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };

/** The longest an Activity of the ingress may wait for a place. It was 14 s for 150 instances while both kinds shared one queue (hosted run 52219042723); a slow machine stays below. */
const placeWithinMs = 5_000;
/** How long the starts of one crowd may take in all, within the lane's 180 s for a test. */
const crowdMs = 120_000;

let environment: TestWorkflowEnvironment;
let worker: HostWorker;
let running: Promise<void>;
let client: ProcessClient;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-crowded-start-test",
    downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)),
  });
  worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
  running = worker.run();
  client = new ProcessClient(environment.client, taskQueue);
});

after(async () => {
  worker.shutdown();
  await running;
  await environment.teardown();
});

function timeOf({ eventTime }: RunHistoryEvent): number {
  assert.ok(eventTime != null, "an Event has a time");
  return Number(String(eventTime.seconds ?? 0)) * 1_000 + (eventTime.nanos ?? 0) / 1_000_000;
}

/** How long each Activity of these Runs waited for its last attempt to begin, with its name and what the attempt before failed with. The server writes a start only with its end. */
function waitsOf(runs: readonly RunHistory[]): readonly Readonly<{ name: string; ms: number; failure: string }>[] {
  return runs.flatMap(({ events }) => {
    const scheduled = new Map(events.flatMap((event) => {
      const name = event.activityTaskScheduledEventAttributes?.activityType?.name;
      return name == null ? [] : [[String(event.eventId), { name, at: timeOf(event) }] as const];
    }));
    return events.flatMap((event) => {
      const started = event.activityTaskStartedEventAttributes;
      if (started == null) return [];
      const { name, at } = scheduled.get(String(started.scheduledEventId)) ?? assert.fail("a started Activity was scheduled");
      return [{ name, ms: timeOf(event) - at, failure: started.lastFailure == null ? "" : JSON.stringify(started.lastFailure) }];
    });
  });
}

const longest = (numbers: readonly number[]): number => Math.round(Math.max(0, ...numbers));
let firstCrowdMs = Infinity;

for (const size of [150, 500]) {
  test(`${String(size)} instances that start at once in one process all register, the ingress waits for no place, and no registration fails for want of one at the ingress`, async (t) => {
    if (size > 150 && firstCrowdMs > 60_000) return t.skip(`the smaller crowd took ${String(Math.round(firstCrowdMs / 1_000))} s`);
    const population = `crowd-${randomUUID()}`;
    const ingress = new PopulationClient(environment.client, taskQueue, population, config);
    const program = await orderProgram(Order.Recalled);
    const deployed = await ingress.registerDeployment({ deploymentRequestId: "orders", digest: "orders", program });
    assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
    const { deploymentId } = deployed;
    const orders = orderInstances(0, size).map((order) => ({ ...order, id: `crowded-start-${order.instanceId}-${randomUUID()}` }));
    const answeredAfter: number[] = [];
    const failed: string[] = [];
    const begun = performance.now();
    const starts = Promise.all(orders.map(async ({ id, start }) => {
      try {
        const { outcome, code } = await client.start({ workflowId: id, program, config, population: { population, deploymentId }, start });
        if (outcome === "committed") answeredAfter.push(performance.now() - begun);
        else failed.push(`${outcome} ${String(code)}`);
      } catch (error) {
        failed.push(error instanceof Error ? `${error.message}: ${String(error.cause)}` : String(error));
      }
    }));
    try {
      const stop = begun + crowdMs;
      while (answeredAfter.length + failed.length < size && performance.now() < stop) await new Promise((resolve) => setTimeout(resolve, 100));
      const took = performance.now() - begun;
      if (size === 150) firstCrowdMs = took;
      const places = waitsOf(await chainHistories(environment.client, populationIngressWorkflowId(population)));
      const registering = (await Promise.all(orders.map(async ({ id }) => waitsOf(await chainHistories(environment.client, id))))).flat();
      const refused = registering.filter(({ failure }) => failure.includes("in-flight updates")).length;
      const stood = longest(places.map(({ ms }) => ms));
      const inOrder = answeredAfter.toSorted((one, other) => one - other);
      const gap = longest(inOrder.map((at, index) => at - (inOrder[index - 1] ?? 0)));
      t.diagnostic(`crowd of ${String(size)}: ${String(answeredAfter.length)} starts answered in ${String(Math.round(took))} ms, ${String(failed.length)} failed; ` +
        `an Activity of the ingress waited up to ${String(stood)} ms for a place, ${String(places.filter(({ ms }) => ms > placeWithinMs).length)} of ${String(places.length)} over ${String(placeWithinMs)} ms; ` +
        `longest time without an answered start ${String(gap)} ms; ${String(refused)} of ${String(registering.length)} registrations failed at least once at the limit of unfinished Updates`);
      assert.deepEqual({ failed: [...new Set(failed)], unanswered: size - answeredAfter.length - failed.length }, { failed: [], unanswered: 0 });
      assert.ok(stood <= placeWithinMs, `the population stood: an Activity of its ingress waited ${String(stood)} ms for a place`);
      assert.equal(refused, 0, "a crowd waits at Temporal and not at the ingress");
    } finally {
      // The ingress first: its end fails the Updates it holds, so the starts that still wait settle.
      for (const id of [populationIngressWorkflowId(population), ...orders.map((order) => order.id)]) {
        await environment.client.workflow.getHandle(id).terminate("the crowd is over").catch(() => undefined);
      }
      await starts;
    }
  });
}
