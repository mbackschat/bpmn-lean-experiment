/**
 * A population whose ingress no Worker can replay, on the pinned server: the engine's report tells it apart from the
 * instances, it goes on with the earlier release, and what a Reset does to an Update that it never accepted.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { FailingReason, PopulationPart } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { createdPopulation } from "./fixtures/created-population.ts";
import { servedBy, until } from "./fixtures/live-instance.ts";
import { flows, model, user } from "./fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { openPopulationSignal } = await load("protocol") as typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
let environment: TestWorkflowEnvironment;
let unreplayable: WorkflowBundleWithSourceMap;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "standing-population",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  unreplayable = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/unreplayable-workflows.ts", import.meta.url)),
    logger: new DefaultLogger("ERROR") });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const program = await model(user("U"), flows(["Start", "U"], ["U", "End"]));

/** The population `name` on `queue` with one deployment, and its ingress. */
async function begun(queue: string, name: string) {
  const population = await createdPopulation(environment.client, queue, name, config);
  const deploy = (id: string) => population.registerDeployment({ deploymentRequestId: id, digest: id, program });
  assert.ok("deploymentId" in await deploy("first"));
  return { population, deploy, ingress: environment.client.workflow.getHandle(populationIngressWorkflowId(name)) };
}

/** Lets a release that cannot replay the ingress of a `silent` population serve `queue` while `work` goes on. */
async function brokenDuring(queue: string, work: () => Promise<void>): Promise<void> {
  const worker = await Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: unreplayable });
  await worker.runUntil(work);
}

test("a standing ingress is told apart from the instances, since when and why, and goes on with the earlier release", { timeout: 170_000 }, async (context) => {
  const queue = `standing-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const nothing = { chains: [], more: false, population: { parts: [], more: false } };
  let served: Awaited<ReturnType<typeof begun>> | undefined;
  await servedBy(environment.nativeConnection, queue, [], async () => { served = await begun(queue, `standing-silent-${randomUUID()}`); });
  const { deploy, ingress } = served!;
  assert.deepEqual(await processes.failing(queue), nothing);

  // The server runs on this computer, by the same clock.
  const began = Date.now();
  await ingress.signal(openPopulationSignal);
  await brokenDuring(queue, async () => {
    // Its Tasks have the server's own 10 s, which each attempt after the first runs out.
    const { chains, population } = await until("the ingress in the list", () => processes.failing(queue), (told) => told.population.parts.length > 0, 120_000);
    context.diagnostic(`told ${String(Math.round((Date.now() - began) / 1_000))} s after its first failed Task was due`);
    assert.deepEqual([chains, population.more], [[], false]);
    assert.deepEqual(population.parts.map(({ part, reason }) => [part, reason]), [[PopulationPart.Ingress, FailingReason.OtherRelease]]);
    const { sinceMs } = population.parts[0]!;
    assert.ok(sinceMs !== null && sinceMs >= began - 1_000 && sinceMs <= began + 10_000, "since its first Task that failed, not since the last");
    assert.deepEqual(await processes.failing(`${queue}-other`), nothing, "another engine on the same server is not told of it");
  });

  await servedBy(environment.nativeConnection, queue, [], async () => {
    await until("the empty list", () => processes.failing(queue), (told) => told.population.parts.length === 0, 90_000);
    assert.ok("deploymentId" in await deploy("second"));
  });
});

test("an Update a standing ingress never accepted is taken once it goes on, and a Reset to its last completed Task drops it", { timeout: 150_000 }, async () => {
  const queue = `reset-${randomUUID()}`;
  const populations: Awaited<ReturnType<typeof begun>>[] = [];
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (const fate of ["left", "reset"]) populations.push(await begun(queue, `${fate}-silent-${randomUUID()}`));
  });
  const [left, reset] = populations as [typeof populations[number], typeof populations[number]];

  await brokenDuring(queue, async () => {
    await Promise.all([left, reset].map(async ({ deploy, ingress }) => {
      await ingress.signal(openPopulationSignal);
      // The server refuses an Update from the third attempt on; this one comes during the second. A caller that waits on would
      // send it again to whatever Run there is, so this one gives up.
      await assert.rejects(environment.client.withDeadline(Date.now() + 5_000, () => deploy("abandoned")));
    }));
  });
  const { events } = await reset.ingress.fetchHistory();
  const completed = events?.findLast((event) => event.workflowTaskCompletedEventAttributes);
  assert.ok(completed?.eventId, "the ingress completed a Task");
  await environment.client.workflowService.resetWorkflowExecution({
    namespace: environment.client.options.namespace, workflowExecution: { workflowId: reset.ingress.workflowId }, requestId: randomUUID(),
    reason: "a standing ingress", workflowTaskFinishEventId: completed.eventId,
  });

  await servedBy(environment.nativeConnection, queue, [], async () => {
    await until("the Update of the ingress left alone", () => left.population.deployment("abandoned"), (record) => record !== null, 90_000);
    assert.ok("deploymentId" in await reset.deploy("after"), "the ingress goes on after its Reset");
    assert.equal(await reset.population.deployment("abandoned"), null);
    assert.ok(await reset.population.deployment("first") !== null, "what it had taken stands");
  });
});
