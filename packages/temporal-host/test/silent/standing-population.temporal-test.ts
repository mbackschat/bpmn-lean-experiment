/**
 * A population whose ingress no Worker can replay, on the pinned server: the engine's report tells it apart from the
 * instances, it goes on with the earlier release, and what a Reset does to an Update that it never accepted. Beside it one that
 * waits for a deployment nobody can replay, which only the ingress itself can tell. And which population a server shows: the
 * same over a Continue-as-New, none in another Namespace, and another one once it was deleted and created again. An instance that
 * was deleted beside it is gone by the server's own word, on which a release of it relies.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual } from "node:util";
import { after, before, test } from "node:test";

import { Client, WorkflowUpdateRPCTimeoutOrCancelledError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

import { PopulationClient, ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { ChainState, FailingReason, PopulationPart, PopulationSightingKind, PopulationStandCause, workflowType } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { createdPopulation } from "../fixtures/created-population.ts";
import { servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { published, whileSending } from "../fixtures/sent.ts";
import { startedBy } from "../fixtures/boundary-sequence.ts";
import { flows, model, user } from "../fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { populationIngressWorkflowType } = await load("population-contract") as typeof import("../../src/population-contract.ts");
const { workerParts } = await load("worker") as typeof import("../../src/worker.ts");
const { openPopulationSignal, registerDeploymentUpdate } = await load("protocol") as typeof import("../../src/protocol.ts");
const { silenceLimit } = await load("population-silent") as typeof import("../../src/population-silent.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
let environment: TestWorkflowEnvironment;
let unreplayable: WorkflowBundleWithSourceMap;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "standing-population",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
  unreplayable = await bundleOfRelease("unreplayable-workflows");
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const program = await model(user("U"), flows(["Start", "U"], ["U", "End"]));

/**
 * The population `name` on `queue` with one deployment, and its ingress. A Task of it has 10 s: in the 30 s that the engine gives
 * (`ingressTaskTimeout`) the mark would come after more than two minutes.
 */
async function begun(queue: string, name: string) {
  await environment.client.workflow.start(populationIngressWorkflowType, { taskQueue: queue, workflowId: populationIngressWorkflowId(name),
    workflowIdReusePolicy: "REJECT_DUPLICATE", workflowTaskTimeout: "10s",
    args: [{ population: name, config, rolloverEvents: null, continuationBytes: null, historyBytes: null, carried: null }] });
  const population = await createdPopulation(environment.client, queue, name, config);
  const deploy = (id: string) => population.registerDeployment({ deploymentRequestId: id, label: null, digest: id, program });
  assert.ok("deploymentId" in await deploy("first"));
  return { population, deploy, ingress: environment.client.workflow.getHandle(populationIngressWorkflowId(name)) };
}

/** `until` for what the server lists: it allows a Namespace ten list requests a second, of which one reading takes three. */
const listed = <T>(label: string, read: () => Promise<T>, done: (value: T) => boolean, withinMs: number): Promise<T> =>
  until(label, async () => {
    await new Promise((resolve) => setTimeout(resolve, 1_000));
    return read();
  }, done, withinMs);

/**
 * Lets a release that cannot replay the ingress of a `silent` population or the deployments of a `mute` one serve `queue`, with
 * its Activities, while `work` goes on.
 */
async function brokenDuring(queue: string, work: () => Promise<void>): Promise<void> {
  const connection = environment.nativeConnection;
  const { engine, waiting } = workerParts({ taskQueue: queue, scriptTimeoutMs: 1_000, callsPerHandler: 1, effects: [] });
  const serving = await Worker.create({ connection, ...engine, workflowBundle: unreplayable });
  const answering = await Worker.create({ connection, ...waiting });
  await serving.runUntil(answering.runUntil(work));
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
  // A caller's Update counts alike: the server makes a normal Workflow Task of the first one that fails (`respondworkflowtaskfailed/api.go`).
  await ingress.signal(openPopulationSignal);
  await brokenDuring(queue, async () => {
    // Each attempt after the first runs out its 10 s.
    const { chains, population } = await listed("the ingress in the list", () => processes.failing(queue), (told) => told.population.parts.length > 0, 90_000);
    context.diagnostic(`told ${String(Math.round((Date.now() - began) / 1_000))} s after its first failed Task was due`);
    assert.deepEqual([chains, population.more], [[], false]);
    assert.deepEqual(population.parts.map(({ part, reason }) => [part, reason]), [[PopulationPart.Ingress, FailingReason.OtherRelease]]);
    const { sinceMs } = population.parts[0]!;
    assert.ok(sinceMs !== null && sinceMs >= began - 1_000 && sinceMs <= began + 10_000, "since its first Task that failed, not since the last");
    assert.deepEqual(await processes.failing(`${queue}-other`), nothing, "another engine on the same server is not told of it");
  });

  await servedBy(environment.nativeConnection, queue, [], async () => {
    await listed("the empty list", () => processes.failing(queue), (told) => told.population.parts.length === 0, 60_000);
    assert.ok("deploymentId" in await deploy("second"));
  });
});

test("a deployment that nobody can replay carries no mark, and the ingress tells the step that waits for it", { timeout: 170_000 }, async () => {
  const queue = `mute-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const population = await createdPopulation(environment.client, queue, `standing-mute-${randomUUID()}`, config);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "receiver", label: null, digest: "receiver", program: await startedBy("message", "N") }));
    assert.deepEqual((await population.standing()).stands, []);
  });
  // A step counts as standing after one and a half times as long, fifteen minutes in earnest.
  const usual = silenceLimit.ms;
  silenceLimit.ms = 10_000;
  try {
    const began = Date.now();
    let sending: Promise<void> | undefined;
    await brokenDuring(queue, async () => {
      sending = published(population, { commandId: "m1", address: { name: "N" }, criteria: [], variables: [], mode: "any" });
      const [stand, ...others] = await whileSending(sending, listed("the step that waits", async () => (await population.standing()).stands, (told) => told.length > 0, 60_000));
      assert.deepEqual([stand?.cause, others], [PopulationStandCause.StepWaits, []]);
      assert.ok(stand!.sinceMs! >= began - 1_000 && stand!.sinceMs! < began + 20_000, String(stand!.sinceMs! - began));
      assert.deepEqual((await processes.failing(queue)).population.parts, [], "a failed Query is no failed Task");
    });
    await servedBy(environment.nativeConnection, queue, [], async () => {
      const told = await whileSending(sending!, listed("the Message's answer", () => population.result("m1"), ({ kind }) => kind === "settled", 90_000));
      assert.ok(told.kind === "settled");
      const { kind, entries } = told.answer.resolution as { readonly kind: string; readonly entries: readonly { readonly kind: string; readonly deploymentId: number }[] };
      assert.deepEqual([kind, entries.map((entry) => [entry.kind, entry.deploymentId])], ["fanOut", [["started", 1]]], "it started one instance of what was broken");
      assert.deepEqual((await population.standing()).stands, []);
    });
  } finally {
    silenceLimit.ms = usual;
  }
});

/** How far the server says the Update `updateId` came, which it answers at once for want of a stage to wait for. */
async function stageOf(workflowId: string, updateId: string) {
  const { stage } = await environment.client.workflowService.pollWorkflowExecutionUpdate({
    namespace: environment.client.options.namespace, updateRef: { workflowExecution: { workflowId }, updateId },
  });
  return stage;
}
/** `UPDATE_WORKFLOW_EXECUTION_LIFECYCLE_STAGE_ADMITTED`: the server holds it, and no Worker accepted it. */
const admitted = 1;

test("an Update a standing ingress never accepted is taken once it goes on, and a Reset to its last completed Task drops it", { timeout: 150_000 }, async () => {
  const queue = `reset-${randomUUID()}`;
  const populations: Awaited<ReturnType<typeof begun>>[] = [];
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (const fate of ["left", "reset"]) populations.push(await begun(queue, `${fate}-silent-${randomUUID()}`));
  });
  const [left, reset] = populations as [typeof populations[number], typeof populations[number]];

  await brokenDuring(queue, async () => {
    await Promise.all([left, reset].map(async ({ ingress }) => {
      await ingress.signal(openPopulationSignal);
      // The server refuses an Update from the third attempt on; this one comes during the second. A caller that waits on would
      // send it again to whatever Run there is, so this one gives up.
      const failure = await environment.client.withDeadline(Date.now() + 5_000, () => ingress.executeUpdate(registerDeploymentUpdate, {
        updateId: "abandoned", args: [{ config, deploymentRequestId: "abandoned", label: null, digest: "abandoned", program }],
      })).then(() => null, (error: unknown) => error);
      assert.ok(failure instanceof WorkflowUpdateRPCTimeoutOrCancelledError, `the caller gave up, and nobody refused it: ${String(failure)}`);
      assert.equal(await stageOf(ingress.workflowId, "abandoned"), admitted, "the server holds the Update, and the ingress did not accept it");
    }));
  });
  const { events } = await reset.ingress.fetchHistory();
  const completed = events?.findLast((event) => event.workflowTaskCompletedEventAttributes);
  assert.ok(completed?.eventId, "the ingress completed a Task");
  assert.ok(events?.every((event) => event.workflowExecutionUpdateAcceptedEventAttributes?.acceptedRequest?.meta?.updateId !== "abandoned"));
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

test("a population is known by its ingress's first Run over a Continue-as-New, and is told absent only by the server", { timeout: 60_000 }, async () => {
  const queue = `sighting-${randomUUID()}`;
  const population = new PopulationClient(environment.client, queue, config);
  assert.deepEqual(await population.sighting(), { kind: PopulationSightingKind.Absent });
  await createdPopulation(environment.client, queue, queue, config, { rolloverEvents: 1 });
  const ingress = environment.client.workflow.getHandle(populationIngressWorkflowId(queue));
  const firstRunId = (await ingress.describe()).runId;
  const seen = async () => {
    const sighting = await population.sighting();
    assert.ok(sighting.kind === PopulationSightingKind.Running);
    return sighting;
  };
  const first = await seen();
  assert.equal(first.firstRunId, firstRunId);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "receiver", label: null, digest: "receiver", program: await startedBy("message", "N") }));
    // A deployment alone never ends a Run by the override; reaching an instance does.
    await population.command("publish", { commandId: "m1", address: { name: "N" }, criteria: [], variables: [], mode: "any" });
    await until("the next Run", async () => (await ingress.describe()).runId, (runId) => runId !== firstRunId);
  });
  const { events } = await ingress.fetchHistory();
  assert.equal(Number(events?.[0]?.workflowExecutionStartedEventAttributes?.workflowTaskTimeout?.seconds), 30, "the next Run keeps `ingressTaskTimeout`");
  const later = await seen();
  assert.equal(later.firstRunId, firstRunId);
  assert.ok(later.runStartedMs > first.runStartedMs, `${later.runStartedMs} is after ${first.runStartedMs}`);

  const elsewhere = new Client({ connection: environment.connection, namespace: `not-there-${randomUUID()}` });
  assert.deepEqual(await new PopulationClient(elsewhere, queue, config).sighting(), { kind: PopulationSightingKind.Absent });

  await ingress.terminate("ended by hand");
  assert.deepEqual(await population.sighting(), { kind: PopulationSightingKind.Ended });
});

test("a deleted instance is gone for who asks and who lists, the one beside it stays, and a population created again is another", { timeout: 60_000 }, async (context) => {
  // No Worker serves the queue, since all of this is the server's own word.
  const queue = `deleted-${randomUUID()}`;
  const [gone, stays] = [`gone-${randomUUID()}`, `stays-${randomUUID()}`];
  const population = await createdPopulation(environment.client, queue, queue, config);
  const processes = new ProcessClient(environment.client, queue);
  const firstRunId = async () => {
    const sighting = await population.sighting();
    assert.ok(sighting.kind === PopulationSightingKind.Running);
    return sighting.firstRunId;
  };
  const first = await firstRunId();
  const untilListed = async (label: string, workflowIds: readonly string[]) => {
    const from = performance.now();
    await until(label, async () => {
      await new Promise((resolve) => setTimeout(resolve, 200));
      return (await processes.instancesSince(queue, null, null)).chains.map(({ workflowId }) => workflowId).sort();
    }, (listed) => isDeepStrictEqual(listed, [...workflowIds].sort()));
    context.diagnostic(`MEASURE the list shows ${label} after ${String(Math.round(performance.now() - from))} ms`);
  };
  const remove = async (workflowId: string) => {
    await environment.client.workflowService.deleteWorkflowExecution({ namespace: environment.client.options.namespace, workflowExecution: { workflowId } });
    await until("the removal", async () => await processes.describe(workflowId), (description) => description === null);
  };

  for (const workflowId of [gone, stays]) await environment.client.workflow.start(workflowType, { workflowId, taskQueue: queue, args: [] });
  await untilListed("both instances", [gone, stays]);
  await remove(gone);
  await untilListed("the other instance alone", [stays]);
  assert.equal((await processes.describe(stays))?.chain, ChainState.Running);
  assert.equal(await firstRunId(), first);

  // A server that was asked in the wrong place has no word on the instance.
  const elsewhere = new ProcessClient(new Client({ connection: environment.connection, namespace: `not-there-${randomUUID()}` }), queue);
  await assert.rejects(elsewhere.describe(stays));
  await assert.rejects(elsewhere.instancesSince(queue, null, null));

  const ingressId = populationIngressWorkflowId(queue);
  // Deleted while it runs: one that has closed is only removed once the server has stored how far its queue got, by default
  // every 30 s (`history.transferProcessorUpdateAckInterval`, server v1.31.2, transfer_queue_task_executor_base.go).
  await remove(ingressId);
  assert.deepEqual(await population.sighting(), { kind: PopulationSightingKind.Absent });
  await createdPopulation(environment.client, queue, queue, config);
  assert.notEqual(await firstRunId(), first);
});
