/**
 * An instance that does not confirm a Message, and two that do not confirm their start, on the pinned server: from the second attempt
 * on the population names the instance with the Message, and no more once it answers. One of the starts is given up by terminating
 * its instance, which never got through a Workflow Task: under the same release its sender reads so, and the next Message starts
 * another once a release can. The rules in detail are simulated (`unconfirmed-delivery.test.ts`).
 *
 * The Message finds no Worker of its instance, so the server ends the first attempt after its minute. A start finds the release that
 * cannot begin the instance: its first attempt fails after 40 s, once the server counts the Workflow Task as failed, and each further
 * one within milliseconds, so the name has to stay between two attempts. Without any Worker of the engine a start asks no instance at
 * all: the server refuses the Query for the program after half a minute (hosted runs of 2026-12-31). Side by side the three wait only once.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, describe, test, type TestContext } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

import { ProcessClient, Scheduling, type PopulationClient } from "@bpmn-lean/temporal-host/client";
import { PopulationStandCause, type PopulationStand } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker, loadWorkflowBundle, workerParts } from "@bpmn-lean/temporal-host/worker";

import { boundarySequence, startedBy } from "../fixtures/boundary-sequence.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { hasUserTask, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { published, whileSending } from "../fixtures/sent.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { EngineWorker } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { populationIngressWorkflowId, processInstanceWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { silenceLimit } = await load("population-silent") as typeof import("../../src/population-silent.ts");

/** An instance is named once the step took a fifth of this: two seconds here, two minutes in earnest. The minute of an attempt stays. */
silenceLimit.ms = 10_000;

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const limitMs = 170_000;
/** `TIMEOUT_TYPE_START_TO_CLOSE`: the attempt began and did not end in its time. */
const startToClose = 1;

let environment: TestWorkflowEnvironment;
let unfit: WorkflowBundleWithSourceMap;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "unconfirmed-delivery",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
  unfit = await bundleOfRelease("unreplayable-workflows");
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

type Running = Readonly<{ run(): Promise<void>; shutdown(): void }>;
type Leave = () => Promise<void>;

/** Runs `worker` until what this returns is called, any number of times. */
function running(worker: Running): Leave {
  const over = worker.run();
  let leaving: Promise<void> | undefined;
  return () => {
    if (leaving === undefined) {
      worker.shutdown();
      leaving = over;
    }
    return leaving;
  };
}

const partsOf = (taskQueue: string) => workerParts({ taskQueue, effects: [], scriptTimeoutMs: 1_000 });

/** The engine's Workers of `queue`, of the release with `workflowBundle`; the first delivery does nothing before `delivers` is over. */
async function engineOf(queue: string, workflowBundle: WorkflowBundleWithSourceMap, delivers: Leave = async () => undefined): Promise<Leave> {
  const [connection, { engine, waiting }] = [environment.nativeConnection, partsOf(queue)];
  const activities = engine.activities as Readonly<Record<string, (request: unknown) => Promise<unknown>>>;
  let first: Promise<void> | undefined;
  const deliverInOrder = async (request: unknown): Promise<unknown> => { await (first ??= delivers()); return activities["deliverInOrder"]!(request); };
  const own = running(await EngineWorker.create({ connection, ...engine, activities: { ...activities, deliverInOrder }, workflowBundle }));
  const asking = running(await Worker.create({ connection, ...waiting }));
  return async () => { await Promise.all([own(), asking()]); };
}

const pause = (): Promise<void> => new Promise((resolve) => setTimeout(resolve, 1_000));
/** `until`, once a second: three tests share a server that bounds the requests of a Namespace. */
const seen = <T>(label: string, read: () => Promise<T>, done: (value: T) => boolean, withinMs = 100_000): Promise<T> =>
  until(label, async () => { await pause(); return read(); }, done, withinMs);

const silentOf = (stands: readonly PopulationStand[]) => stands.flatMap((stand) => stand.cause === PopulationStandCause.InstanceSilent ? [stand] : []);
const nameIn = async (population: PopulationClient) => silentOf((await population.standing()).stands);

/** How the first attempt of the ingress's Activity `name` in `population` ended, once the second one is under way, and after how long. */
async function firstOver(context: TestContext, population: string, name: string) {
  const ingress = environment.client.workflow.getHandle(populationIngressWorkflowId(population));
  const pendingOf = async () => (await ingress.describe()).raw.pendingActivities?.find(({ activityType }) => activityType?.name === name);
  await seen(`${name} under way`, pendingOf, (pending) => pending?.attempt === 1 && pending.lastStartedTime != null, 30_000);
  const began = performance.now();
  const again = await seen(`the second attempt of ${name}`, pendingOf, (pending) => (pending?.attempt ?? 0) > 1 && pending?.lastStartedTime != null);
  const tookMs = Math.round(performance.now() - began);
  context.diagnostic(`${name} was made again after ${String(tookMs)} ms, as attempt ${String(again!.attempt)}: ${again!.lastFailure?.message ?? "no failure"}`);
  return { tookMs, ranOut: again!.lastFailure?.timeoutFailureInfo?.timeoutType === startToClose };
}

/** The one instance that `population` names, once it does, without the time and the memo. */
async function named(context: TestContext, population: PopulationClient, withinMs = 40_000) {
  const began = performance.now();
  // Workers that just took over may replay the ingress for longer than such a question lasts; the limit of the wait still holds.
  const stands = await seen("the name of the instance", () => nameIn(population).catch(() => []), (told) => told.length > 0, withinMs);
  context.diagnostic(`named after ${String(Math.round(performance.now() - began))} ms more`);
  assert.equal(stands.length, 1);
  const { asked, chain: { workflowId }, others, message } = stands[0]!;
  return { asked, workflowId, others, message };
}

/** What the kernel writes of a Message: `committed` with one receiver that waited, else `fanOut` with an entry for each start (`packages/kernel/src/run/population.ts`, `resolutionJson`). */
type Resolution = Readonly<{ kind: string; entries?: readonly Readonly<{ kind: string; code?: string; deploymentId?: number; instanceId?: string }>[] }>;

/** The Message with the ID `messageId` of the first version, and `answerOf` reads what became of it. */
const publish = (population: PopulationClient, commandId: string, messageId: string, mode: "any" | "executionsOnly"): Promise<void> =>
  published(population, { commandId, address: { channel: { kind: "directMessage", messageId }, definition: { deploymentId: 1 } }, criteria: [], variables: [], mode });

/** What the Message `commandId` did. */
async function answerOf(context: TestContext, population: PopulationClient, commandId: string): Promise<Resolution> {
  const began = performance.now();
  const told = await seen(`the answer of ${commandId}`, () => population.result(commandId), ({ kind }) => kind === "settled");
  context.diagnostic(`${commandId} was answered after ${String(Math.round(performance.now() - began))} ms more`);
  assert.ok(told.kind === "settled" && "resolution" in told.answer, JSON.stringify(told));
  return told.answer.resolution as unknown as Resolution;
}
/** The one start that a Message for a start made or missed. */
function startIn({ kind, entries = [] }: Resolution) {
  assert.deepEqual([kind, entries.length], ["fanOut", 1], JSON.stringify(entries));
  return entries[0]!;
}

const eventsOf = async (workflowId: string) => (await environment.client.workflow.getHandle(workflowId).fetchHistory()).events ?? [];

describe("an instance that does not answer the ingress at the first attempt", { concurrency: true }, () => {
  test("is named with the Message that it does not confirm, and takes it once when a Worker serves it again", { timeout: limitMs }, async (context) => {
    const id = randomUUID();
    const [queue, own, workflowId] = [`unconfirmed-${id}`, `unconfirmed-${id}-instances`, `unconfirmed-one-${id}`];
    const population = await createdPopulation(environment.client, queue, queue, config);
    const processes = new ProcessClient(environment.client, own);
    const serve = async () => running(await createHostWorker({ connection: environment.nativeConnection, taskQueue: own, scriptTimeoutMs: 1_000, effects: [] }));
    let leaves = await serve();
    const engine = await engineOf(queue, await loadWorkflowBundle(), () => leaves());
    try {
      const program = await boundarySequence("message", false, ["H1", ["M"]]);
      assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "first", label: null, digest: "first", program }));
      assert.equal((await processes.start({ workflowId, program, config, population: { population: queue, deploymentId: 1 },
        start: { kind: "start", commandId: "start", instanceId: "one", variables: [] } })).outcome, "committed");
      await seen("its wait in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === 1, 20_000);
      // The registry knows of the wait before the instance heard so, and that word would leave a Task open once its Worker goes.
      await seen("the instance at rest", async () => (await environment.client.workflow.getHandle(workflowId).describe()).raw,
        ({ pendingWorkflowTask, pendingActivities }) => pendingWorkflowTask == null && (pendingActivities ?? []).length === 0, 20_000);

      const sending = publish(population, "m1", "M", "executionsOnly");
      const over = whileSending(sending, firstOver(context, queue, "deliverInOrder"));
      // It is awaited below.
      over.catch(() => undefined);
      // Well past the two seconds after which it would be named, and within the first attempt.
      for (let second = 0; second < 15; second += 1) await pause();
      assert.deepEqual(await nameIn(population), [], "the first attempt may still succeed");
      const { tookMs, ranOut } = await over;
      assert.ok(ranOut && tookMs > 50_000, `an attempt has a minute, and this one ended after ${String(tookMs)} ms`);
      assert.deepEqual(await named(context, population), { asked: "delivery", workflowId, others: 0, message: { deploymentId: 1, messageId: "M" } });

      leaves = await serve();
      assert.equal((await whileSending(sending, answerOf(context, population, "m1"))).kind, "committed");
      assert.deepEqual((await population.standing()).stands, []);
      const { view } = await processes.hostView(workflowId);
      assert.equal(view?.openWaits.filter((wait) => wait.id.elementId === "OnH1M").length, 1, "it took the Message once");
    } finally {
      await Promise.all([leaves(), engine()]);
    }
  });

  for (const terminated of [false, true]) {
    test(terminated ? "loses its start alone when it is terminated before its first Workflow Task ended, and the next Message starts another"
      : "is named with the Message that starts it, and starts once a release can begin it", { timeout: limitMs }, async (context) => {
      const queue = `unconfirmed-unstartable-${randomUUID()}`;
      const population = await createdPopulation(environment.client, queue, queue, config);
      let leaves = await engineOf(queue, unfit);
      try {
        const program = await startedBy("message", "N");
        assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "first", label: null, digest: "first", program }));
        const sending = publish(population, "m1", "N", "any");
        const { workflowId, ...told } = await whileSending(sending, named(context, population, 80_000));
        assert.deepEqual(told, { asked: "start", others: 0, message: { deploymentId: 1, messageId: "N" } });
        const events = await seen("a failed Task of the instance", () => eventsOf(workflowId), (held) => held.some((event) => event.workflowTaskFailedEventAttributes != null), 20_000);
        await leaves();

        let begun: string | undefined;
        if (terminated) {
          // What the lifecycle specification has somebody look for first.
          assert.ok(events.every((event) => event.workflowTaskCompletedEventAttributes == null), "it began nothing");
          const instance = environment.client.workflow.getHandle(workflowId);
          const { originalExecutionRunId, firstExecutionRunId } = events[0]!.workflowExecutionStartedEventAttributes!;
          const { runId } = await instance.describe();
          assert.deepEqual([originalExecutionRunId, firstExecutionRunId], [runId, runId], "this is its first Run");
          await instance.terminate("no release can begin it");
          leaves = await engineOf(queue, unfit);
          const { kind, code } = startIn(await whileSending(sending, answerOf(context, population, "m1")));
          assert.deepEqual([kind, code], ["failed", "workflow-closed"]);
          assert.deepEqual((await population.standing()).stands, []);
          await leaves();
          leaves = await engineOf(queue, await loadWorkflowBundle());
          begun = startIn(await whileSending(publish(population, "m2", "N", "any"), answerOf(context, population, "m2"))).instanceId;
        } else {
          leaves = await engineOf(queue, await loadWorkflowBundle());
          begun = startIn(await whileSending(sending, answerOf(context, population, "m1"))).instanceId;
          assert.deepEqual((await population.standing()).stands, []);
        }
        assert.ok(begun !== undefined, "it started none");
        assert.equal(processInstanceWorkflowId(queue, begun) === workflowId, !terminated, "the one that was named, or another once that was terminated");
        await seen("the instance at its task", () => new ProcessClient(environment.client, queue).hostView(processInstanceWorkflowId(queue, begun)), hasUserTask("Started"), 20_000);
      } finally {
        await leaves();
      }
    });
  }
});
