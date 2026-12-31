/**
 * An instance that does not confirm a Message, and two that do not confirm their start, on the pinned server: the server ends the
 * first attempt after its minute, from the second one on the population names the instance with the Message, and no more once it
 * answers. One of the starts is given up by terminating its instance, which never got through a Workflow Task: its sender
 * reads so, and the next Message starts another. The rules in detail are simulated (`unconfirmed-delivery.test.ts`).
 *
 * No Worker serves the instance during that minute. The ingress has to answer afterwards, and an instance that it starts is served
 * by the same Workers, so these then belong to a release that cannot begin the instance. Side by side the three wait only once.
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

/** The Workflows of `queue` alone, by the release with `workflowBundle`: so its Activities stay when that release goes. */
async function workflowsOf(queue: string, workflowBundle: WorkflowBundleWithSourceMap): Promise<Leave> {
  const { activities: _apart, ...workflows } = partsOf(queue).engine;
  return running(await EngineWorker.create({ connection: environment.nativeConnection, ...workflows, workflowBundle }));
}

/** The Activities of `queue`, of which the first attempt of `name` does nothing before `happens` is over. */
async function activitiesOf(queue: string, name: "deliverInOrder" | "startPopulation", happens: Leave): Promise<Leave> {
  const { connection, parts: { engine, waiting } } = { connection: environment.nativeConnection, parts: partsOf(queue) };
  const activities = engine.activities as Readonly<Record<string, (request: unknown) => Promise<unknown>>>;
  const real = activities[name]!;
  let first: Promise<void> | undefined;
  const own = running(await Worker.create({ connection, taskQueue: queue,
    activities: { ...activities, [name]: async (request: unknown) => { await (first ??= happens()); return real(request); } } }));
  const asking = running(await Worker.create({ connection, ...waiting }));
  return async () => { await Promise.all([own(), asking()]); };
}

const pause = (): Promise<void> => new Promise((resolve) => setTimeout(resolve, 1_000));
/** `until`, once a second: three tests share a server that bounds the requests of a Namespace. */
const seen = <T>(label: string, read: () => Promise<T>, done: (value: T) => boolean, withinMs = 100_000): Promise<T> =>
  until(label, async () => { await pause(); return read(); }, done, withinMs);

const silentOf = (stands: readonly PopulationStand[]) => stands.flatMap((stand) => stand.cause === PopulationStandCause.InstanceSilent ? [stand] : []);
const nameIn = async (population: PopulationClient) => silentOf((await population.standing()).stands);

/** That the server ended the first attempt of the ingress's Activity `name` in `population` after its minute, and gave out the second. */
async function minuteOver(context: TestContext, population: string, name: string): Promise<void> {
  const ingress = environment.client.workflow.getHandle(populationIngressWorkflowId(population));
  const pendingOf = async () => (await ingress.describe()).raw.pendingActivities?.find(({ activityType }) => activityType?.name === name);
  await seen(`${name} under way`, pendingOf, (pending) => pending?.attempt === 1 && pending.lastStartedTime != null, 30_000);
  const began = performance.now();
  const again = await seen(`the second attempt of ${name}`, pendingOf, (pending) => (pending?.attempt ?? 0) > 1 && pending?.lastStartedTime != null);
  const tookMs = Math.round(performance.now() - began);
  context.diagnostic(`${name} was made again after ${String(tookMs)} ms, as attempt ${String(again!.attempt)}: ${again!.lastFailure?.message ?? "no failure"}`);
  assert.equal(again!.lastFailure?.timeoutFailureInfo?.timeoutType, startToClose, JSON.stringify(again!.lastFailure));
  assert.ok(tookMs > 50_000, `an attempt has a minute, not ${String(tookMs)} ms`);
}

/** The one instance that `population` names, once it does, without the time and the memo. */
async function named(context: TestContext, population: PopulationClient) {
  const began = performance.now();
  // Workers that just took over may replay the ingress for longer than such a question lasts; the limit of the wait still holds.
  const stands = await seen("the name of the instance", () => nameIn(population).catch(() => []), (told) => told.length > 0, 40_000);
  context.diagnostic(`named after ${String(Math.round(performance.now() - began))} ms more`);
  assert.equal(stands.length, 1);
  const { asked, chain: { workflowId }, others, message } = stands[0]!;
  return { asked, workflowId, others, message };
}

type Entry = Readonly<{ kind: string; code?: string; deploymentId?: number; instanceId?: string }>;

/** The Message with the ID `messageId` of the first version; its caller may hear that the population stands, and `answerOf` reads what became of it. */
function publish(population: PopulationClient, commandId: string, messageId: string, mode: "any" | "executionsOnly"): void {
  population.command("publish", { commandId, address: { channel: { kind: "directMessage", messageId }, definition: { deploymentId: 1 } }, criteria: [], variables: [], mode })
    .catch(() => undefined);
}

/** What the Message `commandId` did, one entry for each receiver. */
async function answerOf(context: TestContext, population: PopulationClient, commandId: string): Promise<readonly Entry[]> {
  const began = performance.now();
  const told = await seen(`the answer of ${commandId}`, () => population.result(commandId), ({ kind }) => kind === "settled");
  context.diagnostic(`${commandId} was answered after ${String(Math.round(performance.now() - began))} ms more`);
  assert.ok(told.kind === "settled" && "resolution" in told.answer, JSON.stringify(told));
  return (told.answer.resolution as unknown as { readonly entries: readonly Entry[] }).entries;
}

const eventsOf = async (workflowId: string) => (await environment.client.workflow.getHandle(workflowId).fetchHistory()).events ?? [];

describe("an instance that does not answer the ingress for longer than an attempt lasts", { concurrency: true }, () => {
  test("is named with the Message that it does not confirm, and takes it once when a Worker serves it again", { timeout: limitMs }, async (context) => {
    const id = randomUUID();
    const [queue, own, workflowId] = [`unconfirmed-${id}`, `unconfirmed-${id}-instances`, `unconfirmed-one-${id}`];
    const population = await createdPopulation(environment.client, queue, queue, config);
    const processes = new ProcessClient(environment.client, own);
    const serve = async () => running(await createHostWorker({ connection: environment.nativeConnection, taskQueue: own, scriptTimeoutMs: 1_000, effects: [] }));
    let leaves = await serve();
    const workers = [await workflowsOf(queue, await loadWorkflowBundle()), await activitiesOf(queue, "deliverInOrder", () => leaves())];
    try {
      const program = await boundarySequence("message", false, ["H1", ["M"]]);
      assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "first", label: null, digest: "first", program }));
      assert.equal((await processes.start({ workflowId, program, config, population: { population: queue, deploymentId: 1 },
        start: { kind: "start", commandId: "start", instanceId: "one", variables: [] } })).outcome, "committed");
      await seen("its wait in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === 1, 20_000);
      // The registry knows of the wait before the instance heard so, and that word would leave a Task open once its Worker goes.
      await seen("the instance at rest", async () => (await environment.client.workflow.getHandle(workflowId).describe()).raw,
        ({ pendingWorkflowTask, pendingActivities }) => pendingWorkflowTask == null && (pendingActivities ?? []).length === 0, 20_000);

      publish(population, "m1", "M", "executionsOnly");
      const over = minuteOver(context, queue, "deliverInOrder");
      over.catch(() => undefined);
      // Well past the two seconds after which it would be named, and within the first attempt.
      for (let second = 0; second < 15; second += 1) await pause();
      assert.deepEqual(await nameIn(population), [], "the first attempt may still succeed");
      await over;
      assert.deepEqual(await named(context, population), { asked: "delivery", workflowId, others: 0, message: { deploymentId: 1, messageId: "M" } });

      leaves = await serve();
      assert.deepEqual((await answerOf(context, population, "m1")).map(({ kind }) => kind), ["delivered"]);
      assert.deepEqual((await population.standing()).stands, []);
      const { view } = await processes.hostView(workflowId);
      assert.equal(view?.openWaits.filter((wait) => wait.id.elementId === "OnH1M").length, 1, "it took the Message once");
    } finally {
      await Promise.all([leaves(), ...workers.map((leave) => leave())]);
    }
  });

  for (const terminated of [false, true]) {
    test(terminated ? "loses its start alone when it is terminated before its first Workflow Task ended, and the next Message starts another"
      : "is named with the Message that starts it, and starts once a release can begin it", { timeout: limitMs }, async (context) => {
      const queue = `unconfirmed-unstartable-${randomUUID()}`;
      const population = await createdPopulation(environment.client, queue, queue, config);
      let leaves = await workflowsOf(queue, await loadWorkflowBundle());
      const activities = await activitiesOf(queue, "startPopulation", () => leaves());
      try {
        const program = await startedBy("message", "N");
        assert.ok("deploymentId" in await population.registerDeployment({ deploymentRequestId: "first", label: null, digest: "first", program }));
        publish(population, "m1", "N", "any");
        await minuteOver(context, queue, "startPopulation");

        leaves = await workflowsOf(queue, unfit);
        const { workflowId, ...told } = await named(context, population);
        assert.deepEqual(told, { asked: "start", others: 0, message: { deploymentId: 1, messageId: "N" } });
        const events = await seen("a failed Task of the instance", () => eventsOf(workflowId), (held) => held.some((event) => event.workflowTaskFailedEventAttributes != null), 20_000);
        assert.ok(events.every((event) => event.workflowTaskCompletedEventAttributes == null), "it began nothing");
        await leaves();

        if (terminated) await environment.client.workflow.getHandle(workflowId).terminate("no release can begin it");
        leaves = await workflowsOf(queue, await loadWorkflowBundle());
        const entries = await answerOf(context, population, "m1");
        const { instanceId } = entries[0]!;
        assert.deepEqual(entries.map(({ kind, code, deploymentId }) => [kind, code ?? deploymentId]), [terminated ? ["failed", "workflow-closed"] : ["started", 1]]);
        assert.deepEqual((await population.standing()).stands, []);
        let begun = instanceId;
        if (terminated) {
          publish(population, "m2", "N", "any");
          const next = await answerOf(context, population, "m2");
          assert.deepEqual(next.map(({ kind }) => kind), ["started"]);
          begun = next[0]!.instanceId;
        }
        assert.equal(processInstanceWorkflowId(queue, begun!) === workflowId, !terminated, "the one that was named, or another once that was terminated");
        await seen("the instance at its task", () => new ProcessClient(environment.client, queue).hostView(processInstanceWorkflowId(queue, begun!)), hasUserTask("Started"), 20_000);
      } finally {
        await Promise.all([leaves(), activities()]);
      }
    });
  }
});
