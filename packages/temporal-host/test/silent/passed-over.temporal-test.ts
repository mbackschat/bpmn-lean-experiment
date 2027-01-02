/**
 * A Signal that an instance throws, on the pinned server, while instances that may wait for it do not answer: one that no
 * Worker can replay, whose Query fails at once, and two whose Worker takes everything and never answers, so that the call runs
 * out of its time. Of these one is at rest, so that the server hands the Worker each Query by itself. The other has a Workflow
 * Task open: the server holds one Query until that Task is given out anew, and refuses the next with RESOURCE_EXHAUSTED
 * (`queryworkflow/api.go`, `history.MaxBufferedQueryCount` 1), which says nothing of the instance either. The healthy ones get
 * the Signal, the others are passed over and named, and the population goes on
 * (`population-silent.ts`). The rules in detail, and Workers with too much to do, are simulated (`passed-over.test.ts`,
 * `population-attempt.test.ts`).
 *
 * The look gives an instance up after ten minutes. Here it does after ten seconds, by the seam `silenceLimit`, so this does not
 * show that a healthy instance which answers late, within the ten minutes, keeps the Signal, nor how many attempts ten minutes take.
 * An operator hears of the instance after a fifth of that time, so after two seconds here instead of two minutes.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";

import { Client, isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { PopulationStandCause } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { loadWorkflowBundle, workerParts } from "@bpmn-lean/temporal-host/worker";

import { startedBy, wireProgram } from "../fixtures/boundary-sequence.ts";
import { quiet } from "../fixtures/closed-receiver.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { published, whileSending } from "../fixtures/sent.ts";
import { flows, timer, user } from "../fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { EngineWorker } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { receiverUnansweredCode, silenceLimit } = await load("population-silent") as typeof import("../../src/population-silent.ts");
const { publicationQuery } = await load("protocol") as typeof import("../../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
/** Waits for the Signal `S` after a Timer: Core compares what a Workflow does with its history once a later Task follows (`unreplayable-workflows.ts`). */
const listening = await wireProgram("signal", ["S"], [`<bpmn:intermediateCatchEvent id="Tick">${timer("PT1S")}</bpmn:intermediateCatchEvent>`,
  `<bpmn:intermediateCatchEvent id="Heard"><bpmn:signalEventDefinition id="HeardD" signalRef="S"/></bpmn:intermediateCatchEvent>`, user("Next"),
  flows(["Start", "Tick"], ["Tick", "Heard"], ["Heard", "Next"], ["Next", "End"])].join(""));
/** The deployments of every population here, by their ordinals: 1, 2 and 3. */
const programs = [listening, await quiet("message"), await startedBy("message", "M")];

/** The gRPC statuses by which a call can tell that its time was over: the server's and that of Core's own transport. */
const [cancelled, deadlineExceeded] = [1, 4];

let environment: TestWorkflowEnvironment;
let unreplayable: WorkflowBundleWithSourceMap;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "passed-over",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
  unreplayable = await bundleOfRelease("unreplayable-workflows");
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

type Resolution = Readonly<{ kind: string; entries: readonly Readonly<{ kind: string; deploymentId?: number; target?: Readonly<{ processInstanceId: string }> }>[] }>;

/** Lets the release with `workflowBundle` serve `queue` while `work` goes on, without a cache, so that every Query replays its instance. */
async function releaseDuring(queue: string, workflowBundle: WorkflowBundleWithSourceMap, work: () => Promise<void>): Promise<void> {
  const connection = environment.nativeConnection;
  const { engine, waiting } = workerParts({ taskQueue: queue, effects: [], scriptTimeoutMs: 1_000 });
  const serving = await EngineWorker.create({ connection, ...engine, workflowBundle, maxCachedWorkflows: 0 });
  const answering = await Worker.create({ connection, ...waiting });
  await serving.runUntil(answering.runUntil(work));
}

/** What a Worker that hangs took of one Workflow: Queries by themselves, and Workflow Tasks. */
interface Taken {
  queries: number;
  tasks: number;
}

/** Takes every Workflow Task and Query on `queue` while `work` goes on, as a Worker that hangs does, and answers none; what it took, by Workflow ID. */
async function hangingDuring(context: TestContext, queue: string, work: () => Promise<void>): Promise<ReadonlyMap<string, Taken>> {
  const { client: { connection, workflowService, options: { namespace } } } = environment;
  const over = new AbortController();
  const taken = new Map<string, Taken>();
  const began = performance.now();
  const polling = (async () => {
    while (!over.signal.aborted) {
      // The server refuses a poll without a deadline, and answers one that found no task with an empty token.
      const { query, queries, workflowExecution, startedEventId, attempt } = await connection.withAbortSignal(over.signal, () => connection.withDeadline(Date.now() + 30_000, () =>
        workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue }, identity: "hangs" })));
      const after = `after ${String(Math.round(performance.now() - began))} ms the Worker that hangs took`;
      const workflowId = workflowExecution?.workflowId ?? "";
      if (workflowId === "") {
        context.diagnostic(`${after} nothing`);
        continue;
      }
      const inTask = Object.keys(queries ?? {}).length;
      context.diagnostic(`${after} ${query == null ? `a Task (started Event ${String(startedEventId)}, attempt ${String(attempt)}) with ${String(inTask)} Queries` : "a Query"} of ${workflowId}`);
      const before = taken.get(workflowId) ?? { queries: 0, tasks: 0 };
      taken.set(workflowId, query == null ? { ...before, tasks: before.tasks + 1 } : { ...before, queries: before.queries + 1 });
    }
  })().catch((error: unknown) => { if (!over.signal.aborted) throw error; });
  try {
    await Promise.race([work(), polling.then(() => assert.fail("nobody polls any more"))]);
  } finally {
    over.abort();
    await polling;
  }
  return taken;
}

/** Those served on a queue of their own, on which nobody but a Worker that hangs polls later: one at rest, and one with a Workflow Task open. */
const hanging: readonly string[] = ["hangs", "busy"];

/** A population in which the instances `names`, by their Process instance identifiers, wait for `S`; those of `hanging` are served on `hangingQueue`. */
async function listened(...names: readonly string[]) {
  const id = randomUUID();
  // The population is not named `silent`: the fixture's release could not run its ingress either.
  const [queue, name] = [`passed-over-${id}`, `passed-over-${id}`];
  const hangingQueue = `${queue}-hangs`;
  const chains = new Map(names.map((instanceId) => [instanceId, `passed-over-${instanceId}-${id}`]));
  const population = await createdPopulation(environment.client, queue, name, config);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (const [index, program] of programs.entries()) {
      const deployed = await population.registerDeployment({ deploymentRequestId: String(index), label: null, digest: String(index), program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
    }
    const begin = async (instances: readonly string[], processes: ProcessClient): Promise<void> => {
      for (const instanceId of instances) {
        const { outcome } = await processes.start({ workflowId: chains.get(instanceId)!, program: listening, config, population: { population: name, deploymentId: 1 },
          start: { kind: "start", commandId: `start-${instanceId}`, instanceId, variables: [] } });
        assert.equal(outcome, "committed");
      }
    };
    await begin(names.filter((instanceId) => !hanging.includes(instanceId)), new ProcessClient(environment.client, queue));
    const allAtRest = async (): Promise<void> => {
      // The registrations count and not the waits: the Worker that makes them ends here.
      await until("the waits of all in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === names.length);
      // The registry knows of a wait before the instance heard so, and that word would leave a Task open once its Worker ends. Beside an open Task a Query hangs, also where no Worker can replay.
      for (const instanceId of names) {
        await until(`${instanceId} at rest`, async () => (await environment.client.workflow.getHandle(chains.get(instanceId)!).describe()).raw,
          ({ pendingWorkflowTask, pendingActivities }) => pendingWorkflowTask == null && (pendingActivities ?? []).length === 0);
      }
    };
    const later = names.filter((instanceId) => hanging.includes(instanceId));
    if (later.length === 0) return allAtRest();
    await servedBy(environment.nativeConnection, hangingQueue, [], async () => {
      await begin(later, new ProcessClient(environment.client, hangingQueue));
      await allAtRest();
    });
    // Any Temporal Signal opens a Task, also one that the instance does not know.
    if (names.includes("busy")) await environment.client.workflow.getHandle(chains.get("busy")!).signal("opensTask");
  });

  /** What the Message `messageName` did, once the population answers it, and after how many milliseconds, read once a second. */
  const publishes = async (commandId: string, messageName: string): Promise<readonly [Resolution, number]> => {
    const began = performance.now();
    const sending = published(population, { commandId, address: { name: messageName }, criteria: [], variables: [], mode: "any" });
    // Without a cache each reading replays the ingress, beside the instances whose time is measured here.
    const told = await whileSending(sending, until(`the answer of ${commandId}`, async () => {
      await new Promise((resolve) => setTimeout(resolve, 1_000));
      return population.result(commandId);
      // The rounds of a look beside Workers that never answer take 122 s by themselves; the limit of the test itself ends what hangs.
    }, ({ kind }) => kind === "settled", 160_000));
    assert.ok(told.kind === "settled" && "resolution" in told.answer, JSON.stringify(told));
    return [told.answer.resolution as unknown as Resolution, Math.round(performance.now() - began)];
  };
  /** Each look for a Signal's receivers that the ingress's history tells: how many attempts it took, and how long. */
  const looks = async (): Promise<readonly string[]> => {
    const { events } = await environment.client.workflow.getHandle(populationIngressWorkflowId(name)).fetchHistory();
    const atMs = (event: NonNullable<typeof events>[number]): number => Number(event.eventTime?.seconds ?? 0) * 1_000 + (event.eventTime?.nanos ?? 0) / 1_000_000;
    return (events ?? []).filter((event) => event.activityTaskScheduledEventAttributes?.activityType?.name === "readSnapshot").map((scheduled) => {
      const started = events?.find((event) => String(event.activityTaskStartedEventAttributes?.scheduledEventId) === String(scheduled.eventId));
      const ended = events?.find((event) => String(event.activityTaskCompletedEventAttributes?.scheduledEventId) === String(scheduled.eventId));
      return `${String(started?.activityTaskStartedEventAttributes?.attempt)} attempts, ${ended === undefined ? "not over" : `${String(Math.round(atMs(ended) - atMs(scheduled)))} ms`}`;
    });
  };
  const views = new ProcessClient(environment.client, queue);
  const wentOn = (instanceId: string): Promise<unknown> => until(`${instanceId} went on`, () => views.hostView(chains.get(instanceId)!), hasUserTask("Next"));
  return { queue, hangingQueue, chains, population, publishes, looks, wentOn };
}

/** How a Query of `workflowId` ends that is sent as the engine's Worker sends it, over its connection and without a limit of its own: after how long, and with which failures. */
async function asked(context: TestContext, what: string, workflowId: string): Promise<Readonly<{ tookMs: number; codes: readonly number[]; failed: boolean }>> {
  const client = new Client({ connection: environment.nativeConnection, namespace: environment.client.options.namespace });
  const began = performance.now();
  const failure: unknown = await client.workflow.getHandle(workflowId).query(publicationQuery, 0, 1).then(() => null, (error: unknown) => error);
  const tookMs = Math.round(performance.now() - began);
  const [codes, told]: [number[], string[]] = [[], []];
  for (let cause = failure; cause instanceof Error; cause = cause.cause) {
    const code = isGrpcServiceError(cause) ? cause.code : null;
    if (code !== null) codes.push(code);
    told.push(`${cause.name}${code === null ? "" : ` (gRPC ${String(code)})`}: ${cause.message.slice(0, 200)}`);
  }
  context.diagnostic(`a Query of ${what}: ${failure === null ? "answered" : "failed"} after ${String(tookMs)} ms${told.map((line) => `; ${line}`).join("")}`);
  return { tookMs, codes, failed: failure !== null };
}

/** Lets `work` go on while the look gives an instance up after ten seconds. */
async function impatient(work: () => Promise<void>): Promise<void> {
  const usual = silenceLimit.ms;
  silenceLimit.ms = 10_000;
  try {
    await work();
  } finally {
    silenceLimit.ms = usual;
  }
}

/** For whom alone the population of `world` says that it waits, by what the server shows of the ingress. */
async function toldWhile(context: TestContext, { population }: Awaited<ReturnType<typeof listened>>): Promise<string> {
  const began = performance.now();
  const stand = await until("the name of an instance it waits for", async () => {
    await new Promise((resolve) => setTimeout(resolve, 500));
    return (await population.standing()).stands.flatMap((one) => one.cause === PopulationStandCause.InstanceSilent ? [one] : [])[0];
  }, (one) => one?.others === 0, 90_000);
  context.diagnostic(`it names one that it waits for after ${String(Math.round(performance.now() - began))} ms`);
  return stand!.chain.workflowId;
}

const deliveredTo = ({ entries }: Resolution): readonly (string | undefined)[] =>
  entries.flatMap(({ kind, target }) => kind === "delivered" ? [target?.processInstanceId] : []).sort();

/** That the population takes a Message as if nothing had been. */
async function goesOn(context: TestContext, { publishes }: Awaited<ReturnType<typeof listened>>): Promise<void> {
  const [{ kind, entries }, tookMs] = await publishes("behind", "M");
  context.diagnostic(`a Message behind it is answered after ${String(tookMs)} ms`);
  assert.deepEqual([kind, entries.map((entry) => [entry.kind, entry.deploymentId])], ["fanOut", [["started", 3]]]);
}

test("a thrown Signal reaches the healthy instances beside one no Worker can replay, which is passed over and named, and the population goes on", { timeout: 170_000 }, async (context) => {
  const world = await listened("one", "silent", "two");
  await impatient(() => releaseDuring(world.queue, unreplayable, async () => {
    for (const [instanceId, workflowId] of world.chains) {
      const { failed, tookMs } = await asked(context, instanceId, workflowId);
      assert.equal(failed, instanceId === "silent");
      assert.ok(tookMs < 10_000, "a failure within a third of the time of a call came by itself");
    }
    const [[resolution, tookMs], named] = await Promise.all([world.publishes("throws", "N"), toldWhile(context, world)]);
    assert.equal(named, world.chains.get("silent"));
    context.diagnostic(`the Signal was thrown and everybody asked after ${String(tookMs)} ms; looks: ${(await world.looks()).join("; ")}`);
    assert.deepEqual(deliveredTo(resolution), ["one", "two"]);
    assert.ok(tookMs >= silenceLimit.ms, "not before the wait for it was over");
    for (const instanceId of ["one", "two"]) await world.wentOn(instanceId);
    const { notices: { failed }, stands } = await world.population.standing();
    assert.deepEqual([failed.map(({ code, count, receiver }) => [code, count, receiver]), stands],
      [[[receiverUnansweredCode, 1, { kind: "mayWait", processInstanceId: "silent" }]], []]);
    await goesOn(context, world);
  }));
  await releaseDuring(world.queue, await loadWorkflowBundle(), async () => {
    const { view } = await new ProcessClient(environment.client, world.queue).hostView(world.chains.get("silent")!);
    assert.deepEqual(view?.openWaits.map(({ id }) => id.elementId), ["Heard"], "it still waits for the Signal it missed");
  });
});

test("so it does beside two whose Worker never answers as well, at rest or with a Workflow Task open, of which nobody is told while the other one is named, and a call that runs out of its time tells so by its gRPC status", { timeout: 175_000 }, async (context) => {
  const world = await listened("one", "silent", "hangs", "busy", "two");
  const taken = await hangingDuring(context, world.hangingQueue, () => impatient(() => releaseDuring(world.queue, unreplayable, async () => {
    // Beside the one of `busy` the server takes no Query of the look's first round.
    const direct = Promise.all(hanging.map((instanceId) => asked(context, instanceId, world.chains.get(instanceId)!)));
    const [[resolution, tookMs], named] = await Promise.all([world.publishes("throws", "N"), toldWhile(context, world)]);
    // Of the others only their time ran out, or the server had no room, which a healthy one behind a slow Worker shows too.
    assert.equal(named, world.chains.get("silent"));
    context.diagnostic(`the Signal was thrown and everybody asked after ${String(tookMs)} ms; looks: ${(await world.looks()).join("; ")}`);
    assert.deepEqual(deliveredTo(resolution), ["one", "two"]);
    const { notices: { failed } } = await world.population.standing();
    assert.deepEqual(failed.map(({ code, count, receiver }) => [code, count, receiver.kind]), [[receiverUnansweredCode, 3, "mayWait"]]);
    for (const ranOut of await direct) {
      assert.ok(ranOut.failed && ranOut.tookMs >= 20_000, "it hung");
      assert.equal(ranOut.codes.length, 1);
      assert.ok([cancelled, deadlineExceeded].includes(ranOut.codes[0]!), `gRPC ${String(ranOut.codes[0])}`);
    }
    await goesOn(context, world);
  })));
  const [atRest, atWork] = hanging.map((instanceId) => taken.get(world.chains.get(instanceId)!));
  assert.ok(atRest !== undefined && atRest.queries >= 2 && atRest.tasks === 0, `at rest, and asked by the test and by the look: ${JSON.stringify(atRest)}`);
  // The server keeps a Query for the Task that is open. Whether one still waits when that Task is handed out again is chance, and the Query sent above ran out of its time.
  assert.ok(atWork !== undefined && atWork.tasks >= 2 && atWork.queries === 0, `asked while its Task was open: ${JSON.stringify(atWork)}`);
});
