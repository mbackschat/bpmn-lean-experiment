/**
 * What the pinned server and SDK do in two cases that the engine's rules for a silent instance rest on, read and not judged: each line
 * that begins with `READING` is an answer, and only what the test sets up itself is asserted.
 *
 * **A Worker that hangs.** Two engine Workers in processes of their own serve one queue. The main thread of one stands while the SDK's core
 * goes on, and it has instances in memory that wait for a Signal thrown then. The look has its real ten minutes, and the process that
 * hangs lives for less than three, so no instance can be passed over here: read is when each is heard.
 *
 * **A full line.** One Worker with four places for Workflow Tasks and six instances to rebuild, none of which gets done; and one with all its
 * places, in whose line an instance waits through several attempts at its Task and is asked at each.
 */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { once } from "node:events";
import { fileURLToPath } from "node:url";
import { after, before, test, type TestContext } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

import { Client, isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { loadWorkflowBundle, workerParts } from "@bpmn-lean/temporal-host/worker";

import type { JsonValue } from "../../src/port.ts";
import { signalThrower, wireProgram } from "../fixtures/boundary-sequence.ts";
import { completeTask, instanceId } from "../fixtures/capacity-journey.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { flows, model, user } from "../fixtures/service-tasks.ts";

const load = (name: string): Promise<unknown> => import(new URL(`../../dist/${name}.js`, import.meta.url).href);
const { EngineWorker } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { awaitsRebuild } = await load("rebuild-gate") as typeof import("../../src/rebuild-gate.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { publicationQuery } = await load("protocol") as typeof import("../../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const seconds = (ms: number): string => `${(ms / 1_000).toFixed(1)} s`;

type Built = (activation: Readonly<{ runId?: string | null }>, ...rest: unknown[]) => Promise<unknown>;
const sdk = Worker.prototype as unknown as { createWorkflow: Built };
const build = sdk.createWorkflow;
/** The Runs of this process whose building waits, and those whose building began. */
const held = new Map<string, Promise<void>>();
const built: string[] = [];

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "hung-and-full",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
  sdk.createWorkflow = async function (activation, ...rest) {
    built.push(activation.runId!);
    await held.get(activation.runId!);
    return build.call(this, activation, ...rest);
  };
}, { timeout: 60_000 });
after(async () => {
  sdk.createWorkflow = build;
  await environment.teardown();
}, { timeout: 60_000 });

/** Tells a line of the case `name`, with the time since `from`. */
const reader = (context: TestContext, name: string, from: () => number) => (line: string): void => {
  context.diagnostic(`READING ${name} +${seconds(performance.now() - from())}: ${line}`);
};

/** What `ask` brings within `ms`, in words, whatever comes of it. */
async function bounded(ask: Promise<unknown>, ms: number): Promise<string> {
  const from = performance.now();
  const over = new AbortController();
  const outcome = await Promise.race([
    ask.then(() => "answered", (error: unknown) => `failed (${told(error)})`),
    sleep(ms, "no answer", { signal: over.signal }).catch(() => "no answer"),
  ]);
  over.abort();
  return `${outcome} after ${seconds(performance.now() - from)}`;
}

function told(error: unknown): string {
  const parts: string[] = [];
  for (let cause = error; cause instanceof Error; cause = cause.cause) {
    parts.push(`${cause.name}${isGrpcServiceError(cause) ? ` gRPC ${String(cause.code)}` : ""}: ${cause.message.slice(0, 160)}`);
  }
  return parts.join("; ");
}

/** A Query of `workflowId` as the engine's look sends it, over a Worker's connection and without a limit of its own. */
const queried = (workflowId: string): Promise<string> =>
  bounded(new Client({ connection: environment.nativeConnection, namespace: environment.client.options.namespace })
    .workflow.getHandle(workflowId).query(publicationQuery, 0, 1), 90_000);

const pendingOf = async (workflowId: string) => (await environment.client.workflow.getHandle(workflowId).describe()).raw;
const taskStates = ["unspecified", "scheduled", "started"];
async function taskOf(workflowId: string): Promise<Readonly<{ state: string; attempt: number }>> {
  const { pendingWorkflowTask: task } = await pendingOf(workflowId);
  return task == null ? { state: "none", attempt: 0 } : { state: taskStates[task.state ?? 0]!, attempt: task.attempt ?? 0 };
}

const timeOf = (event: RunHistoryEvent): number => Number(event.eventTime?.seconds ?? 0) * 1_000 + (event.eventTime?.nanos ?? 0) / 1e6;
const eventsOf = async (workflowId: string): Promise<readonly RunHistoryEvent[]> =>
  ((await environment.client.workflow.getHandle(workflowId).fetchHistory()).events ?? []) as readonly RunHistoryEvent[];
/** Which Worker completed the last Workflow Task of `workflowId`, and so has it in memory. */
const holderOf = async (workflowId: string): Promise<string> =>
  (await eventsOf(workflowId)).findLast((event) => event.workflowTaskCompletedEventAttributes != null)?.workflowTaskCompletedEventAttributes?.identity ?? "nobody";

// A Worker that hangs.

const [stands, serves] = ["stands", "serves"];
/** The process that hangs lives for less than three minutes, the other one as long as this case may take. */
const [hangingMs, servingMs] = [165_000, 260_000];

async function engine(queue: string, identity: string, endsAfterMs: number) {
  const child = spawn(process.execPath, [fileURLToPath(new URL("../fixtures/standing-engine.ts", import.meta.url)),
    environment.address, environment.client.options.namespace, queue, identity, String(endsAfterMs)],
  { env: { PATH: process.env["PATH"] }, stdio: ["ignore", "pipe", "pipe", "ipc"] });
  let said = "";
  for (const stream of [child.stdout!, child.stderr!]) stream.setEncoding("utf8").on("data", (text: string) => { said += text; });
  const ended = once(child, "exit");
  const word = async (expected: string, withinMs: number): Promise<void> => {
    const [heard] = await Promise.race([once(child, "message"), ended.then(() => ["its end"]), sleep(withinMs, ["nothing"])]) as [unknown];
    assert.equal(heard, expected, said.slice(-2_000));
  };
  const lives = (): boolean => child.exitCode === null && child.signalCode === null;
  return {
    begun: () => word("serves", 60_000),
    stand: async (): Promise<void> => { child.send("stand"); await word("stands", 10_000); },
    lives, ended, said: () => said,
    end: async (): Promise<void> => { if (lives()) child.kill("SIGKILL"); await ended; },
  };
}

async function hung(context: TestContext): Promise<void> {
  let from = performance.now();
  const read = reader(context, "hung", () => from);
  const id = randomUUID();
  const [queue, name] = [`hung-${id}`, `hung-${id}`];
  const both = [await engine(queue, stands, hangingMs), await engine(queue, serves, servingMs)] as const;
  const [hanging, healthy] = both;
  try {
    await Promise.all(both.map((one) => one.begun()));
    const population = await createdPopulation(environment.client, queue, name, config);
    const processes = new ProcessClient(environment.client, queue);
    const deployed = async (label: string, program: JsonValue): Promise<number> => {
      const answer = await population.registerDeployment({ deploymentRequestId: label, label: null, digest: label, program });
      assert.ok("deploymentId" in answer, JSON.stringify(answer));
      return answer.deploymentId;
    };
    const catching = (event: "message" | "signal", elementId: string, reference: string): string =>
      `<bpmn:intermediateCatchEvent id="${elementId}"><bpmn:${event}EventDefinition id="${elementId}D" ${event}Ref="${reference}"/></bpmn:intermediateCatchEvent>`;
    /** Starts instances of what `programOf` gives until `wanted` of them are in the memory of `holder`, and answers these. */
    const heldBy = async (label: string, holder: string, wanted: number, programOf: (index: number) => Promise<JsonValue>, anew: boolean): Promise<readonly string[]> => {
      const found: string[] = [];
      let deploymentId = 0;
      for (let index = 0; found.length < wanted; index += 1) {
        assert.ok(index < 16, `${String(wanted)} of ${label} in the memory of ${holder}`);
        const program = await programOf(index);
        if (anew || index === 0) deploymentId = await deployed(`${label}-${String(index)}`, program);
        const workflowId = `${label}-${String(index)}-${id}`;
        const { outcome } = await processes.start({ workflowId, program, config, population: { population: name, deploymentId },
          start: { kind: "start", commandId: "start", instanceId: workflowId, variables: [] } });
        assert.equal(outcome, "committed");
        await until(`${workflowId} at rest`, () => pendingOf(workflowId), ({ pendingWorkflowTask, pendingActivities }) => pendingWorkflowTask == null && (pendingActivities ?? []).length === 0);
        if (await holderOf(workflowId) === holder) found.push(workflowId);
      }
      return found;
    };
    const listening = await wireProgram("signal", ["S"], [catching("signal", "Heard", "S"), user("Next"), flows(["Start", "Heard"], ["Heard", "Next"], ["Next", "End"])].join(""));
    // Each has Messages of its own, so that one of them reaches the instance meant and nobody else.
    const taking = (index: number): Promise<JsonValue> => {
      const names = [1, 2, 3].map((nth) => `M${String(index)}x${String(nth)}`);
      return wireProgram("message", names, [...names.map((message, nth) => catching("message", `Got${String(nth)}`, message)),
        flows(["Start", "Got0"], ["Got0", "Got1"], ["Got1", "Got2"], ["Got2", "End"])].join(""));
    };
    const resting = await model(user("U"), flows(["Start", "U"], ["U", "End"]));
    const thrower = await signalThrower("S");
    const inHung = await heldBy("listens", stands, 2, async () => listening, false);
    const asked = await heldBy("asked", stands, 2, async () => resting, false);
    const [taker] = await heldBy("takes", serves, 1, taking, true) as [string];
    const [sender] = await heldBy("throws", serves, 1, async () => thrower, false) as [string];
    const ingress = populationIngressWorkflowId(name);
    // The word that a registration is done may come after the first rest.
    await sleep(3_000);
    for (const workflowId of [ingress, ...inHung, ...asked, taker, sender]) {
      await until(`${workflowId} at rest`, () => pendingOf(workflowId), ({ pendingWorkflowTask, pendingActivities }) => pendingWorkflowTask == null && (pendingActivities ?? []).length === 0);
    }
    const holders = new Map<string, string>();
    for (const workflowId of [ingress, ...inHung, ...asked, taker, sender]) holders.set(workflowId, await holderOf(workflowId));
    // Setting up took a while, and an instance that lost its Worker's memory meanwhile would answer another question.
    for (const workflowId of [...inHung, ...asked]) assert.equal(holders.get(workflowId), stands);
    read(`it took ${seconds(performance.now() - from)} to set up; the ingress is in the memory of "${String(holders.get(ingress))}"`);

    await hanging.stand();
    from = performance.now();
    const fromEpoch = Date.now();
    const throwing = (): Promise<unknown> => processes.command(sender, { ...completeTask("throw", "Before", 1) as Record<string, JsonValue>, occurrence: { processInstanceId: sender, elementId: "Before", activation: 1 } });

    const over = new AbortController();
    /** What the server shows of the Activities under way, a line for each change. */
    const watching = async (what: string, workflowId: string): Promise<void> => {
      const last = new Map<string, string>();
      while (!over.signal.aborted) {
        const { pendingActivities } = await pendingOf(workflowId);
        const now = new Set<string>();
        for (const one of pendingActivities ?? []) {
          const activity = String(one.activityId);
          now.add(activity);
          const line = `${String(one.activityType?.name)} ${activity}, attempt ${String(one.attempt)}, ${["?", "scheduled", "started", "to be cancelled"][one.state ?? 0] ?? String(one.state)}, last had by "${one.lastWorkerIdentity ?? ""}", ` +
            `last failure: ${one.lastFailure?.message?.slice(0, 140) ?? "none"}${one.lastFailure?.timeoutFailureInfo == null ? "" : " (its time ran out)"}`;
          if (last.get(activity) !== line) read(`${what}: ${line}`);
          last.set(activity, line);
        }
        for (const activity of last.keys()) if (!now.has(activity)) { last.delete(activity); read(`${what}: Activity ${activity} is over`); }
        await sleep(500);
      }
    };
    /** Asks an instance out of the hanging Worker's memory again and again, which the look does not ask. */
    const asking = async (workflowId: string, index: number): Promise<void> => {
      for (let nth = 1; hanging.lives() && !over.signal.aborted && nth <= 8; nth += 1) {
        read(`Query ${String(nth)} of instance ${String(index)} in the memory of the one that hangs: ${await queried(workflowId)}`);
        await sleep(3_000);
      }
    };
    const index = Number(/^takes-(\d+)-/u.exec(taker)![1]);
    const sentMs: number[] = [];
    const send = (nth: number): void => {
      sentMs.push(Date.now());
      read(`Message ${String(nth)} is sent`);
      // When it arrived the instance's history tells; its caller may hear earlier that the population stands.
      population.command("publish", { commandId: `m${String(nth)}`, address: { name: `M${String(index)}x${String(nth)}` }, criteria: [], variables: [], mode: "any" })
        .then(() => { read(`the caller of Message ${String(nth)} has an answer`); }, (error: unknown) => { read(`the caller of Message ${String(nth)}: ${told(error)}`); });
    };
    /** When Updates of a kind reached `workflowId` since the one hangs, by the server's clock. */
    const reached = async (workflowId: string): Promise<readonly number[]> => (await eventsOf(workflowId)).flatMap((event) => {
      const updateId = event.workflowExecutionUpdateAcceptedEventAttributes?.acceptedRequest?.meta?.updateId;
      return updateId?.startsWith("deliver") === true && timeOf(event) >= fromEpoch ? [timeOf(event) - fromEpoch] : [];
    });
    const watches = [watching("the ingress", ingress), watching("the thrower", sender), ...asked.map(asking)]
      .map((watch) => watch.catch((error: unknown) => { read(`a watch ended: ${told(error)}`); }));
    void bounded(throwing(), 30_000).then((outcome) => { read(`the step that throws the Signal: ${outcome}`); });
    await sleep(5_000);
    send(1);
    await sleep(55_000);
    send(2);
    while (hanging.lives()) await sleep(500);
    read("the one that hung ended");
    await sleep(2_000);
    send(3);
    const until30 = performance.now() + 30_000;
    while (performance.now() < until30 && (await reached(taker)).length < 3) await sleep(1_000);
    over.abort();
    await Promise.all(watches);

    /** What happened to `workflowId` since the one hangs. */
    const tell = async (what: string, workflowId: string): Promise<void> => {
      const lines = (await eventsOf(workflowId)).filter((event) => timeOf(event) >= fromEpoch).flatMap((event) => {
        const at = seconds(timeOf(event) - fromEpoch);
        const { workflowTaskScheduledEventAttributes: scheduled, workflowTaskStartedEventAttributes: begun, workflowTaskCompletedEventAttributes: done, workflowTaskTimedOutEventAttributes: late,
          workflowExecutionUpdateAcceptedEventAttributes: update, activityTaskStartedEventAttributes: activity } = event;
        if (scheduled != null) return [`${at} Task on ${scheduled.taskQueue?.kind === 2 ? "a Worker's own" : "the shared"} queue`];
        if (begun != null) return [`${at} taken by ${String(begun.identity)}`];
        if (done != null) return [`${at} done by ${String(done.identity)}`];
        if (late != null) return [`${at} its time ran out (${["?", "start to close", "schedule to start"][late.timeoutType ?? 0] ?? String(late.timeoutType)})`];
        if (update != null) return [`${at} Update ${String(update.acceptedRequest?.meta?.updateId).slice(0, 30)}`];
        if (activity != null) return [`${at} an Activity ended or began for the last time by ${String(activity.identity)}, attempt ${String(activity.attempt)}`];
        return [];
      });
      for (let start = 0; start < Math.min(lines.length, 120); start += 12) read(`${what}: ${lines.slice(start, start + 12).join("; ")}`);
      if (lines.length > 120) read(`${what}: ${String(lines.length - 120)} more`);
    };
    for (const [nth, workflowId] of inHung.entries()) {
      const heard = await reached(workflowId);
      read(`listener ${String(nth)} of the one that hangs has the Signal ${heard.length === 0 ? "not by now" : `after ${seconds(heard[0]!)}`}`);
      await tell(`listener ${String(nth)}`, workflowId);
    }
    const arrived = await reached(taker);
    for (const [nth, sent] of sentMs.entries()) {
      read(`Message ${String(nth + 1)} reached its instance ${arrived[nth] === undefined ? "not by now" : `${seconds(arrived[nth]! + fromEpoch - sent)} after it was sent`}`);
    }
    await tell("the ingress", ingress);
    await tell("the thrower", sender);
    for (const line of healthy.said().split("\n").filter((one) => /passed over|did not answer/u.test(one)).slice(0, 10)) read(`the healthy Worker's log: ${line.slice(0, 300)}`);
  } finally {
    await Promise.all(both.map((one) => one.end()));
  }
}

// A full line.

/** The Task Queue of a Worker that is gone gives its Workflow Tasks back after ten seconds. */
const leftAloneMs = 12_000;

interface Chain { readonly id: string; readonly runId: string }

const started = async (client: ProcessClient, workflowId: string, program: JsonValue): Promise<void> => {
  const { outcome } = await client.start({ workflowId, program, config, start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  assert.equal(outcome, "committed");
};

/** `count` instances of one User Task on a queue of their own, which no Worker has in memory any more. */
async function cold(count: number) {
  const queue = `full-line-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const program = await model(user("U"), flows(["Start", "U"], ["U", "End"]));
  const chains: Chain[] = [];
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (let index = 0; index < count; index += 1) {
      const id = `waits-${randomUUID()}`;
      await started(client, id, program);
      chains.push({ id, runId: (await environment.client.workflow.getHandle(id).describe()).runId });
    }
    for (const { id } of chains) await until("the User Task", () => client.hostView(id), hasUserTask("U"));
  });
  await sleep(leftAloneMs);
  // Their first building does not count.
  for (const { runId } of chains) for (let at = built.indexOf(runId); at >= 0; at = built.indexOf(runId)) built.splice(at, 1);
  return { queue, client, program, chains };
}

/** Lets one engine Worker with nothing in memory serve `queue` while `work` goes on, in which no Run of `chains` gets built. */
async function heldUp(queue: string, chains: readonly Chain[], places: Partial<Parameters<typeof EngineWorker.create>[0]>, work: () => Promise<void>): Promise<void> {
  const { promise, resolve } = Promise.withResolvers<void>();
  for (const { runId } of chains) held.set(runId, promise);
  const worker = await EngineWorker.create({ connection: environment.nativeConnection, workflowBundle: await loadWorkflowBundle(),
    ...workerParts({ taskQueue: queue, effects: [], scriptTimeoutMs: 1_000 }).engine, ...places });
  const over = worker.run();
  try {
    await work();
  } finally {
    resolve();
    for (const { runId } of chains) held.delete(runId);
    if (worker.getState() === "RUNNING") worker.shutdown();
    await over;
  }
}

/** Gives a cold instance a Workflow Task: a Signal that its Workflow does not know. */
const wake = ({ id, runId }: Chain): Promise<void> => environment.client.workflow.getHandle(id, runId).signal("wake");
const isBuilt = ({ runId }: Chain) => until("its turn", async () => built.includes(runId), (value) => value, 20_000);

async function full(context: TestContext): Promise<void> {
  const { queue, client, program, chains } = await cold(7);
  const [woken, asked] = [chains.slice(0, 6), chains[6]!];
  let from = performance.now();
  const read = reader(context, "full", () => from);
  await heldUp(queue, woken, { maxConcurrentWorkflowTaskExecutions: 4, maxConcurrentWorkflowTaskPolls: 4 }, async () => {
    const warm = `warm-${randomUUID()}`;
    await started(client, warm, program);
    await until("the User Task", () => client.hostView(warm), hasUserTask("U"));
    await wake(woken[0]!);
    await isBuilt(woken[0]!);
    from = performance.now();
    for (const chain of woken.slice(1)) { await wake(chain); await sleep(300); }
    const showing = async (): Promise<void> => {
      for (let nth = 0; nth < 10; nth += 1) {
        await sleep(nth === 0 ? 3_000 : 10_000);
        const shown = await Promise.all(woken.map(async ({ id, runId }, index) => {
          const { state, attempt } = await taskOf(id);
          return `${String(index + 1)}: ${state}, attempt ${String(attempt)}, awaitsRebuild ${String(awaitsRebuild(id))}${built.includes(runId) ? ", had its turn" : ""}`;
        }));
        read(shown.join(" | "));
      }
    };
    const answering = async (): Promise<void> => {
      for (const pause of [8_000, 20_000, 20_000]) {
        await sleep(pause);
        read(`a Query of the instance in memory: ${await queried(warm)}`);
      }
    };
    const others = async (): Promise<void> => {
      await sleep(5_000);
      const query = queried(asked.id);
      await sleep(10_000);
      read(`awaitsRebuild of one that a Query alone asks: ${String(awaitsRebuild(asked.id))}`);
      read(`that Query: ${await query}`);
      read(`a new instance: ${await bounded(started(client, `new-${randomUUID()}`, program), 30_000)}`);
    };
    await Promise.all([showing(), answering(), others()].map((one) => one.catch((error: unknown) => { read(`it ended: ${told(error)}`); })));
  });
}

async function attempts(context: TestContext): Promise<void> {
  const { queue, chains } = await cold(5);
  const [ahead, last] = [chains.slice(0, 4), chains[4]!];
  let from = performance.now();
  const read = reader(context, "line", () => from);
  await heldUp(queue, chains, {}, async () => {
    await wake(ahead[0]!);
    await isBuilt(ahead[0]!);
    for (const chain of [...ahead.slice(1), last]) {
      await wake(chain);
      await until("a place in the line", async () => awaitsRebuild(chain.id), (value) => value, 20_000);
    }
    from = performance.now();
    // Each turn ahead lasts as long as a Task may, so the last one stands in the line for two minutes less what was before.
    for (let nth = 1; nth <= 4 && performance.now() - from < 100_000; nth += 1) {
      let task = await taskOf(last.id);
      while (task.attempt < nth && performance.now() - from < 100_000) { await sleep(500); task = await taskOf(last.id); }
      const before = `attempt ${String(task.attempt)}, ${task.state}, awaitsRebuild ${String(awaitsRebuild(last.id))}${built.includes(last.runId) ? ", had its turn" : ""}`;
      read(`a Query during ${before}: ${await queried(last.id)}`);
    }
  });
}

test("a Worker that hangs, and a line with more instances than places", { timeout: 290_000, concurrency: true }, async (context) => {
  await Promise.all([
    context.test("two Workers, of which one hangs with instances in memory that a Signal is for", { timeout: 280_000 }, hung),
    context.test("a Worker with four places and six instances to rebuild", { timeout: 200_000 }, full),
    context.test("one in the line through several attempts at its Task", { timeout: 200_000 }, attempts),
  ]);
});
