/**
 * A trial, on a branch that never lands: a Worker that asks for a verdict on a Run's program before the SDK builds the
 * Workflow. The test Worker overrides the SDK's `createWorkflow` and waits there; no admission service takes part. Each case
 * prints one line that begins with TRIAL, with its times and the Run's Events, and asserts only what the decision needs. A case
 * that fails prints its line too.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { cpus } from "node:os";
import { fileURLToPath } from "node:url";
import { after, before, describe, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Runtime, Worker, bundleWorkflowCode, type WorkflowBundle } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { flows, model, user } from "./fixtures/service-tasks.ts";

type Codec = import("@temporalio/worker/lib/workflow-codec-runner").WorkflowCodecRunner;
type Activation = Parameters<import("@temporalio/worker/lib/workflow/interface").Workflow["activate"]>[0];
type Init = NonNullable<NonNullable<Activation["jobs"]>[number]["initializeWorkflow"]>;

const { workflowType } = await import(new URL("../dist/host-contract.js", import.meta.url).href) as typeof import("../src/host-contract.ts");
const { recordedAnswerQuery } = await import(new URL("../dist/protocol.js", import.meta.url).href) as typeof import("../src/protocol.ts");
/** The code of `fixtures/refusing-workflows.ts`, which only the Workflow bundle loads. */
const refusedCode = "trial.refused";

const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
const firstStart: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };
const began = performance.now();
const since = (from: number): number => Math.round(performance.now() - from);

/** What a case found out so far; its one line is printed however it ends. */
type Found = Record<string, unknown>;
const short = (error: unknown): string => {
  const cause = error instanceof Error && error.cause !== undefined ? ` <- ${String(error.cause)}` : "";
  return `${String(error)}${cause}`.replaceAll("\n", " ").slice(0, 300);
};
async function trial(name: string, work: (found: Found) => Promise<void>): Promise<void> {
  const from = performance.now();
  const found: Found = {};
  try {
    await work(found);
  } catch (error) {
    found["SURPRISE"] = short(error);
    throw error;
  } finally {
    console.log(`TRIAL ${name} ${JSON.stringify({ tookMs: since(from), ...found })}`);
  }
}

/** What `work` came to within `ms`, in words, with its time; it never throws. */
async function within<T>(ms: number, work: Promise<T>): Promise<Readonly<{ ms: number; came: unknown }>> {
  const from = performance.now();
  const ended = new AbortController();
  try {
    const nothing = delay(ms, "nothing in time", { signal: ended.signal });
    nothing.catch(() => undefined);
    const came = await Promise.race([work, nothing]);
    return { ms: since(from), came };
  } catch (error) {
    return { ms: since(from), came: short(error) };
  } finally {
    ended.abort();
  }
}

async function until(label: string, ms: number, done: () => Promise<boolean> | boolean): Promise<void> {
  for (const stop = Date.now() + ms; !await done(); await delay(50)) if (Date.now() > stop) throw new Error(`${label} not reached within ${String(ms)} ms`);
}

/** One building of a Workflow, as the Worker sees it before the Workflow exists. */
interface Build {
  readonly worker: string;
  readonly workflowId: string;
  readonly runId: string;
  /** The kind of the Run, `start` or `continue`. */
  readonly kind: string;
  readonly replaying: boolean;
  readonly taskTimeoutS: number;
  readonly atMs: number;
  /** Aborted once the Worker is told to stop. */
  readonly stopping: AbortSignal;
}
/** Waits for the verdict; a throw fails the Workflow Task before the Workflow exists. */
type Verdict = (build: Build) => Promise<void>;

interface Serving {
  readonly builds: readonly Build[];
  /** Tells the Worker to stop and waits until it has, for 25 s at most. */
  readonly stop: () => Promise<void>;
  readonly state: () => string;
}

let environment: TestWorkflowEnvironment;
let refusing: WorkflowBundle;
let admitting: WorkflowBundle;

async function serve(worker: string, taskQueue: string, workflowBundle: WorkflowBundle, verdict: Verdict = async () => undefined): Promise<Serving> {
  const builds: Build[] = [];
  const stopping = new AbortController();
  class AskingWorker extends Worker {
    protected override async createWorkflow(activation: Activation, init: Init, codec: Codec) {
      const [first] = init.arguments ?? [];
      if (init.workflowType === workflowType && first?.data != null) {
        const build: Build = {
          worker, workflowId: init.workflowId ?? "", runId: activation.runId ?? "", replaying: activation.isReplaying ?? false,
          kind: (JSON.parse(Buffer.from(first.data).toString()) as { readonly kind: string }).kind,
          taskTimeoutS: Number(init.workflowTaskTimeout?.seconds ?? 0), atMs: since(began), stopping: stopping.signal,
        };
        builds.push(build);
        await verdict(build);
        // The second argument stands for the verdict; today's Workflow does not read it, and no history may hold it.
        init.arguments = [first, { metadata: { encoding: Buffer.from("json/plain") }, data: Buffer.from("{}") }] as NonNullable<Init["arguments"]>;
      }
      // The declaration asks for the protobuf class, which only `@temporalio/proto` names, no dependency of this package.
      return super.createWorkflow(activation as never, init as never, codec);
    }

    override shutdown(): void {
      super.shutdown();
      stopping.abort();
    }
  }
  const serving = await AskingWorker.create({
    connection: environment.nativeConnection, taskQueue, identity: worker, workflowBundle,
    activities: { ...createHostActivities({ effects: async () => ({ kind: EffectResultKind.TechnicalFailure }), scriptTimeoutMs: 1_000 }) },
  });
  let state = "running";
  const run = serving.run().then(() => { state = "ended"; }, (error: unknown) => { state = `failed: ${short(error)}`; });
  return {
    builds, state: () => state,
    stop: async () => {
      if (serving.getState() === "RUNNING") serving.shutdown();
      await Promise.race([run, delay(25_000, undefined, { ref: false })]);
    },
  };
}

const handle = (id: string, runId?: string) => environment.client.workflow.getHandle(id, runId);
const statusOf = async (id: string): Promise<string> => (await handle(id).describe()).status.name;
/** The attempt of the Workflow Task under way or awaited, `null` without one. */
const attemptOf = async (id: string): Promise<number | null> => (await handle(id).describe()).raw.pendingWorkflowTask?.attempt ?? null;

/** The Events of the chain's current Run, each with its seconds since the Run began and what a failed Workflow Task says. */
async function eventsOf(id: string): Promise<readonly string[]> {
  const events = (await handle(id).fetchHistory()).events ?? [];
  const ms = (event: (typeof events)[number]): number => Number(event.eventTime?.seconds ?? 0) * 1_000 + (event.eventTime?.nanos ?? 0) / 1e6;
  const from = events[0] === undefined ? 0 : ms(events[0]);
  return events.map((event) => {
    const kind = Object.keys(event).find((key) => key.endsWith("EventAttributes") && (event as unknown as Record<string, unknown>)[key] != null)?.replace("EventAttributes", "") ?? "unknown";
    const failure = event.workflowTaskFailedEventAttributes;
    const timedOut = event.workflowTaskTimedOutEventAttributes;
    const more = failure != null ? `(cause ${String(failure.cause)}: ${(failure.failure?.message ?? "").slice(0, 80)})` : timedOut != null ? `(type ${String(timedOut.timeoutType)})` : "";
    return `${kind.replace("workflowExecution", "").replace("workflowTask", "task")}${more}@${((ms(event) - from) / 1_000).toFixed(1)}`;
  });
}
/** How many arguments the history keeps of the start: the verdict must not be among them. */
const argumentsKept = async (id: string): Promise<number> =>
  (await handle(id).fetchHistory()).events?.[0]?.workflowExecutionStartedEventAttributes?.input?.payloads?.length ?? 0;

/** Two User Tasks in a row. */
const twoTasks = (): Promise<JsonValue> => model(user("T"), user("U"), flows(["Start", "T"], ["T", "U"], ["U", "End"]));
const finish = async (processes: ProcessClient, id: string, tasks: readonly string[]): Promise<readonly string[]> => {
  const answers = [];
  for (const task of tasks) answers.push((await processes.command(id, completeTask(`complete-${task}`, task, 1))).outcome);
  return answers;
};
const buildsOf = (serving: Serving, id: string) => serving.builds.filter((build) => build.workflowId === id).map(({ kind, replaying, atMs }) => ({ kind, replaying, atMs }));

before(async () => {
  Runtime.install({ telemetryOptions: { logging: { filter: "WARN", forward: {} } }, logger: new DefaultLogger("WARN", ({ level, message, meta }) => {
    console.log(`LOGGED ${String(since(began))} ${level} ${message} ${String(meta?.["error"] ?? "")}`.replaceAll("\n", " ").slice(0, 260));
  }) });
  environment = await createCachedLocalEnvironment({ identity: "verdict-trial",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  [admitting, refusing] = await Promise.all([loadWorkflowBundle(), bundleWorkflowCode({
    workflowsPath: fileURLToPath(new URL("fixtures/refusing-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") })]);
  console.log(`TRIAL 0 machine ${JSON.stringify({ processor: cpus()[0]?.model, processors: cpus().length, node: process.version, readyMs: since(began) })}`);
}, { timeout: 90_000 });
after(async () => { await environment.teardown(); }, { timeout: 20_000 });

// The two waits run side by side, each with a queue and a Worker of its own, so that the file keeps within its time.
describe("a slow verdict", { concurrency: true }, () => {
  test("1: a verdict after 12 s at a start with its Update", { timeout: 60_000 }, () => trial("1 verdict after 12 s", async (found) => {
    const queue = `slow12-${randomUUID()}`;
    const processes = new ProcessClient(environment.client, queue);
    const id = `slow12-${randomUUID()}`;
    const serving = await serve("one", queue, admitting, async () => { await delay(12_000); });
    try {
      const from = performance.now();
      const answer = await within(45_000, processes.start({ workflowId: id, program: await twoTasks(), config, start: firstStart }));
      const events = await eventsOf(id);
      Object.assign(found, { start: answer, sinceMs: since(from), taskTimeoutS: serving.builds[0]?.taskTimeoutS, builds: buildsOf(serving, id), events, argumentsKept: await argumentsKept(id) });
      assert.equal((answer.came as { readonly outcome?: string }).outcome, "committed");
      assert.deepEqual(events.filter((event) => /^task(?:Failed|TimedOut)/u.test(event)), []);
      assert.equal(found["argumentsKept"], 1);
      found["finished"] = await finish(processes, id, ["T", "U"]);
      assert.equal((await processes.result(id)).kind, ResultKind.Ended);
    } finally {
      await serving.stop();
    }
  }));

  test("2: a verdict after 35 s, past the time of the Workflow Task", { timeout: 90_000 }, () => trial("2 verdict after 35 s", async (found) => {
    const queue = `slow35-${randomUUID()}`;
    const processes = new ProcessClient(environment.client, queue);
    const id = `slow35-${randomUUID()}`;
    const program = await twoTasks();
    let slowOnes = 0;
    // As with a service that keeps its answers: the first building waits, a later one is answered at once.
    const serving = await serve("two", queue, admitting, async ({ workflowId }) => {
      if (workflowId !== id) return;
      slowOnes += 1;
      if (slowOnes === 1) await delay(35_000);
    });
    try {
      const from = performance.now();
      let over = false;
      const slow = within(75_000, processes.start({ workflowId: id, program, config, start: firstStart })).finally(() => { over = true; });
      await until("the slow building", 10_000, () => slowOnes === 1);
      const others: { atMs: number; startMs: number; restMs: number }[] = [];
      const attempts: (readonly [number, number | null])[] = [];
      while (!over) {
        const other = `beside-${randomUUID()}`;
        const at = performance.now();
        const started = await processes.start({ workflowId: other, program, config, start: firstStart });
        const startMs = since(at);
        assert.equal(started.outcome, "committed");
        assert.deepEqual(await finish(processes, other, ["T", "U"]), ["committed", "committed"]);
        others.push({ atMs: since(from), startMs, restMs: since(at) - startMs });
        attempts.push([since(from), await attemptOf(id)]);
        await Promise.race([slow, delay(3_000)]);
      }
      const answer = await slow;
      Object.assign(found, { start: answer, sinceMs: since(from), attempts, others, events: await eventsOf(id), builds: buildsOf(serving, id), worker: serving.state() });
      // Whatever its caller was told, the instance has to be there and to go on.
      await until("the instance's first Task", 30_000, async () => (await eventsOf(id)).some((event) => event.startsWith("taskCompleted")));
      found["finished"] = await finish(processes, id, ["T", "U"]);
      found["eventsAtEnd"] = await eventsOf(id);
      assert.deepEqual(found["finished"], ["committed", "committed"]);
      assert.equal((await processes.result(id)).kind, ResultKind.Ended);
      await replayClosedRuns(id, await chainHistories(environment.client, id));
      found["replayed"] = true;
      assert.ok(others.every(({ startMs, restMs }) => startMs + restMs < 10_000), "other instances of the Worker went on");
    } finally {
      await serving.stop();
    }
  }));
});

test("3: a release that refuses the program of a running first Run", { timeout: 60_000 }, () => trial("3 refused while it runs", async (found) => {
  const program = await twoTasks();
  /** Starts instances under an admitting Worker, gives them to `next`, and tells what one more Workflow Task did to them. */
  const handedOver = async (label: string, verdict: Verdict): Promise<void> => {
    const queue = `refused-${label}-${randomUUID()}`;
    const processes = new ProcessClient(environment.client, queue);
    const [byUpdate, bySignal] = [`refused-${label}-update-${randomUUID()}`, `refused-${label}-signal-${randomUUID()}`];
    const old = await serve(`old-${label}`, queue, admitting);
    try {
      for (const id of [byUpdate, bySignal]) assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
    } finally {
      await old.stop();
    }
    const strict = await serve(`strict-${label}`, queue, refusing, verdict);
    let command;
    try {
      await handle(bySignal).signal("trialNudge");
      command = within(12_000, processes.command(byUpdate, completeTask("complete-T", "T", 1)));
      await until("a second building", 10_000, () => strict.builds.length >= 2).catch(() => undefined);
      await delay(4_000);
      const told = [];
      for (const [by, id] of [["update", byUpdate], ["signal", bySignal]] as const) {
        told.push({ by, status: await statusOf(id), attempt: await attemptOf(id), events: await eventsOf(id), builds: buildsOf(strict, id) });
      }
      found[label] = { instances: told, command: await command };
    } finally {
      await strict.stop();
    }
    if (label === "today") return;
    const again = await serve(`again-${label}`, queue, admitting);
    try {
      const repeated = await within(20_000, processes.command(byUpdate, completeTask("complete-T", "T", 1)));
      const finished = { update: await within(10_000, finish(processes, byUpdate, ["U"])), signal: await within(10_000, finish(processes, bySignal, ["T", "U"])) };
      found[`${label}AfterReturn`] = { repeated, finished, status: [await statusOf(byUpdate), await statusOf(bySignal)] };
      for (const id of [byUpdate, bySignal]) await until("its end", 5_000, async () => await statusOf(id) === "COMPLETED");
      assert.equal((await processes.result(byUpdate)).kind, ResultKind.Ended);
      assert.equal((await processes.result(bySignal)).kind, ResultKind.Ended);
    } finally {
      await again.stop();
    }
  };
  let asked = 0;
  // Today's result is what the trial asks the server for, so it is printed and not asserted.
  await Promise.all([handedOver("today", async () => undefined), handedOver("held", async ({ workflowId, runId, kind, replaying }) => {
    if (kind !== "start" || !replaying) return;
    asked += 1;
    if ((await handle(workflowId, runId).describe()).status.name === "RUNNING") throw new Error("trial: refused while it runs, so it is held");
  })]);
  found["askedTheServer"] = asked;
}));

test("4: a refused continued Run that an Update reached before its first Task", { timeout: 60_000 }, () => trial("4 refused continuation", async (found) => {
  const queue = `continued-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const id = `continued-${randomUUID()}`;
  let reached = false;
  const strict = await serve("strict", queue, admitting, async ({ kind }) => {
    if (kind !== "continue") return;
    // The first time long enough for the Update to arrive while nothing of the Run exists.
    if (!reached) { reached = true; await delay(2_500); }
    throw new Error("trial: refused continuation");
  });
  let command: Promise<Readonly<{ ms: number; came: unknown }>>;
  try {
    assert.equal((await processes.start({ workflowId: id, program: await twoTasks(), config: { ...config, historyEventBudget: 5 }, start: firstStart })).outcome, "committed");
    found["first"] = await within(10_000, processes.command(id, completeTask("complete-T", "T", 1)));
    await until("the continued Run", 15_000, () => reached);
    command = within(35_000, processes.command(id, completeTask("complete-U", "U", 1)));
    await delay(8_000);
    Object.assign(found, { held: { status: await statusOf(id), attempt: await attemptOf(id), events: await eventsOf(id), builds: buildsOf(strict, id) } });
  } finally {
    await strict.stop();
  }
  const from = performance.now();
  const next = await serve("next", queue, admitting);
  try {
    const answer = await command;
    Object.assign(found, { command: answer, afterReturnMs: since(from), builds: buildsOf(next, id) });
    if ((answer.came as { readonly outcome?: string }).outcome !== "committed") {
      found["repeated"] = await within(15_000, processes.command(id, completeTask("complete-U", "U", 1)));
    }
    await until("its end", 15_000, async () => await statusOf(id) === "COMPLETED");
    found["events"] = await eventsOf(id);
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  } finally {
    await next.stop();
  }
}));

test("6: a Worker stopped while it waits, and another that takes over", { timeout: 60_000 }, () => trial("6 stopped while it waits", async (found) => {
  const program = await twoTasks();
  const stopped = async (label: string, verdict: Verdict): Promise<void> => {
    const queue = `stopped-${label}-${randomUUID()}`;
    const processes = new ProcessClient(environment.client, queue);
    const id = `stopped-${label}-${randomUUID()}`;
    const waiting = await serve(`waiting-${label}`, queue, admitting, verdict);
    const start = within(50_000, processes.start({ workflowId: id, program, config, start: firstStart }));
    let second: Serving | undefined;
    try {
      await until("the wait", 10_000, () => waiting.builds.length === 1);
      second = await serve(`second-${label}`, queue, admitting);
      const from = performance.now();
      const ended = waiting.stop().then(() => since(from));
      const answered = start.then(() => since(from));
      found[label] = { firstEndedMs: await ended, answeredMs: await answered, start: await start, state: waiting.state(),
        builds: [...waiting.builds, ...second.builds].map(({ worker, atMs }) => [worker, atMs]), events: await eventsOf(id) };
      assert.equal(((await start).came as { readonly outcome?: string }).outcome, "committed");
      assert.equal(waiting.state(), "ended");
    } finally {
      await waiting.stop();
      await second?.stop();
    }
  };
  await Promise.all([
    stopped("waitEnds", async ({ stopping }) => { await delay(40_000, undefined, { signal: stopping }); }),
    stopped("waitGoesOn", async () => { await delay(10_000); }),
  ]);
}));

test("7: 40 Runs that wait at once, and an ordinary instance of the same Worker", { timeout: 50_000 }, () => trial("7 forty waiting", async (found) => {
  const queue = `crowd-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const program = await twoTasks();
  const crowd = Array.from({ length: 40 }, (_, index) => `crowd-${String(index)}-${randomUUID()}`);
  const waits = new Set(crowd);
  const serving = await serve("crowded", queue, admitting, async ({ workflowId }) => { if (waits.has(workflowId)) await delay(8_000); });
  try {
    const cached = `cached-${randomUUID()}`;
    const alone = `alone-${randomUUID()}`;
    const from = performance.now();
    for (const id of [cached, alone]) assert.equal((await processes.start({ workflowId: id, program, config, start: firstStart })).outcome, "committed");
    found["ordinaryStartsMs"] = since(from);
    found["ordinaryCommand"] = (await within(20_000, processes.command(alone, completeTask("complete-T", "T", 1)))).ms;
    const crowded = performance.now();
    const answers = crowd.map((id) => within(40_000, processes.start({ workflowId: id, program, config, start: firstStart })));
    await delay(1_500);
    const waiting = serving.builds.filter(({ workflowId }) => waits.has(workflowId)).length;
    const [command, start] = await Promise.all([
      within(30_000, processes.command(cached, completeTask("complete-T", "T", 1))),
      within(30_000, processes.start({ workflowId: `beside-${randomUUID()}`, program, config, start: firstStart })),
    ]);
    const all = await Promise.all(answers);
    const times = all.map(({ ms }) => ms).sort((left, right) => left - right);
    const committed = all.filter(({ came }) => (came as { readonly outcome?: string }).outcome === "committed").length;
    Object.assign(found, { waitingAfter1500: waiting, commandToCached: command, newStart: start, crowdMs: [times[0], times[20], times.at(-1)], committed, allMs: since(crowded),
      failedTasks: (await Promise.all(crowd.slice(0, 5).map(eventsOf))).flat().filter((event) => /^task(?:Failed|TimedOut)/u.test(event)) });
    assert.equal(committed, 40);
  } finally {
    await serving.stop();
  }
}));

test("5: a Query to a refused, closed start", { timeout: 30_000 }, () => trial("5 closed refused start", async (found) => {
  const queue = `closed-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const id = `closed-${randomUUID()}`;
  const first = await serve("refusing", queue, refusing);
  try {
    found["start"] = await within(15_000, processes.start({ workflowId: id, program: await twoTasks(), config, start: firstStart }));
    assert.deepEqual([(found["start"] as { readonly came: { readonly code?: string } }).came.code, await statusOf(id)], [refusedCode, "COMPLETED"]);
  } finally {
    await first.stop();
  }
  // The Worker that holds a running Run has to answer for a closed one.
  const statuses: string[] = [];
  const second = await serve("holding", queue, refusing, async ({ workflowId, runId, kind, replaying }) => {
    if (kind !== "start" || !replaying) return;
    const status = (await handle(workflowId, runId).describe()).status.name;
    statuses.push(status);
    if (status === "RUNNING") throw new Error("trial: refused while it runs, so it is held");
  });
  try {
    const answer = await within(15_000, handle(id).query(recordedAnswerQuery, "nobody", 0));
    Object.assign(found, { query: answer, statuses, builds: buildsOf(second, id), events: await eventsOf(id) });
    assert.equal(typeof answer.came, "object", "the Query is answered with a page");
  } finally {
    await second.stop();
  }
}));
