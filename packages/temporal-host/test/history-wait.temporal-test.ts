/**
 * A trial, on a branch that never lands, for the design by which an instance waits until Product 2 has stored its history: it
 * prints what the pinned server and the SDK do as `MEASURE` lines and asserts nothing about them. Its parts, each of which
 * ends by itself and hides no other: an Activity on a queue no Worker serves (d), the turn to leave beside a Timer each
 * second (e), a changed memo in the list (f), a Query of a Run that continued as new beside live instances (b), a deleted Run
 * (c), and the replay of Runs of 4,000 to 32,000 Events by a Worker that does not hold them (a), last since it is the longest.
 */
import { randomUUID } from "node:crypto";
import { cpus } from "node:os";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { Context } from "@temporalio/activity";
import { isGrpcServiceError } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Runtime, Worker, bundleWorkflowCode, type WorkflowBundle } from "@temporalio/worker";

import { PageKind, ProcessClient, Scheduling, type HostConfig, type JsonValue, type PublicationPage } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { asker, goOn, leaving, noted, type IntakeActivities, type LeavingReport } from "./fixtures/history-wait-workflows.ts";
import { flows, model, service, timer, user } from "./fixtures/service-tasks.ts";

const { RunKind, workflowType } = await import(new URL("../dist/host-contract.js", import.meta.url).href) as typeof import("../src/host-contract.ts");
/** The time of a Workflow Task in part a: the server's default of ten seconds, or longer. */
const taskTime = process.env["PROBE_TASK_TIME"] === "60s" ? "60s" : "10s";

const config: HostConfig = { scheduling: Scheduling.Durable, effectStartToCloseMs: 60_000, historyEventBudget: null };
const start: JsonValue = { kind: "start", commandId: "start", instanceId, variables: [] };

const measure = (name: string, figures: Readonly<Record<string, unknown>>): void => { console.log(`MEASURE ${name} ${JSON.stringify(figures)}`); };
const rounded = (ms: number): number => Math.round(ms * 10) / 10;
const spread = (all: readonly number[]) => {
  const sorted = [...all].sort((left, right) => left - right);
  return { n: sorted.length, median: sorted[Math.floor(sorted.length / 2)], max: sorted.at(-1) };
};

/** An error by its name, its gRPC status and the type of the server's detail, which alone tell a Run that is gone from other failures. */
function said(error: unknown): Readonly<Record<string, unknown>> {
  const cause = error instanceof Error && !isGrpcServiceError(error) ? error.cause : error;
  const outer = { name: error instanceof Error ? error.name : typeof error, message: String(error).slice(0, 220) };
  if (!isGrpcServiceError(cause)) return outer;
  const details = cause.metadata.get("grpc-status-details-bin").map((bytes) => Buffer.from(bytes).toString("latin1"));
  return { ...outer, code: cause.code, details: cause.details, types: details.flatMap((text) => text.match(/temporal\.api\.errordetails\.v1\.\w+/gu) ?? []) };
}

/** What `work` came to within `ms`: "an answer" with what `told` says of it, its failure, or nothing in time. */
async function within<T>(ms: number, work: () => Promise<T>, told: (value: T) => unknown = () => undefined): Promise<Readonly<{ ms: number; came: unknown; told?: unknown }>> {
  const from = performance.now();
  const silent = Symbol("silent");
  const ended = new AbortController();
  try {
    const value = await Promise.race([work(), delay(ms, silent, { signal: ended.signal })]);
    const took = rounded(performance.now() - from);
    return value === silent ? { ms: took, came: "nothing in time" } : { ms: took, came: "an answer", told: told(value as T) };
  } catch (error) {
    return { ms: rounded(performance.now() - from), came: said(error) };
  } finally {
    ended.abort();
  }
}

/** Reads until `done` or for `ms`; the last value either way. */
async function until<T>(ms: number, read: () => Promise<T>, done: (value: T) => boolean, everyMs = 200): Promise<T> {
  for (const stop = Date.now() + ms; ;) {
    const value = await read();
    if (done(value) || Date.now() > stop) return value;
    await delay(everyMs);
  }
}

let environment: TestWorkflowEnvironment;
let small: WorkflowBundle;
const handle = (id: string, runId?: string) => environment.client.workflow.getHandle(id, runId);
const lengthOf = async (id: string, runId?: string): Promise<number> => (await handle(id, runId).describe()).historyLength;
const kindOf = (event: object): string => Object.keys(event).find((key) => key.endsWith("EventAttributes") && (event as Record<string, unknown>)[key] != null)?.replace("EventAttributes", "") ?? "unknown";

/** The Events of a Run from the last one back to the one after `from`, in order. */
async function eventsAfter(id: string, runId: string, from: number) {
  const events = [];
  let nextPageToken: Uint8Array | null = null;
  for (let page = 0; page < 40; page += 1) {
    const answer: Awaited<ReturnType<typeof environment.client.workflowService.getWorkflowExecutionHistoryReverse>> =
      await environment.client.workflowService.getWorkflowExecutionHistoryReverse({
        namespace: environment.client.options.namespace, execution: { workflowId: id, runId }, maximumPageSize: 100, nextPageToken });
    for (const event of answer.history?.events ?? []) {
      if (Number(event.eventId) <= from) return events.reverse();
      events.push({ id: Number(event.eventId), kind: kindOf(event), ms: Number(event.eventTime?.seconds ?? 0) * 1_000 + (event.eventTime?.nanos ?? 0) / 1e6, event });
    }
    nextPageToken = answer.nextPageToken ?? null;
    if (nextPageToken === null || nextPageToken.length === 0) break;
  }
  return events.reverse();
}

interface Serving { readonly worker: Worker; readonly stop: () => Promise<void>; readonly state: () => string }
async function running(worker: Worker): Promise<Serving> {
  let ended = "running";
  const run = worker.run().then(() => { ended = "ended"; }, (error: unknown) => { ended = `failed: ${String(error).slice(0, 200)}`; });
  return { worker, state: () => ended, stop: async () => { if (worker.getState() === "RUNNING") worker.shutdown();
    // A Worker that failed may never end its run (TD-009), and must not hold the other parts.
    await Promise.race([run, delay(20_000, undefined, { ref: false })]);
  } };
}
/** A Worker of the engine with nothing in its cache; it serves no handler, so a Service Task's Activity is never taken. */
const engine = async (taskQueue: string): Promise<Serving> => running(await Worker.create({ connection: environment.nativeConnection, taskQueue,
  workflowBundle: await loadWorkflowBundle(),
  activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) } }));
const workflows = async (taskQueue: string): Promise<Serving> => running(await Worker.create({ connection: environment.nativeConnection, taskQueue, workflowBundle: small }));
const serves = async (taskQueue: string, activities: IntakeActivities): Promise<Serving> => running(await Worker.create({ connection: environment.nativeConnection, taskQueue, activities }));

/** `loops` Timers of 10 ms, each armed again when it fires; `slow` holds the Run open by a Service Task that nobody serves. */
export function ticking(loops: number, slow: boolean): Promise<JsonValue> {
  const all = Array.from({ length: loops }, (_, index) => String(index));
  const beside = slow ? service("Slow") : user("Stay");
  const stays = slow ? "Slow" : "Stay";
  return model(`<bpmn:parallelGateway id="Split"/>`, beside, ...all.map((n) =>
    `<bpmn:exclusiveGateway id="Again${n}"/><bpmn:intermediateCatchEvent id="Wait${n}">${timer("PT0.01S")}</bpmn:intermediateCatchEvent>`),
  flows(["Start", "Split"], ["Split", stays], [stays, "End"],
    ...all.flatMap((n) => [["Split", `Again${n}`], [`Again${n}`, `Wait${n}`], [`Wait${n}`, `Again${n}`]] as const)));
}
/** A User Task that stands again each time it is completed. */
const looping = (): Promise<JsonValue> => model(`<bpmn:exclusiveGateway id="Again"/><bpmn:parallelGateway id="Split"/>`, user("T"), user("Stay"),
  flows(["Start", "Split"], ["Split", "Stay"], ["Stay", "End"], ["Split", "Again"], ["Again", "T"], ["T", "Again"]));
const started = async (client: ProcessClient, label: string, program: JsonValue): Promise<string> => {
  const id = `history-wait-${label}-${randomUUID()}`;
  const answer = await client.start({ workflowId: id, program, config, start });
  if (answer.outcome !== "committed") throw new Error(`${label} did not start: ${JSON.stringify(answer)}`);
  return id;
};
const pageOf = (id: string, runId: string, afterRevision: number): Promise<PublicationPage> =>
  handle(id, runId).query<PublicationPage, [number, number]>("publication", afterRevision, 100);
const pageTold = (page: PublicationPage) => page.kind === PageKind.Available
  ? { inputs: page.execution.length, from: page.execution[0]?.fromRevision, through: page.execution.at(-1)?.throughRevision, head: page.headRevision, bytes: JSON.stringify(page).length }
  : { kind: page.kind };

before(async () => {
  Runtime.install({ telemetryOptions: { logging: { filter: "WARN", forward: {} } }, logger: new DefaultLogger("WARN", ({ level, message, meta }) => {
    console.log(`LOGGED ${level} ${message} ${String(meta?.["error"] ?? "")}`.replaceAll("\n", " ").slice(0, 300));
  }) });
  environment = await createCachedLocalEnvironment({ identity: "history-wait",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  small = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/history-wait-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });
  measure("machine", { processor: cpus()[0]?.model, processors: cpus().length, node: process.version });
}, { timeout: 90_000 });
after(async () => { await environment.teardown(); }, { timeout: 30_000 });

test("d: the Events of an Activity on a queue that no Worker serves", { timeout: 80_000 }, async () => {
  const queue = `ask-${randomUUID()}`;
  const intake = `${queue}-intake`;
  const host = await workflows(queue);
  let asked: Serving | null = null;
  try {
    const id = `ask-${randomUUID()}`;
    const run = await environment.client.workflow.start(asker, { taskQueue: queue, workflowId: id, args: [{ queue: intake, startToCloseMs: 2_000, leaveAfterMs: null, run: 1 }] });
    const runId = run.firstExecutionRunId;
    const events = async () => (await eventsAfter(id, runId, 0)).map(({ kind }) => kind);
    const pending = async () => (await handle(id).describe()).raw.pendingActivities?.map(({ state, attempt }) => ({ state, attempt }));
    await delay(5_000);
    measure("ask.before", { events: await events(), pending: await pending() });
    const calls: { attempt: number; at: number }[] = [];
    asked = await serves(intake, { store: async ({ revision }) => {
      const { attempt } = Context.current().info;
      calls.push({ attempt, at: Date.now() });
      if (attempt === 1) await delay(4_000);
      if (attempt <= 6) throw new Error("this attempt fails");
      return revision;
    } });
    await until(20_000, async () => calls.length, (length) => length >= 1, 50);
    measure("ask.firstAttempt", { events: await events(), pending: await pending() });
    await until(20_000, async () => calls.length, (length) => length >= 5, 50);
    measure("ask.failedAttempts", { events: await events(), pending: await pending(), calls: calls.length });
    const answer = await within(20_000, () => run.result(), (value) => value);
    measure("ask.after", { events: await events(), answer, attempts: calls.map(({ attempt, at }, index) => [attempt, at - (calls[index - 1]?.at ?? at)]) });
    await asked.stop();
    asked = null;

    const left = `ask-${randomUUID()}`;
    const first = await environment.client.workflow.start(asker, { taskQueue: queue, workflowId: left, args: [{ queue: intake, startToCloseMs: 2_000, leaveAfterMs: 2_000, run: 1 }] });
    await within(15_000, () => first.result());
    let late = 0;
    asked = await serves(intake, { store: async ({ revision }) => { late += 1; return revision; } });
    await delay(5_000);
    measure("ask.leftOpen", { events: (await eventsAfter(left, first.firstExecutionRunId, 0)).map(({ kind }) => kind), callsAfterwards: late });
  } finally {
    await asked?.stop();
    await host.stop();
  }
});

test("e: the turn to leave beside a Timer each second", { timeout: 130_000 }, async () => {
  const queue = `leave-${randomUUID()}`;
  const host = await workflows(queue);
  const intake = await serves(`${queue}-intake`, { store: async ({ revision, ms }) => { await delay(ms); return revision; } });
  try {
    const cases = [[100, false], [500, false], [900, false], [1_000, false], [1_500, false], [1_000, true], [1_500, true]] as const;
    await Promise.all(cases.map(async ([askMs, holds]) => {
      const reports = await Promise.all(Array.from({ length: 5 }, async () => {
        const id = `leave-${randomUUID()}`;
        const run = await environment.client.workflow.start(leaving, { taskQueue: queue, workflowId: id,
          args: [{ queue: `${queue}-intake`, everyMs: 1_000, askMs, holds, forMs: 60_000, told: null }] });
        let report: LeavingReport | null = null;
        const { came } = await within(100_000, () => run.result(), (value) => { report = value; });
        const kinds = (await eventsAfter(id, run.firstExecutionRunId, 0)).map(({ kind }) => kind);
        return { ...(report ?? { came }), refusedCloses: kinds.filter((kind) => kind === "workflowTaskFailed").length };
      }));
      measure("leave", { askMs, holds, reports });
    }));
  } finally {
    await intake.stop();
    await host.stop();
  }
});

test("f: whether a changed memo reaches the list and the next Run", { timeout: 60_000 }, async () => {
  const queue = `memo-${randomUUID()}`;
  const host = await workflows(queue);
  try {
    const id = `memo-${randomUUID()}`;
    const run = await environment.client.workflow.start(noted, { taskQueue: queue, workflowId: id, args: [1], memo: { first: "kept" } });
    const listed = async () => {
      for await (const one of environment.client.workflow.list({ query: `WorkflowId = "${id}" AND ExecutionStatus = "Running"`, pageSize: 1_000 })) return { runId: one.runId, memo: one.memo ?? null };
      return null;
    };
    const from = Date.now();
    const one = await until(15_000, listed, (value) => value?.memo?.["waitingSince"] !== undefined);
    measure("memo.first", { listed: one?.memo ?? null, ms: Date.now() - from, events: (await eventsAfter(id, run.firstExecutionRunId, 0)).map(({ kind }) => kind) });
    await handle(id).signal(goOn);
    const next = await until(15_000, listed, (value) => value !== null && value.runId !== run.firstExecutionRunId);
    measure("memo.next", { listed: next?.memo ?? null, described: (await handle(id).describe()).memo ?? null, nextRun: next?.runId !== run.firstExecutionRunId });
    await handle(id).terminate();
  } finally {
    await host.stop();
  }
});

/** How many of the loops the programs need, so that a Run fills in time on this server. */
let loops = 1;
let closed: { readonly id: string; readonly runId: string; readonly queue: string } | null = null;

test("b: a Query of a Run that continued as new, beside ten live instances", { timeout: 290_000 }, async () => {
  const queue = `closed-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  let host = await engine(queue);
  try {
    let id = await started(client, "ticking", await ticking(loops, false));
    const measured = (await handle(id).describe()).runId;
    const from = Date.now();
    const after = await until(8_000, () => handle(id, measured).describe(), ({ status }) => status.name !== "RUNNING");
    const rate = after.historyLength / ((Date.now() - from) / 1_000);
    measure("ticking.rate", { loops, eventsPerSecond: rounded(rate) });
    if (rate < 130) {
      await handle(id).terminate();
      loops = 20;
      id = await started(client, "ticking", await ticking(loops, false));
    }
    const { runId } = await handle(id).describe();
    const first = await until(160_000, () => handle(id, runId).describe(), ({ status }) => status.name !== "RUNNING", 500);
    await handle(id).terminate();
    measure("closed.run", { loops, status: first.status.name, events: first.historyLength, bytes: first.historySize });
    if (first.status.name !== "CONTINUED_AS_NEW") return;
    closed = { id, runId, queue };
    await host.stop();
    host = await engine(queue);

    const calls: { at: number; ms: number; answer: string }[] = [];
    let live = true;
    const program = await looping();
    const instances = await Promise.all(Array.from({ length: 10 }, () => started(client, "live", program)));
    const serving = instances.map(async (instance) => {
      for (let activation = 1; live;) {
        const at = performance.now();
        const answer = await client.command(instance, completeTask(`c-${String(activation)}`, "T", activation)).then(({ outcome }) => String(outcome), (error: unknown) => String(error).slice(0, 80));
        calls.push({ at, ms: rounded(performance.now() - at), answer });
        activation += 1;
        await delay(100);
      }
    });
    const meanwhile = async (name: string, work: () => Promise<unknown>): Promise<void> => {
      const from = performance.now();
      const figures = await work();
      const to = performance.now();
      const felt = calls.filter(({ at, ms }) => at < to && at + ms > from);
      measure(name, { figures, live: { ...spread(felt.map(({ ms }) => ms)), answers: [...new Set(felt.map(({ answer }) => answer))].slice(0, 4) }, worker: host.state(), held: host.worker.getStatus().numCachedWorkflows });
    };
    try {
      await meanwhile("closed.nothing", () => delay(6_000));
      await meanwhile("closed.page1", () => within(40_000, () => pageOf(id, runId, 0), pageTold));
      await meanwhile("closed.page1.again", () => within(40_000, () => pageOf(id, runId, 0), pageTold));
      const page = await pageOf(id, runId, 0);
      const through = page.kind === PageKind.Available ? page.execution.at(-1)?.throughRevision ?? 0 : 0;
      await meanwhile("closed.page2", () => within(40_000, () => pageOf(id, runId, through), pageTold));
      await meanwhile("closed.five", () => Promise.all(Array.from({ length: 5 }, () => within(60_000, () => pageOf(id, runId, 0)))));
    } finally {
      live = false;
      await Promise.all(serving);
      await Promise.all(instances.map((instance) => handle(instance).terminate()));
    }
  } finally {
    await host.stop();
  }
});

test("c: what the server says of a Run that is deleted, and of others it cannot answer for", { timeout: 200_000 }, async () => {
  if (closed === null) { measure("deleted", { skipped: "no Run continued as new" }); return; }
  const { id, runId, queue } = closed;
  const { workflowService, options: { namespace } } = environment.client;
  const history = (workflowId: string, run: string, space = namespace) => workflowService.getWorkflowExecutionHistory({ namespace: space, execution: { workflowId, runId: run }, maximumPageSize: 1 });
  const described = (workflowId: string, run: string, space = namespace) => workflowService.describeWorkflowExecution({ namespace: space, execution: { workflowId, runId: run } });
  const told = async (name: string, workflowId: string, run: string): Promise<void> => {
    measure(name, {
      history: await within(10_000, () => history(workflowId, run), ({ history: read }) => ({ events: read?.events?.length ?? 0 })),
      describe: await within(10_000, () => described(workflowId, run), ({ workflowExecutionInfo }) => workflowExecutionInfo?.status),
      query: await within(20_000, () => pageOf(workflowId, run, 0), pageTold),
    });
  };
  let host = await engine(queue);
  try {
    await told("run.stands", id, runId);
    await told("run.neverWas", id, randomUUID());
    await told("run.malformed", id, "no-run");
    await told("chain.neverWas", `none-${randomUUID()}`, randomUUID());
    measure("namespace.neverWas", { history: await within(10_000, () => history(id, runId, "no-namespace")), describe: await within(10_000, () => described(id, runId, "no-namespace")) });
    await host.stop();
    measure("run.noWorker", { query: await within(20_000, () => pageOf(id, runId, 0), pageTold) });
    host = await engine(queue);
    const from = Date.now();
    await workflowService.deleteWorkflowExecution({ namespace, workflowExecution: { workflowId: id, runId } });
    await told("run.deleting", id, runId);
    await until(45_000, () => within(10_000, () => history(id, runId)), ({ came }) => came !== "an answer", 250);
    measure("run.goneAfter", { ms: Date.now() - from });
    await told("run.deleted", id, runId);
    await host.stop();
    measure("run.deleted.noWorker", { query: await within(20_000, () => pageOf(id, runId, 0), pageTold) });
    measure("chain.afterwards", { describe: await within(10_000, () => handle(id).describe(), ({ runId: last, status }) => ({ other: last !== runId, status: status.name })) });
  } finally {
    await host.stop();
  }
});

test("a: a Run of 4,000 to 32,000 Events on a Worker that does not hold it", { timeout: 640_000 }, async () => {
  const queue = `replay-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const stop = Date.now() + 380_000;
  let host = await engine(queue);
  try {
    loops = 20;
    const id = `history-wait-growing-${randomUUID()}`;
    await environment.client.workflow.start(workflowType, { taskQueue: queue, workflowId: id, workflowTaskTimeout: taskTime, args: [{
      kind: RunKind.Start, program: await ticking(loops, true), config, population: null, start,
    }] });
    const { runId, raw } = await handle(id).describe();
    measure("replay.config", { loops, workflowTaskTimeoutS: Number(raw.executionConfig?.defaultWorkflowTaskTimeout?.seconds ?? 0) });
    for (const size of [13_000]) {
      const reached = await until(Math.max(0, stop - Date.now()), () => handle(id).describe(), ({ historyLength, status }) => historyLength >= size || status.name !== "RUNNING", 500);
      if (reached.historyLength < size || reached.status.name !== "RUNNING" || reached.runId !== runId) {
        measure("replay.stopped", { size, events: reached.historyLength, status: reached.status.name, sameRun: reached.runId === runId, worker: host.state() });
        break;
      }
      await host.stop();
      const { historyLength: from, historySize: bytes } = await handle(id).describe();
      host = await engine(queue);
      const began = Date.now();
      // The first Workflow Task that this Worker completes; a task that ran out of time shows as an Event, its repeats only in the description.
      const attempts: { ms: number; attempt: number | null | undefined }[] = [];
      const events = await until(110_000, async () => {
        const pending = (await handle(id).describe()).raw.pendingWorkflowTask;
        if (pending != null && pending.attempt !== attempts.at(-1)?.attempt) attempts.push({ ms: Date.now() - began, attempt: pending.attempt });
        return await lengthOf(id) > from + 1 ? eventsAfter(id, runId, from) : [];
      }, (all) => all.some(({ kind }) => kind === "workflowTaskCompleted"), 200);
      measure("replay.attempts", { taskTime, attempts, timedOut: events.filter(({ kind }) => kind === "workflowTaskTimedOut").length });
      const done = events.findIndex(({ kind }) => kind === "workflowTaskCompleted");
      const task = done < 0 ? null : events.slice(0, done).findLast(({ kind }) => kind === "workflowTaskStarted") ?? null;
      const described = await handle(id).describe();
      measure("replay.task", { size, events: from, bytes, startedToCompletedMs: task === null ? null : rounded(events[done]!.ms - task.ms), sinceWorkerMs: Date.now() - began,
        before: events.slice(0, Math.max(done, 0)).map(({ kind }) => kind).slice(-12), pendingTask: described.raw.pendingWorkflowTask ?? null, worker: host.state() });
      measure("replay.query.held", { size, ...await within(40_000, () => pageOf(id, runId, 0), pageTold) });
      await host.stop();
      host = await engine(queue);
      measure("replay.query.cold", { size, events: await lengthOf(id), ...await within(60_000, () => pageOf(id, runId, 0), pageTold), worker: host.state() });
    }
    await host.stop();
    await handle(id).terminate();
    const { historyLength: events, historySize: bytes } = await handle(id).describe();
    host = await engine(queue);
    for (const time of ["first", "again"]) measure("replay.query.closed", { time, events, bytes, ...await within(45_000, () => pageOf(id, runId, 0), pageTold), worker: host.state() });
  } finally {
    await host.stop();
  }
});
