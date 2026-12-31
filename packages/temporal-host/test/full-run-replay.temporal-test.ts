/**
 * A measurement that is never merged: how long the Workflow Task takes in which a Worker with an empty cache replays a whole Run
 * that stands at a mark of the rule for full Runs, on a real server. Three Runs, each at its first and its second mark: many
 * small steps and few large ones by weight, and thrown Signals of the largest size by the bytes of the history. Last, two Runs at
 * the first mark at once, as after a restart, since all replays of a Worker share its one thread for Workflows.
 *
 * Every figure ends green, a Task that runs out of time included. Red is only a fault of the measurement: a mark not reached, a
 * Run that ended or continued as new, a step that is held, a Worker that failed. Run without `--test`, so that
 * `probe/replay-meter.ts` reaches the thread for Workflows.
 *
 * The Runs are filled by the path of every instance: this package's Workflow, Worker and client, and Timers of the server. Two
 * things differ. The server fires a Timer up to a second late by default (`history.timerProcessorMaxTimeShift`, Server 1.31.2),
 * here 10 ms. And two Activities stand in for the population's ingress: they answer a registration and an offer as it does, and
 * send the same Signal once they took one, so the history of the instance has the same Events.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { cpus, loadavg } from "node:os";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment, fetchRunHistory, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, loadWorkflowBundle, workflowPolls, type EffectResult } from "@bpmn-lean/temporal-host/worker";

import type { EmitRequest } from "../src/population-contract.ts";
import { instanceId } from "./fixtures/capacity-journey.ts";
import { largeSignals, largeSteps, smallSteps, type Filling } from "./fixtures/full-run-models.ts";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { canonicalBytes } = await load<typeof import("../src/capacity.ts")>("capacity");
const { openEngineWorker } = await load<typeof import("../src/engine-worker.ts")>("engine-worker");
const { handlerQueue, waitingQueue } = await load<typeof import("../src/handler-queue.ts")>("handler-queue");
const { emitSettledSignal, hostViewQuery, publicationQuery, stateQuery } = await load<typeof import("../src/protocol.ts")>("protocol");
const { PageKind } = await load<typeof import("../src/publication.ts")>("publication");

const [KiB, MiB] = [1_024, 1_048_576];
const effect = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };
const queue = `full-run-${randomUUID()}`;
const record = process.env["REPLAY_RECORD"] ?? assert.fail("REPLAY_RECORD names the meter's file");
const processor = `${String(cpus().length)} x ${cpus()[0]?.model ?? "?"}`;

const say = (line: string): void => { process.stdout.write(`MEASURE ${line}\n`); };
const inSeconds = (ms: number): string => (ms / 1_000).toFixed(2);
const inMiB = (bytes: number): string => (bytes / MiB).toFixed(2);

let environment: TestWorkflowEnvironment;
let client: ProcessClient;
/** Workers that hold no instance and stay while the engine's own is replaced. */
let beside: readonly Readonly<{ stop: () => Promise<void> }>[] = [];
let engine: Readonly<{ stop: () => Promise<void> }>;
const never = Promise.withResolvers<EffectResult>();
const faults: string[] = [];

const serve = (worker: { run(): Promise<void>; shutdown(): void }, name: string): Readonly<{ stop: () => Promise<void> }> => {
  let stopping = false;
  const over = worker.run().then(() => { if (!stopping) faults.push(`${name} ended by itself`); }, (error: unknown) => { faults.push(`${name} failed: ${String(error)}`); });
  return { stop: async () => {
    if (!stopping) { stopping = true; try { worker.shutdown(); } catch (error) { faults.push(`${name} did not stop: ${String(error)}`); } }
    // A Worker that failed may never end its run.
    await Promise.race([over, sleep(20_000, undefined, { ref: false })]);
  } };
};
const activities = () => createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 1_800_000, effects: () => never.promise });
const engineWorker = async () => serve(await openEngineWorker({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
  activities: activities(), ...workflowPolls }), "the engine's Worker");

/** As the ingress: it accepts an offer and says later that it dealt with it, here at once, and before it takes the next one. */
let settled: Promise<void> = Promise.resolve();
const ingress = {
  registerPopulation: async () => ({ kind: "current" }),
  offerEmit: async ({ reference: { workflowId, revision } }: EmitRequest) => {
    await settled;
    settled = sleep(5).then(() => environment.client.workflow.getHandle(workflowId).signal(emitSettledSignal, revision)).catch(() => undefined);
    return { kind: "accepted" };
  },
};

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "full-run", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
    serverArguments: ["--dynamic-config-value", 'history.timerProcessorMaxTimeShift="10ms"'] });
  client = new ProcessClient(environment.client, queue);
  beside = await Promise.all([
    Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, effect), activities: activities() }).then((worker) => serve(worker, "the handler's Worker")),
    Worker.create({ connection: environment.nativeConnection, taskQueue: waitingQueue(queue), activities: ingress }).then((worker) => serve(worker, "the ingress's Worker")),
  ]);
  engine = await engineWorker();
  say(`machine: ${processor}, load ${loadavg().map((load) => load.toFixed(2)).join(" ")}, Node ${process.version}`);
}, { timeout: 120_000 });

after(async () => {
  never.resolve({ kind: EffectResultKind.Success, outputs: [] });
  await engine.stop();
  for (const worker of beside) await worker.stop();
  await environment.teardown();
}, { timeout: 90_000 });

const kindOf = (event: RunHistoryEvent): string => Object.entries(event).find(([key, value]) => key.endsWith("EventAttributes") && value != null)?.[0].replace("EventAttributes", "") ?? "unknown";
const idOf = (event: RunHistoryEvent): number => Number(event.eventId);
const timeOf = ({ eventTime }: RunHistoryEvent): number => Number(String(eventTime?.seconds ?? 0)) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;

/** One Run that a mark is to be measured on. */
interface Chain { readonly id: string; readonly runId: string; readonly label: string }
const handle = ({ id, runId }: Chain) => environment.client.workflow.getHandle(id, runId);

/** The Events after the one numbered `from`, in order. */
async function eventsAfter({ id, runId }: Chain, from: number): Promise<readonly RunHistoryEvent[]> {
  const events: RunHistoryEvent[] = [];
  for (let nextPageToken: Uint8Array | null = null; ;) {
    const answer: Awaited<ReturnType<typeof environment.client.workflowService.getWorkflowExecutionHistoryReverse>> =
      await environment.client.workflowService.getWorkflowExecutionHistoryReverse({ namespace: environment.client.options.namespace,
        execution: { workflowId: id, runId }, maximumPageSize: 100, nextPageToken });
    const page = answer.history?.events ?? [];
    events.push(...page.filter((event) => Number(event.eventId) > from) as RunHistoryEvent[]);
    nextPageToken = answer.nextPageToken ?? null;
    if (page.some((event) => Number(event.eventId) <= from) || nextPageToken === null || nextPageToken.length === 0) return events.reverse();
  }
}

/** The bytes of each step's publication after the revision `from`, and what the Queries took. */
async function published(chain: Chain, from: number): Promise<Readonly<{ steps: readonly number[]; through: number; pagesMs: readonly number[] }>> {
  const [steps, pagesMs]: [number[], number[]] = [[], []];
  for (let through = from; ;) {
    const at = performance.now();
    const page = await handle(chain).query(publicationQuery, through, 100);
    pagesMs.push(performance.now() - at);
    if (page.kind === PageKind.Gap) throw new Error("the Run is not the instance's first");
    steps.push(...page.execution.map((batch, index) => canonicalBytes(batch) + canonicalBytes(page.occurrences[index])));
    through = page.execution.at(-1)?.throughRevision ?? page.headRevision;
    if (through >= page.headRevision) return { steps, through, pagesMs };
  }
}
/** The state's length is its bytes, as these models write ASCII alone. */
const stateBytes = async (chain: Chain): Promise<number> => (await handle(chain).query(stateQuery, 0)).length;
const weightOf = (publishedBytes: number, stateSum: number, events: number): number => publishedBytes + stateSum / 16 + events * KiB / 2;
const sum = (all: readonly number[]): number => all.reduce((total, one) => total + one, 0);

async function describe(chain: Chain): Promise<Readonly<{ events: number; bytes: number; attempt: number }>> {
  const { historyLength, historySize, status, raw } = await environment.client.workflow.getHandle(chain.id).describe();
  if (status.name !== "RUNNING" || raw.workflowExecutionInfo?.execution?.runId !== chain.runId) throw new Error(`the Run did not stay: ${status.name}`);
  return { events: historyLength, bytes: historySize ?? 0, attempt: raw.pendingWorkflowTask?.attempt ?? 0 };
}

interface Size { readonly weight: number; readonly bytes: number }
/** What a mark counts. */
type Measure = keyof Size;

/** Lets the Run grow until `measure` reaches `mark`; `grown` keeps what was read of it. */
async function fill(chain: Chain, grown: { through: number; published: number; states: number }, measure: Measure, mark: number, withinMs: number): Promise<void> {
  const from = Date.now();
  const before = await describe(chain);
  for (;;) {
    if (faults.length > 0) throw new Error(faults.join("; "));
    const { events, bytes } = await describe(chain);
    if (measure === "weight") {
      const [{ steps, through }, state] = [await published(chain, grown.through), await stateBytes(chain)];
      grown.through = through;
      grown.published += sum(steps);
      grown.states += steps.length * state;
    }
    const now: Size = { weight: weightOf(grown.published, grown.states, events), bytes };
    if (now[measure] >= mark) {
      const ms = Date.now() - from;
      say(`filled: ${chain.label} to ${inMiB(mark)} MiB in ${inSeconds(ms)} s, ${String(events - before.events)} Events, ${String(Math.round((events - before.events) / ms * 1_000))} a second`);
      return;
    }
    if (Date.now() - from > withinMs) {
      const view = await handle(chain).query(hostViewQuery, 0);
      throw new Error(`${inMiB(mark)} MiB of ${measure} not reached within ${String(withinMs)} ms: ${inMiB(now[measure])} MiB, ${String(events)} Events; ${view.text.slice(0, 200)} ... ${view.text.slice(-400)}`);
    }
    await sleep(200);
  }
}

type Replayed = Readonly<{ runId: string; caughtUp: boolean; wallMs: number; entries: number; activations: number; ms: number; cpuMs: number; longestMs: number }>;
const metered = (): readonly Replayed[] => existsSync(record) ? readFileSync(record, "utf8").split("\n").filter((line) => line !== "").map((line) => JSON.parse(line) as Replayed) : [];

interface Figure extends Size { readonly ms: number | null }
/** Replaces the engine's Worker by one with an empty cache and measures the first Workflow Task it completes. */
async function replay(chain: Chain, mark: string): Promise<Figure> {
  await engine.stop();
  const stand = await describe(chain);
  let at = performance.now();
  const { events: history } = await fetchRunHistory(environment.client, chain.id, chain.runId);
  const fetchMs = performance.now() - at;
  const known = metered().length;

  at = performance.now();
  engine = await engineWorker();
  const attempts = new Set<number>();
  let fresh: readonly RunHistoryEvent[] = [];
  let completed: RunHistoryEvent | undefined;
  for (const stop = Date.now() + 120_000; completed === undefined && Date.now() < stop;) {
    await sleep(200);
    const { events, attempt } = await describe(chain);
    if (attempt > 0) attempts.add(attempt);
    if (events <= stand.events) continue;
    fresh = await eventsAfter(chain, stand.events);
    completed = fresh.find((event) => event.workflowTaskCompletedEventAttributes != null);
  }
  const waitedMs = performance.now() - at;
  const all = [...history, ...fresh.filter((event) => idOf(event) > (idOf(history.at(-1)!)))];
  const ended = completed === undefined ? all.length : all.findIndex((event) => idOf(event) === idOf(completed)) + 1;
  const replayed = all.slice(0, ended);
  const started = replayed.find((event) => idOf(event) === Number(completed?.workflowTaskCompletedEventAttributes?.startedEventId));
  const ms = completed === undefined || started === undefined ? null : timeOf(completed) - timeOf(started);
  // 1 is the end of the time to complete a Task, 2 that no Worker took it from the queue of the one that stopped.
  const late = fresh.filter((event) => event.workflowTaskTimedOutEventAttributes?.timeoutType === 1).length;
  const failed = fresh.flatMap((event) => event.workflowTaskFailedEventAttributes == null ? [] : [String(event.workflowTaskFailedEventAttributes.failure?.message)]);
  const label = `${chain.label}, ${mark}`;
  if (ms === null) {
    say(`replay NOT DONE within ${inSeconds(waitedMs)} s | ${label} | attempts ${[...attempts].join(",")}, late ${String(late)}, failed ${failed.join("; ") || "none"} | ${processor}`);
    return { weight: 0, bytes: stand.bytes, ms: null };
  }

  const { steps, pagesMs } = await published(chain, 0);
  const state = await stateBytes(chain);
  // Each firing is one step, and the start is one. The Task also did what fell due while no Worker ran.
  const count = 1 + replayed.filter((event) => event.timerFiredEventAttributes != null).length;
  const mine = steps.slice(0, count);
  const weight = weightOf(sum(mine), mine.length * state, replayed.length);
  const code = metered().slice(known).filter(({ runId }) => runId === chain.runId);
  if (code.length === 0) faults.push(`${label}: the meter saw no replay`);
  if (mine.length < count) faults.push(`${label}: ${String(count)} firings but ${String(mine.length)} steps`);
  const kinds = new Map<string, number>();
  for (const event of replayed) kinds.set(kindOf(event), (kinds.get(kindOf(event)) ?? 0) + 1);
  const formula = 1_000 + 900 * weight / MiB;
  say(`replay ${inSeconds(ms)} s | ${label} | weight ${inMiB(weight)} MiB, history ${inMiB(stand.bytes)} MiB, ${String(replayed.length)} Events, ${String(mine.length)} steps, ` +
    `published ${inMiB(sum(mine))} MiB, state ${String(Math.round(state / KiB))} KiB | formula ${inSeconds(formula)} s | attempts ${[...attempts].join(",") || "1"}, late ${String(late)}, failed ${failed.join("; ") || "none"} | ${processor}`);
  say(`parts: ${label}: fetching alone ${inSeconds(fetchMs)} s; ${code.map(({ caughtUp, wallMs, entries, activations, ms: codeMs, cpuMs, longestMs }) =>
    `replaying ${inSeconds(wallMs)} s from the first entry to the last${caughtUp ? "" : " (given up)"}, of it in Workflow code ${inSeconds(codeMs)} s (cpu ${inSeconds(cpuMs)} s) in ${String(entries)} entries of ${String(activations)} activations, longest ${String(longestMs)} ms`).join("; ")}; ` +
    `publishing ${inSeconds(sum(pagesMs))} s in ${String(pagesMs.length)} pages from memory, longest ${String(Math.round(Math.max(...pagesMs)))} ms; from the Worker's start to the Task's end ${inSeconds(waitedMs)} s`);
  say(`events: ${label}: ${[...kinds].sort(([, left], [, right]) => right - left).map(([kind, times]) => `${kind} ${String(times)}`).join(", ")}`);
  return { weight, bytes: stand.bytes, ms };
}

async function begun(label: string, filling: Filling): Promise<Chain> {
  const id = `full-run-${randomUUID()}`;
  assert.equal((await client.start({ workflowId: id, program: filling.program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
    ...(filling.throws ? { population: { population: "nobody", deploymentId: 1 } } : {}),
    start: { kind: "start", commandId: "start", instanceId, variables: filling.variables } })).outcome, "committed");
  return { id, runId: (await environment.client.workflow.getHandle(id).describe()).runId, label };
}

/** Measures one Run at both marks, and says what the line through the two gives for the sizes a Run can still reach past the second. */
async function measured(label: string, filling: Filling, measure: Measure, marks: readonly [number, number], beyond: readonly number[]): Promise<void> {
  const chain = await begun(label, filling);
  const grown = { through: 0, published: 0, states: 0 };
  try {
    const figures: Figure[] = [];
    for (const [index, mark] of marks.entries()) {
      await fill(chain, grown, measure, mark * MiB, index === 0 ? 240_000 : 120_000);
      figures.push(await replay(chain, `mark ${String(index + 1)}`));
    }
    const [first, second] = figures as [Figure, Figure];
    if (first.ms === null || second.ms === null) return;
    const slope = (second.ms - first.ms) / ((second[measure] - first[measure]) / MiB);
    say(`slope: ${label}: ${inSeconds(slope)} s for each MiB of ${measure === "weight" ? "weight" : "history"} between the marks; by it ${beyond.map((size) =>
      `${inSeconds(second.ms! + slope * (size - second[measure] / MiB))} s at ${String(size)} MiB`).join(", ")} | ${processor}`);
  } finally {
    await environment.client.workflow.getHandle(chain.id).terminate().catch(() => undefined);
  }
}

/**
 * Two Runs at the first mark whose Tasks a Worker with an empty cache takes together: how long until each has completed one, and
 * how many ran out of time before. By the server's rule for repeated Tasks two replays of 16 s would need five attempts and 163 s.
 */
async function together(filling: Filling, mark: number): Promise<void> {
  const chains = await Promise.all(["first", "second"].map((label) => begun(`two at once, ${label}`, filling)));
  try {
    for (const chain of chains) await fill(chain, { through: 0, published: 0, states: 0 }, "weight", mark * MiB, 240_000);
    await engine.stop();
    const stands = await Promise.all(chains.map(describe));
    const from = Date.now();
    engine = await engineWorker();
    await Promise.all(chains.map(async (chain, index) => {
      const { events, bytes } = stands[index]!;
      const attempts = new Set<number>();
      for (;;) {
        await sleep(500);
        const now = await describe(chain);
        if (now.attempt > 0) attempts.add(now.attempt);
        const fresh = now.events > events ? await eventsAfter(chain, events) : [];
        const completed = fresh.find((event) => event.workflowTaskCompletedEventAttributes != null);
        const started = fresh.find((event) => idOf(event) === Number(completed?.workflowTaskCompletedEventAttributes?.startedEventId));
        const about = `${chain.label} | ${String(events)} Events, history ${inMiB(bytes)} MiB | attempts ${[...attempts].join(",") || "1"} | ${processor}`;
        if (completed !== undefined) {
          say(`together ${inSeconds(Date.now() - from)} s after the Worker's start, its last Task ${started === undefined ? "?" : inSeconds(timeOf(completed) - timeOf(started))} s | ${about}`);
          return;
        }
        if (Date.now() - from > 240_000) {
          say(`together NOT DONE within 240 s | ${about}`);
          return;
        }
      }
    }));
    say(`meter: two at once: ${metered().filter(({ runId }) => chains.some((chain) => chain.runId === runId)).map(({ caughtUp, wallMs, ms }) =>
      `${inSeconds(wallMs)} s${caughtUp ? "" : " (given up)"}, of it in Workflow code ${inSeconds(ms)} s`).join("; ")}`);
  } finally {
    for (const { id } of chains) await environment.client.workflow.getHandle(id).terminate().catch(() => undefined);
  }
}

/** One Run after the other, each on its own, so that a fault of one leaves the figures of the others. */
const run = (name: string, work: () => Promise<void>): void => {
  test(name, { timeout: 560_000 }, async () => {
    faults.length = 0;
    try { await work(); } catch (error) {
      faults.push(String(error));
      say(`FAULT ${name}: ${error instanceof Error ? error.stack ?? error.message : String(error)}`);
      await engine.stop();
      engine = await engineWorker();
    }
    assert.deepEqual(faults, []);
  });
};
run("many small steps", async () => { await measured("many small steps", await smallSteps(), "weight", [17, 21], [23.5, 29.5]); });
run("few large steps", async () => { await measured("few large steps", await largeSteps(), "weight", [17, 21], [23.5, 29.5]); });
run("large Signals", async () => { await measured("large Signals", await largeSignals(), "bytes", [16, 32], [36]); });
run("two at once", async () => {
  // It may take some six minutes, and the job has sixteen for all.
  if (process.uptime() > 570) say("together LEFT OUT: the other Runs took too long");
  else await together(await largeSteps(), 17);
});
