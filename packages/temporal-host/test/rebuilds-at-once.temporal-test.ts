/**
 * A measurement that is never merged: how long instances take that one new Worker has to rebuild at once, on a real server, with
 * today's places for Workflow Tasks, with a prototype that hands out few while a rebuild runs long (`probe/places.ts`, with one and
 * with two places as its least), and with two places for good. `REBUILD_PART` names the part:
 * - `twelve-today`, `twelve-new`, `twelve-warm`, `six`: so many ordinary Runs, just before they would continue as new, wake while no
 *   Worker runs and a new one finds them, or they wake at once at a Worker that served short instances and has its polls open.
 * - `beside`: sixty starts, and commands to instances in memory, beside three cold Runs and beside one.
 * - `starts`: 500 starts at once at a warm Worker.
 * - `single`: 300 small cold instances asked one after the other, the measurement behind `workflowPolls` (29 December 2026: 3.2 s with
 *   eight polls, 16 s with one); and one Run of tiny steps with a large state.
 *
 * - `places-new`, `places-beside`: which Runs a new Worker has under way at a time, by which kind of poll each came and how long it
 *   kept its place (`probe/watch.ts`): twelve cold Runs at once, and three beside sixty starts; with two places for good and with
 *   today's forty, which the watching supplier hands out itself.
 * - `cures`: one cold Run beside a state of four sizes, rebuilt with the bundle before the two cures, with the first, with both and
 *   once more with the one before, so that a process which grows faster by itself is not taken for a cure.
 *
 * - `gate-twelve`, `gate-slow`, `gate-beside`, `gate-never`, `gate-opens`: the same with one rebuild at a time, held where the Worker
 *   creates the Workflow (`src/rebuild-gate.ts`): twelve cold Runs; the same braked to 5.6 s each (`probe/brake.ts`); three beside sixty
 *   starts; eleven beside one that no Task's time suffices for; and what else must open the gate, which alone ends red when it does not.
 *
 * Every figure ends green, a Run that was not rebuilt in time included. Red is only a fault of the measurement. The Service Task
 * `Hold` keeps each Run from continuing as new, but none is longer than an ordinary one at its end. A Run is woken by a Signal
 * that its Workflow does not know, the only Events it gets, so its attempts are not set back meanwhile.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import { cpus, loadavg } from "node:os";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, loadWorkflowBundle, workflowPolls, type EffectResult } from "@bpmn-lean/temporal-host/worker";

import { brakedBundle } from "../probe/brake-bundle.ts";
import { Places, tunerOf } from "../probe/places.ts";
import { account, givenBack, momentAt, mostReplayed, placesOf, Watch } from "../probe/watch.ts";
import type { JsonValue } from "../src/port.ts";
import { instanceId } from "./fixtures/capacity-journey.ts";
import { quiet, quietVariables, shortCommand, shortInstance, smallStepsBeside } from "./fixtures/rebuild-models.ts";
import { firstDisagreement } from "./large-values.ts";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { canonicalBytes, readPages } = await load<typeof import("../src/capacity.ts")>("capacity");
const { canonicalJson } = await load<typeof import("../src/canonical-json.ts")>("canonical-json");
const { openEngineWorker } = await load<typeof import("../src/engine-worker.ts")>("engine-worker");
const { handlerQueue } = await load<typeof import("../src/handler-queue.ts")>("handler-queue");
const { publicationQuery, stateQuery } = await load<typeof import("../src/protocol.ts")>("protocol");
const { PageKind } = await load<typeof import("../src/publication.ts")>("publication");

const [KiB, MiB] = [1_024, 1_048_576];
/** These small steps publish 2 MiB at some 3,400 Events, where an ordinary Run would continue as new. */
const ordinaryEvents = 3_300;
/** The server counts a Worker's own queue as left once nobody asked there for 10 s, and offers the Task to all (1.31.2). */
const leftAloneMs = 12_000;
/** The job's process has 720 s; what is not rebuilt by then is told as such. */
const lastWordMs = 690_000;
const effect = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };
const queue = `rebuilds-${randomUUID()}`;
const processor = `${String(cpus().length)} x ${cpus()[0]?.model ?? "?"}`;
const part = process.env["REBUILD_PART"] ?? assert.fail("REBUILD_PART names what is measured");

const suppliers = {
  "today": () => null,
  "rule from one": () => new Places(1),
  "rule from two": () => new Places(2),
  "always two": () => new Places(2, 2),
  "today's forty, watched": () => new Places(40, 40),
  "gate": () => null,
  "gate, watched": () => new Places(40, 40),
  "gate, 100 places": () => null,
  "gate, 200 places": () => null,
} as const;
type Variant = keyof typeof suppliers;
const others = ["rule from one", "rule from two", "always two"] as const;
const say = (line: string): void => { process.stdout.write(`MEASURE ${line} | ${processor}\n`); };
const inSeconds = (ms: number): string => (ms / 1_000).toFixed(2);
const inMiB = (bytes: number): string => (bytes / MiB).toFixed(2);
/** First, middle and last of `values`, in seconds. */
const spread = (values: readonly number[]): string => {
  const sorted = [...values].sort((left, right) => left - right);
  return sorted.length === 0 ? "none" : `first ${inSeconds(sorted[0]!)}, middle ${inSeconds(sorted[sorted.length >> 1]!)}, last ${inSeconds(sorted.at(-1)!)} s`;
};

let environment: TestWorkflowEnvironment;
let client: ProcessClient;
let beside: Readonly<{ stop: () => Promise<void> }>;
let engine: Readonly<{ stop: (withinMs?: number) => Promise<void> }> | undefined;
let places: Places | null = null;
let watch = new Watch();
type Bundle = Awaited<ReturnType<typeof loadWorkflowBundle>>;
const never = Promise.withResolvers<EffectResult>();
const faults: string[] = [];

const serve = (worker: { run(): Promise<void>; shutdown(): void }, name: string): Readonly<{ stop: (withinMs?: number) => Promise<void> }> => {
  let stopping = false;
  const over = worker.run().then(() => { if (!stopping) faults.push(`${name} ended by itself`); }, (error: unknown) => { faults.push(`${name} failed: ${String(error)}`); });
  return { stop: async (withinMs = 20_000) => {
    if (!stopping) { stopping = true; try { worker.shutdown(); } catch (error) { faults.push(`${name} did not stop: ${String(error)}`); } }
    // A Worker that failed may never end its run.
    const ended = await Promise.race([over.then(() => true), sleep(withinMs, false, { ref: false })]);
    if (!ended) say(`note: ${name} still ran ${inSeconds(withinMs)} s after it was stopped`);
  } };
};
const activities = () => createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 1_800_000, effects: () => never.promise });

/** Without it the SDK gives a Worker 40. */
const morePlaces = (variant: Variant): { maxConcurrentWorkflowTaskExecutions?: number } => {
  const places = /(\d+) places/u.exec(variant)?.[1];
  return places === undefined ? {} : { maxConcurrentWorkflowTaskExecutions: Number(places) };
};

/** A Worker with an empty cache in place of the one before. */
async function begin(variant: Variant, bundle?: Bundle): Promise<void> {
  assert.equal(engine, undefined);
  places = suppliers[variant]();
  const worker = await openEngineWorker({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: bundle ?? await loadWorkflowBundle(),
    activities: activities(), ...workflowPolls, ...(places === null ? {} : { tuner: tunerOf(places) }), ...morePlaces(variant) });
  watch = new Watch();
  watch.attach(worker);
  watch.hear(worker, variant.startsWith("gate"));
  engine = serve(worker, "the engine's Worker");
}
async function end(): Promise<void> {
  await engine?.stop();
  engine = undefined;
}

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "rebuilds", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
    serverArguments: ["--dynamic-config-value", 'history.timerProcessorMaxTimeShift="10ms"'] });
  client = new ProcessClient(environment.client, queue);
  beside = serve(await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, effect), activities: activities() }), "the handler's Worker");
  say(`machine: load ${loadavg().map((one) => one.toFixed(2)).join(" ")}, Node ${process.version}, part ${part}`);
}, { timeout: 120_000 });

after(async () => {
  never.resolve({ kind: EffectResultKind.Success, outputs: [] });
  await end();
  await beside.stop();
  await environment.teardown();
}, { timeout: 90_000 });

/** One Run to be rebuilt. */
interface Chain { readonly id: string; readonly runId: string }
const handle = ({ id, runId }: Chain) => environment.client.workflow.getHandle(id, runId);
const timeOf = ({ eventTime }: RunHistoryEvent): number => Number(String(eventTime?.seconds ?? 0)) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;

async function describe(chain: Chain): Promise<Readonly<{ events: number; bytes: number; attempt: number }>> {
  const { historyLength, historySize, status, raw } = await environment.client.workflow.getHandle(chain.id).describe();
  if (status.name !== "RUNNING" || raw.workflowExecutionInfo?.execution?.runId !== chain.runId) throw new Error(`the Run did not stay: ${status.name}`);
  return { events: historyLength, bytes: historySize ?? 0, attempt: raw.pendingWorkflowTask?.attempt ?? 0 };
}

/** The Events after the one numbered `from`, in order. Fewer than a page follow a stand of these Runs. */
async function eventsAfter({ id, runId }: Chain, from: number): Promise<readonly RunHistoryEvent[]> {
  const answer = await environment.client.workflowService.getWorkflowExecutionHistoryReverse({ namespace: environment.client.options.namespace,
    execution: { workflowId: id, runId }, maximumPageSize: 100 });
  return ((answer.history?.events ?? []) as RunHistoryEvent[]).filter((event) => Number(event.eventId) > from).reverse();
}

/** What the Run published and how large its state is, asked of a Worker that has it in memory. */
async function size(chain: Chain): Promise<Readonly<{ steps: number; published: number; state: number }>> {
  let [steps, published] = [0, 0];
  for (let through = 0; ;) {
    const page = await handle(chain).query(publicationQuery, through, 100);
    if (page.kind === PageKind.Gap) throw new Error("the Run is not the instance's first");
    steps += page.execution.length;
    published += page.execution.reduce((total, batch, index) => total + canonicalBytes(batch) + canonicalBytes(page.occurrences[index]!), 0);
    through = page.execution.at(-1)?.throughRevision ?? page.headRevision;
    if (through >= page.headRevision) break;
  }
  // The state's length is its bytes, as these models write ASCII alone.
  return { steps, published, state: (await handle(chain).query(stateQuery, 0)).length };
}

const start = async (id: string, program: JsonValue, variables: readonly JsonValue[]): Promise<void> => {
  const { outcome, code } = await client.start({ workflowId: id, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
    start: { kind: "start", commandId: "start", instanceId, variables: [...variables] } });
  if (outcome !== "committed") throw new Error(`the start was not committed: ${outcome} ${String(code)}`);
};

/** `count` Runs, each filled by its own Timers to `events` and then quiet. */
async function filled(count: number, program: JsonValue, events: number, withinMs: number): Promise<readonly Chain[]> {
  const from = Date.now();
  const chains = await Promise.all(Array.from({ length: count }, async (): Promise<Chain> => {
    const id = `rebuild-${randomUUID()}`;
    await start(id, program, quietVariables);
    return { id, runId: (await environment.client.workflow.getHandle(id).describe()).runId };
  }));
  await Promise.all(chains.map(async (chain) => {
    for (;;) {
      if (faults.length > 0) throw new Error(faults.join("; "));
      const { events: now } = await describe(chain);
      if (now >= events) break;
      if (Date.now() - from > withinMs) throw new Error(`only ${String(now)} of ${String(events)} Events within ${inSeconds(withinMs)} s`);
      await sleep(300);
    }
    assert.equal((await client.command(chain.id, quiet)).outcome, "committed");
  }));
  for (const chain of chains) {
    // The loops end one after the other, each when its Timer fired.
    for (let last = -1; ;) {
      const { events: now } = await describe(chain);
      if (now === last) break;
      last = now;
      await sleep(1_000);
    }
  }
  const stands = await Promise.all(chains.map(describe));
  const { steps, published, state } = await size(chains[0]!);
  say(`filled: ${String(count)} Runs in ${inSeconds(Date.now() - from)} s, ${String(Math.min(...stands.map((stand) => stand.events)))} to ${String(Math.max(...stands.map((stand) => stand.events)))} Events; ` +
    `the first has ${String(steps)} steps, published ${inMiB(published)} MiB, state ${String(Math.round(state / KiB))} KiB once quiet`);
  return chains;
}

interface Rebuilt { readonly doneMs: number | null; readonly taskMs: number | null; readonly attempt: number; readonly timedOut: number }

/** Gives each of `chains` something to do while no Worker has it. */
const wake = (chains: readonly Chain[]): Promise<unknown> => Promise.all(chains.map((chain) => handle(chain).signal("wake")));

/** Watches each of `chains` until it completed a Workflow Task after its stand, all times after `from`. */
function watched(chains: readonly Chain[], stands: readonly { readonly events: number }[], from: number, until: number): Promise<readonly Rebuilt[]> {
  return Promise.all(chains.map(async (chain, index) => {
    const stand = stands[index]!.events;
    let attempt = 1;
    for (;;) {
      await sleep(500);
      const now = await describe(chain);
      attempt = Math.max(attempt, now.attempt);
      const fresh = now.events > stand ? await eventsAfter(chain, stand) : [];
      const completed = fresh.find((event) => event.workflowTaskCompletedEventAttributes != null);
      const timedOut = fresh.filter((event) => event.workflowTaskTimedOutEventAttributes != null).length;
      if (completed !== undefined) {
        const started = fresh.find((event) => Number(event.eventId) === Number(completed.workflowTaskCompletedEventAttributes?.startedEventId));
        return { doneMs: timeOf(completed) - from, taskMs: started === undefined ? null : timeOf(completed) - timeOf(started), attempt, timedOut };
      }
      if (Date.now() > until) return { doneMs: null, taskMs: null, attempt, timedOut };
    }
  }));
}
const words = (rebuilt: readonly Rebuilt[], untilMs: number): string => {
  const done = rebuilt.flatMap(({ doneMs }) => doneMs === null ? [] : [doneMs]);
  const missing = rebuilt.length - done.length;
  return `${String(done.length)} of ${String(rebuilt.length)} rebuilt: ${spread(done)}${missing === 0 ? "" : `; ${String(missing)} NOT WITHIN ${inSeconds(untilMs)} s`}; ` +
    `Task ${spread(rebuilt.flatMap(({ taskMs }) => taskMs === null ? [] : [taskMs]))}; attempts up to ${String(Math.max(...rebuilt.map(({ attempt }) => attempt)))}, ` +
    `timed out in the history ${String(rebuilt.reduce((total, { timedOut }) => total + timedOut, 0))}`;
};
/** What the gate did since the Worker began: how many histories were replayed at a time, and what became of those it gave back. */
const passage = (): string => {
  const count = (event: string): number => watch.gate.filter((one) => one.event === event).length;
  const back = givenBack(watch.stretches);
  const next = back.flatMap(({ at, next: after }) => after === null ? [] : [after.beganAt - at]);
  return `; at most ${String(mostReplayed(watch.stretches))} histories replayed at a time; gate: ${String(count("passed"))} passed, ${String(count("waits"))} waited, at most ${String(Math.max(0, ...watch.gate.map(({ waiting }) => waiting)))} in line, ` +
    `${String(count("given back"))} given back, whose next Task the core brought ${String(next.length)} times: ${spread(next)}, ${String(count("opened over it"))} times opened over a turn too long, ${String(count("turned away"))} turned away`;
};
const seen = (): string => places === null ? "" : `; places: ${places.summary()}`;

const queueKinds: Readonly<Record<string, string>> = { "1": "shared", "2": "own", TASK_QUEUE_KIND_NORMAL: "shared", TASK_QUEUE_KIND_STICKY: "own" };
type Scheduled = Readonly<{ attempt?: number | null; taskQueue?: Readonly<{ kind?: unknown }> | null }>;

/**
 * One row for each Workflow Task of `chains` since `zero`, both clocks read at one moment, and what holds for all of them together.
 * `poll` is the kind of poll that held the place, `server` the queue the Run's own history names for the Task, which the server
 * writes for the last attempt alone. The place belongs to the row for certain only where `of` is 1.
 */
async function table(label: string, chains: readonly Chain[], stands: readonly { readonly events: number }[], zero: number): Promise<void> {
  const until = performance.now();
  const record = places?.record.filter(({ releasedAt }) => releasedAt === null || releasedAt > zero) ?? [];
  const stretches = watch.stretches.filter(({ endedAt }) => endedAt === null || endedAt > zero);
  const placed = placesOf(stretches, record);
  const at = (time: number | null | undefined): string => time == null ? "-" : ((time - zero) / 1_000).toFixed(2);
  const rows: string[][] = [["Run", "poll", "of", "history", "Events", "given", "used", "begun", "passed", "in thread", "till", "ended", "released", "thread s", "activations", "cold then", "places then", "server", "attempt", "ended how"]];
  const mine = new Map(chains.map(({ runId }, index) => [runId, index] as const));
  const histories = await Promise.all(chains.map((chain, index) => eventsAfter(chain, stands[index]!.events)));
  for (const stretch of stretches.filter(({ runId }) => mine.has(runId)).slice(0, 80)) {
    const index = mine.get(stretch.runId)!;
    const history = histories[index]!;
    const started = history.find(({ eventId }) => Number(eventId) === stretch.toEvent);
    const answered = history.find((event) => Number(event.workflowTaskCompletedEventAttributes?.startedEventId ?? event.workflowTaskTimedOutEventAttributes?.startedEventId) === stretch.toEvent);
    const scheduled = history.findLast(({ eventId }) => Number(eventId) < stretch.toEvent && eventId !== started?.eventId) as { readonly workflowTaskScheduledEventAttributes?: Scheduled } | undefined;
    const task = scheduled?.workflowTaskScheduledEventAttributes;
    const found = placed.get(stretch);
    const then = momentAt(stretch.beganAt, stretches, record);
    rows.push([String(index + 1), found === undefined ? "none" : found.place.shared ? "shared" : "own", String(found?.among ?? 0),
      found === undefined ? "-" : found.place.partial === true ? "part" : "full", `${String(stretch.fromEvent)}-${String(stretch.toEvent)}`,
      at(found?.place.givenAt), at(found?.place.usedAt), at(stretch.beganAt), at(stretch.passedAt), at(stretch.threadFrom), at(stretch.threadTo), at(stretch.endedAt), at(found?.place.releasedAt),
      (stretch.threadMs / 1_000).toFixed(2), String(stretch.activations), String(then.cold), `${String(then.shared)}+${String(then.own)}`,
      queueKinds[String(task?.taskQueue?.kind)] ?? "-", String(task?.attempt ?? "-"),
      stretch.failed ?? (answered === undefined ? "no answer in the history" : answered.workflowTaskCompletedEventAttributes == null ? "timed out" : "completed")]);
  }
  const widths = rows[0]!.map((_, column) => Math.max(...rows.map((row) => row[column]!.length)));
  const { most, mostShared, mostOwn, withoutMs } = account(stretches, record, until);
  const others = stretches.filter(({ runId }) => !mine.has(runId));
  const kinds = (of: typeof stretches): string => `${String(of.filter((one) => placed.get(one)?.place.shared === true).length)} by shared, ${String(of.filter((one) => placed.get(one)?.place.shared === false).length)} by own polls, ${String(of.filter((one) => !placed.has(one)).length)} by none`;
  say(`places: ${label}: at most ${String(most.cold)} cold Runs under way, first at ${at(most.at)} s, with ${String(most.shared)} shared and ${String(most.own)} own places in use then; ` +
    `at most ${String(mostShared)} shared and ${String(mostOwn)} own places in use at any time; more Runs than places in use for ${inSeconds(withoutMs)} s; ` +
    `cold Tasks ${kinds(stretches.filter(({ cold }) => cold))}; ${String(others.length)} other Tasks, ${kinds(others)}; ${String(watch.evictions)} taken out of memory`);
  process.stdout.write(`${rows.map((row) => `TABLE ${row.map((cell, column) => cell.padStart(widths[column]!)).join(" | ")}`).join("\n")}\n`);
}

interface Special {
  /** How the Runs are braked, by their Workflow ID. */
  readonly bundle?: Bundle;
  /** One of `chains` that wakes first, the others once it is being rebuilt; it is told by itself. */
  readonly ahead?: Chain;
}

/** `chains` wake while no Worker runs, and a new one finds them all. */
async function restart(label: string, variant: Variant, chains: readonly Chain[], withinMs: number, tabled = false, { bundle, ahead }: Special = {}): Promise<readonly Rebuilt[]> {
  await end();
  await sleep(leftAloneMs);
  const stands = await Promise.all(chains.map(describe));
  await wake(ahead === undefined ? chains : [ahead]);
  await begin(variant, bundle);
  const [from, zero] = [Date.now(), performance.now()];
  if (ahead !== undefined) {
    while (!watch.stretches.some(({ runId, threadFrom }) => runId === ahead.runId && threadFrom !== null)) {
      if (Date.now() - from > 30_000) throw new Error("the first Run did not begin");
      await sleep(20);
    }
    await wake(chains.filter((chain) => chain !== ahead));
  }
  const until = Math.min(from + withinMs, from + lastWordMs - process.uptime() * 1_000);
  const rebuilt = await watched(chains, stands, from, until);
  const others = rebuilt.filter((_, index) => chains[index] !== ahead);
  say(`restart: ${label}, ${variant}: ${words(others, until - from)}${passage()}${seen()}`);
  if (ahead !== undefined) say(`restart: ${label}, ${variant}: the first one itself: ${words([rebuilt[chains.indexOf(ahead)]!], until - from)}`);
  if (tabled) await table(`${label}, ${variant}`, chains, stands, zero);
  return rebuilt;
}

/** `chains` wake at a Worker that has none of them in memory and as many polls open as it lets itself have. */
async function crowd(label: string, variant: Variant, chains: readonly Chain[], short: JsonValue, withinMs: number): Promise<void> {
  await end();
  await sleep(leftAloneMs);
  await warm(variant, short);
  const stands = await Promise.all(chains.map(describe));
  const from = Date.now();
  await wake(chains);
  const until = Math.min(from + withinMs, from + lastWordMs - process.uptime() * 1_000);
  const rebuilt = await watched(chains, stands, from, until);
  say(`warm Worker: ${label}, ${variant}: ${words(rebuilt, until - from)}${seen()}`);
}

/** `ids` are each asked once, one after the other, of a new Worker that has none of them. */
async function asked(variant: Variant, ids: readonly string[]): Promise<void> {
  await end();
  await sleep(leftAloneMs);
  await begin(variant);
  const from = performance.now();
  const tookMs: number[] = [];
  for (const id of ids) {
    const at = performance.now();
    await client.hostView(id);
    tookMs.push(performance.now() - at);
  }
  say(`asked: ${String(ids.length)} small cold instances one after the other, ${variant}: ${inSeconds(performance.now() - from)} s in all, each ${spread(tookMs)}${seen()}`);
}

/** `count` short instances at once; the time each start took to be answered. */
async function starts(program: JsonValue, count: number): Promise<Readonly<{ ids: readonly string[]; tookMs: readonly number[]; failed: readonly string[] }>> {
  const ids = Array.from({ length: count }, () => `short-${randomUUID()}`);
  const failed: string[] = [];
  const tookMs: number[] = [];
  await Promise.all(ids.map(async (id) => {
    const at = performance.now();
    try { await start(id, program, []); tookMs.push(performance.now() - at); } catch (error) { failed.push(String(error)); }
  }));
  return { ids, tookMs, failed };
}
const failures = (failed: readonly string[]): string => failed.length === 0 ? "" : `, ${String(failed.length)} FAILED, the first with ${failed[0]!.slice(0, 200)}`;

/** A Worker that served short instances for a while; the answer names some that it has in memory. */
async function warm(variant: Variant, program: JsonValue, bundle?: Bundle): Promise<readonly string[]> {
  await begin(variant, bundle);
  const ids: string[] = [];
  for (let turn = 0; turn < 8; turn += 1) {
    const { ids: more, failed } = await starts(program, 8);
    if (failed.length > 0) throw new Error(`a start before the measurement failed: ${failed[0]!}`);
    ids.push(...more);
  }
  places?.summary();
  return ids;
}

/** At a warm Worker `cold` wake, and a moment later sixty instances start and one in memory after the other gets its command. */
async function besides(variant: Variant, cold: readonly Chain[], program: JsonValue, tabled = false, bundle?: Bundle, label: string = variant): Promise<void> {
  await end();
  await sleep(leftAloneMs);
  const inMemory = await warm(variant, program, bundle);
  const stands = await Promise.all(cold.map(describe));
  const [from, zero] = [Date.now(), performance.now()];
  await wake(cold);
  await sleep(300);
  let over = false;
  const commandsMs: number[] = [];
  const commands = (async () => {
    for (const id of inMemory) {
      if (over) return;
      const at = performance.now();
      const { outcome } = await client.command(id, shortCommand);
      if (outcome !== "committed") throw new Error(`the command to an instance in memory: ${outcome}`);
      commandsMs.push(performance.now() - at);
      await sleep(400);
    }
  })();
  const [rebuilt, begun] = await Promise.all([watched(cold, stands, from, from + 240_000), starts(program, 60)]);
  over = true;
  await commands;
  say(`beside ${String(cold.length)} cold, ${label}: 60 starts ${spread(begun.tookMs)}${failures(begun.failed)}; the first command ${inSeconds(commandsMs[0] ?? 0)} s, all ${String(commandsMs.length)} ${spread(commandsMs)}; ` +
    `${words(rebuilt, 240_000)}${passage()}${seen()}`);
  if (tabled) await table(`${String(cold.length)} cold beside 60 starts, ${label}`, cold, stands, zero);
}

const bundleNames = ["before", "sorting left out", "both cures"] as const;

/** One Run beside `groups` times `perGroup` open tasks, rebuilt with each of the bundles that the job made, last again with the first. */
async function cured(groups: number, perGroup: number): Promise<void> {
  const folder = process.env["REBUILD_BUNDLES"] ?? assert.fail("REBUILD_BUNDLES names the folder of the bundles");
  const bundles = await Promise.all(["before", "a", "both"].map(async (name) => JSON.parse(await readFile(`${folder}/${name}.json`, "utf8")) as Bundle));
  assert.equal(new Set(bundles.map(({ code }) => code)).size, bundles.length, "the bundles are three different ones");
  await end();
  await begin("today", bundles[2]!);
  const [chain] = await filled(1, await smallStepsBeside(groups, perGroup), ordinaryEvents, 200_000);
  let first: unknown;
  // Told at the end, so that none of them costs a figure.
  const wrong: string[] = [];
  for (const index of [0, 1, 2, 0]) {
    await end();
    await sleep(leftAloneMs);
    const stand = await describe(chain!);
    await wake([chain!]);
    await begin("today", bundles[index]!);
    const from = Date.now();
    const [rebuilt] = await watched([chain!], [stand], from, Math.min(from + 90_000, from + lastWordMs - process.uptime() * 1_000));
    const failed = (await eventsAfter(chain!, stand.events)).filter((event) => (event as { workflowTaskFailedEventAttributes?: unknown }).workflowTaskFailedEventAttributes != null).length;
    const stretch = watch.stretches.find(({ cold }) => cold);
    // The state as each step measures it.
    const state = await readPages((at) => handle(chain!).query(stateQuery, at));
    const bytes = canonicalBytes(state);
    assert.equal(bytes, Buffer.byteLength(canonicalJson(state)));
    const answers = { state, view: await client.hostView(chain!.id), published: await handle(chain!).query(publicationQuery, 0, 100) };
    first ??= answers;
    const difference = firstDisagreement(answers, first);
    say(`cures: ${String(groups * perGroup)} open tasks, state ${String(Math.round(bytes / KiB))} KiB, ${bundleNames[index]!}: ` +
      `Task ${rebuilt!.taskMs === null ? "NOT WITHIN 90 s" : `${inSeconds(rebuilt!.taskMs)} s`}, in the Workflow thread ${stretch === undefined ? "?" : inSeconds(stretch.threadMs)} s for ${String(stretch?.activations ?? 0)} activations; ` +
      `${difference === null ? "same state, view and publications as before" : `NOT THE SAME ANSWERS: ${difference}`}, ${String(bytes)} bytes with and without sorting; attempts ${String(rebuilt!.attempt)}`);
    if (difference !== null) wrong.push(`the answers with "${bundleNames[index]!}": ${difference}`);
    if (failed > 0) wrong.push(`${String(failed)} Workflow Tasks failed with "${bundleNames[index]!}"`);
  }
  assert.deepEqual(wrong, []);
}

/** The loops for each replayed activation that make `chain` take each of `targets` in the Workflow thread on this machine, by two rebuilds. */
async function brakesFor(chain: Chain, targets: readonly number[]): Promise<readonly number[]> {
  const trial = 20;
  const threadMs: number[] = [];
  for (const loops of [0, trial]) {
    await restart(`one Run alone, ${String(loops)} loops`, "gate", [chain], 120_000, false, { bundle: await brakedBundle({ "*": loops }) });
    threadMs.push(watch.stretches.find(({ replays }) => replays)?.threadMs ?? assert.fail("the Run was not rebuilt"));
  }
  const [bare, braked] = threadMs as [number, number];
  if (braked - bare < 100) throw new Error(`the brake does not hold: ${inSeconds(bare)} and ${inSeconds(braked)} s`);
  const loops = targets.map((target) => Math.max(0, Math.round((target - bare) / (braked - bare) * trial)));
  say(`brake: a Run alone takes ${inSeconds(bare)} s in the thread, ${inSeconds(braked)} s with ${String(trial)} loops; for ${targets.map(inSeconds).join(" and ")} s: ${loops.join(" and ")} loops`);
  return loops;
}
/** What a Run costs on the slow machine of 31 December 2026, and one that no attempt of 30 s suffices for. */
const [slowMs, neverMs] = [5_600, 40_000];

/** Waits until `holds`, and says how long that took. */
async function until(what: string, holds: () => boolean, withinMs: number): Promise<number> {
  const from = performance.now();
  while (!holds()) {
    if (performance.now() - from > withinMs) assert.fail(`${what}: not within ${inSeconds(withinMs)} s; the gate: ${watch.gate.map(({ event, runId }) => `${runId.slice(-4)} ${event}`).join(", ")}`);
    await sleep(10);
  }
  return performance.now() - from;
}
const gateAt = (event: string, { runId }: Chain): number | undefined => watch.gate.find((one) => one.event === event && one.runId === runId)?.at;

const run = (name: string, work: () => Promise<void>): void => {
  test(name, { timeout: 950_000 }, async () => {
    await work();
    assert.deepEqual(faults, []);
  });
};
const ordinary = () => smallStepsBeside(0, 0);

const [many, warmOnly] = [part.startsWith("twelve") ? 12 : 6, part === "twelve-warm"];
if (["twelve-today", "twelve-new", "twelve-warm", "six"].includes(part)) {
  run(`${String(many)} Runs at once`, async () => {
    await begin("today");
    const [chains, short] = [await filled(many, await ordinary(), ordinaryEvents, 400_000), await shortInstance()];
    await restart("one Run alone", "today", chains.slice(0, 1), 120_000);
    const label = `${String(many)} at once`;
    if (part === "twelve-new" || part === "six") for (const variant of others) await restart(label, variant, chains, 200_000);
    if (warmOnly || part === "six") for (const variant of others) await crowd(label, variant, chains, short, 240_000);
    // Last, since it may take longer than there is time, and its Worker then still works on what nobody waits for.
    if (part === "twelve-today" || part === "six") await restart(label, "today", chains, 800_000);
    if (warmOnly) await crowd(label, "today", chains, short, 300_000);
  });
} else if (part === "beside") {
  run("starts and commands beside cold Runs", async () => {
    await begin("today");
    const cold = await filled(3, await ordinary(), ordinaryEvents, 300_000);
    const short = await shortInstance();
    await restart("one Run alone", "today", cold.slice(0, 1), 120_000);
    for (const count of [1, 3]) for (const variant of ["today", ...others] as const) await besides(variant, cold.slice(0, count), short);
  });
} else if (part === "starts") {
  run("500 starts at once", async () => {
    const short = await shortInstance();
    // Forth and back, so that a server which slows down with what it holds is not taken for a slower supplier.
    for (const variant of ["today", ...others, ...others.toReversed(), "today"] as const) {
      await end();
      await warm(variant, short);
      const at = performance.now();
      const { tookMs, failed } = await starts(short, 500);
      say(`500 starts, ${variant}: all answered after ${inSeconds(performance.now() - at)} s, ${spread(tookMs)}${failures(failed)}${seen()}`);
    }
  });
} else if (part === "places-new") {
  run("the places of twelve cold Runs", async () => {
    await begin("today");
    const chains = await filled(12, await ordinary(), ordinaryEvents, 300_000);
    // Last, since its Worker still works on what nobody waits for.
    for (const variant of ["always two", "always two", "today's forty, watched"] as const) await restart("12 at once", variant, chains, 150_000, true);
  });
} else if (part === "places-beside") {
  run("the places of three cold Runs beside starts", async () => {
    await begin("today");
    const [cold, short] = [await filled(3, await ordinary(), ordinaryEvents, 300_000), await shortInstance()];
    for (const variant of ["always two", "always two", "today's forty, watched"] as const) await besides(variant, cold, short, true);
  });
} else if (part === "cures") {
  for (const [groups, perGroup] of [[0, 0], [2, 35], [4, 50], [4, 58]] as const) run(`the cures beside ${String(groups * perGroup)} open tasks`, () => cured(groups, perGroup));
} else if (part === "gate-twelve") {
  run("twelve cold Runs at the gate", async () => {
    await begin("today");
    const chains = await filled(12, await ordinary(), ordinaryEvents, 300_000);
    for (const variant of ["gate, watched", "gate"] as const) await restart("12 at once", variant, chains, 200_000, true);
    // Last, since its Worker still works on what nobody waits for.
    await restart("12 at once", "today's forty, watched", chains, 150_000, true);
  });
} else if (part === "gate-slow") {
  run("twelve cold Runs at the gate of a slow machine", async () => {
    await begin("today");
    const chains = await filled(12, await ordinary(), ordinaryEvents, 300_000);
    const [loops] = await brakesFor(chains[0]!, [slowMs]);
    const bundle = await brakedBundle({ "*": loops! });
    for (const variant of ["gate, watched", "gate"] as const) await restart("12 at once, each braked to 5.6 s", variant, chains, 200_000, true, { bundle });
  });
} else if (part === "gate-beside") {
  run("three cold Runs at the gate beside starts", async () => {
    await begin("today");
    const [cold, short] = [await filled(3, await ordinary(), ordinaryEvents, 300_000), await shortInstance()];
    for (const variant of ["gate", "gate, watched", "today"] as const) await besides(variant, cold, short, true);
    const [loops] = await brakesFor(cold[0]!, [slowMs]);
    const bundle = await brakedBundle({ "*": loops! });
    for (const variant of ["gate", "today"] as const) await besides(variant, cold, short, true, bundle, `${variant}, each cold one braked to 5.6 s`);
  });
} else if (part === "gate-never") {
  run("eleven cold Runs at the gate beside one that cannot be rebuilt in time", async () => {
    await begin("today");
    const chains = await filled(12, await ordinary(), ordinaryEvents, 300_000);
    const [endless, ...good] = chains;
    const [loops] = await brakesFor(endless!, [neverMs]);
    await restart("the 11 good ones alone", "gate", good, 150_000);
    const bundle = await brakedBundle({ [endless!.id]: loops! });
    const label = "11 good ones and first one of 40 s";
    const rebuilt = await restart(label, "gate, watched", chains, 330_000, true, { bundle, ahead: endless! });
    assert.ok(rebuilt.slice(1).every(({ doneMs }) => doneMs !== null), "every good one got home");
  });
} else if (part === "gate-forty") {
  run("forty cold Runs at the gate beside starts and commands to instances in memory, with more places", async () => {
    await begin("today");
    const [cold, short] = [await filled(40, await ordinary(), 1_300, 300_000), await shortInstance()];
    for (const variant of ["gate", "gate, 100 places", "gate, 200 places"] as const) {
      let most = 0;
      const memory = setInterval(() => { most = Math.max(most, process.memoryUsage().rss); }, 200);
      try { await besides(variant, cold, short); } finally { clearInterval(memory); }
      say(`memory of the whole process, ${variant}: at most ${String(Math.round(most / MiB))} MiB`);
    }
  });
} else if (part === "gate-opens") {
  let chains: readonly Chain[] = [];
  let misfit: Chain;
  let slow = 0;
  /** A new Worker with its gate, every Run out of memory for so long that all may ask for it. */
  const fresh = async (plan: Readonly<Record<string, number | "fails">>, variant: Variant = "gate"): Promise<void> => {
    await end();
    await sleep(leftAloneMs);
    await begin(variant, await brakedBundle(plan));
  };
  /** `next` passes after `chain` left, and nobody opened over a turn. */
  const opened = async (what: string, chain: Chain, next: Chain): Promise<void> => {
    await until(`${what}: the next one passes`, () => gateAt("passed", next) !== undefined, 60_000);
    const [passed, left, then] = [gateAt("passed", chain), gateAt("left", chain), gateAt("passed", next)!];
    say(`opens: ${what}: passed, left after ${left === undefined || passed === undefined ? "-" : inSeconds(left - passed)} s, the next one passed ${left === undefined ? "?" : inSeconds(then - left)} s later${passage()}`);
    assert.ok(left !== undefined && then >= left && then - left < 3_000, what);
    assert.equal(gateAt("opened over it", chain), undefined, what);
  };
  const home = async (what: string, of: readonly Chain[], stands: readonly { readonly events: number }[], withinMs: number): Promise<void> => {
    const from = Date.now();
    const rebuilt = await watched(of, stands, from, from + withinMs);
    say(`opens: ${what}: ${words(rebuilt, withinMs)}`);
    assert.ok(rebuilt.every(({ doneMs }) => doneMs !== null), what);
  };
  run("Runs to open the gate with", async () => {
    await begin("today");
    chains = await filled(8, await ordinary(), ordinaryEvents, 300_000);
    [misfit] = await filled(1, await smallStepsBeside(1, 1), 200, 100_000) as readonly [Chain];
    [slow] = await brakesFor(chains[0]!, [slowMs]) as [number];
  });
  run("a Query alone opens the gate again", async () => {
    const [asked, next] = chains as readonly [Chain, Chain];
    await fresh({});
    const at = performance.now();
    await client.hostView(asked.id);
    say(`opens: a Query of a cold instance was answered after ${inSeconds(performance.now() - at)} s`);
    await wake([next]);
    await opened("a Query alone", asked, next);
  });
  run("a Query behind another rebuild is answered", async () => {
    const [first, asked, next] = chains as readonly [Chain, Chain, Chain];
    await fresh({ [first.id]: slow });
    await wake([first]);
    await until("the first one passes", () => gateAt("passed", first) !== undefined, 30_000);
    const at = performance.now();
    const answered = await client.hostView(asked.id).then(() => "answered", (error: unknown) => `NOT answered (${String(error).slice(0, 120)})`);
    say(`opens: a Query of a cold instance behind one of 5.6 s: ${answered} after ${inSeconds(performance.now() - at)} s`);
    await until("the asked one passes", () => gateAt("left", asked) !== undefined, 60_000);
    await wake([next]);
    await opened("a Query that waited", asked, next);
  });
  run("a Run whose program is refused never stands at the gate", async () => {
    const [next] = chains as readonly [Chain];
    const { programAdmission } = await load<typeof import("../src/admission-service.ts")>("admission-service");
    const admit = programAdmission.admit.bind(programAdmission);
    // The one program that has a multi-instance task; no other Run of these does.
    programAdmission.admit = (program, waitMs, report) => JSON.stringify(program).includes("Approve0")
      ? Promise.resolve({ refusals: [{ code: "work.call.calledProcessMissing" }], skipped: [] } as unknown as Awaited<ReturnType<typeof admit>>) : admit(program, waitMs, report);
    try {
      await fresh({});
      const stands = await Promise.all([misfit!, next].map(describe));
      await wake([misfit!]);
      await until("the refused one fails", () => watch.stretches.some(({ runId, failed }) => runId === misfit!.runId && failed !== null), 30_000);
      await wake([next]);
      await home("one that the check of its program refuses, and the next one", [next], [stands[1]!], 60_000);
      say(`opens: the refused one: ${watch.stretches.find(({ runId }) => runId === misfit!.runId)?.failed ?? "?"}`);
      assert.deepEqual(watch.gate.filter(({ runId }) => runId === misfit!.runId), []);
    } finally { programAdmission.admit = admit; }
    const stand = await describe(misfit!);
    await fresh({});
    await home("the refused one, once its program is admitted again", [misfit!], [stand], 120_000);
  });
  run("a Run whose replay fails opens the gate again", async () => {
    const [failing, next] = chains as readonly [Chain, Chain];
    await fresh({ [failing.id]: "fails" });
    const [stand, stand2] = await Promise.all([failing, next].map(describe)) as [Awaited<ReturnType<typeof describe>>, Awaited<ReturnType<typeof describe>>];
    await wake([failing]);
    await until("the failing one passes", () => gateAt("passed", failing) !== undefined, 30_000);
    await wake([next]);
    await opened("one that fails its Workflow Task", failing, next);
    await home("the next one", [next], [stand2], 60_000);
    await fresh({});
    await home("the failing one, with a Worker that replays it", [failing], [stand], 120_000);
  });
  run("a Run that Temporal deletes while it holds the gate opens it again", async () => {
    const [deleted, next] = [chains.at(-1)!, chains[0]!];
    await fresh({ [deleted.id]: slow * 2 });
    const stand = await describe(next);
    await wake([deleted]);
    await until("the one to be deleted passes", () => gateAt("passed", deleted) !== undefined, 30_000);
    await environment.client.workflowService.deleteWorkflowExecution({ namespace: environment.client.options.namespace, workflowExecution: { workflowId: deleted.id, runId: deleted.runId } });
    await wake([next]);
    await opened("one that is deleted meanwhile", deleted, next);
    say(`opens: the deleted one: ${watch.stretches.find(({ runId }) => runId === deleted.runId)?.failed ?? "rebuilt to its end"}`);
    await home("the next one", [next], [stand], 60_000);
  });
  run("a Worker that is told to stop ends as soon as today, and the line gets home elsewhere", async () => {
    const line = chains.slice(0, 6);
    const tookMs: Record<string, number> = {};
    for (const variant of ["gate", "today"] as const) {
      await fresh({ "*": slow }, variant);
      const stands = await Promise.all(line.map(describe));
      await wake(line);
      await until("all came", () => new Set(watch.stretches.filter(({ replays }) => replays).map(({ runId }) => runId)).size === line.length, 30_000);
      await sleep(1_000);
      const at = performance.now();
      await engine!.stop(120_000);
      tookMs[variant] = performance.now() - at;
      say(`opens: six Runs of 5.6 s under way, ${variant}: the Worker ended ${inSeconds(tookMs[variant]!)} s after it was told to stop${passage()}`);
      engine = undefined;
      await begin(variant, await brakedBundle({}));
      await home(`the six, with the next Worker, ${variant}`, line, stands, 200_000);
    }
    assert.ok(tookMs["gate"]! <= tookMs["today"]! + 1_000, "not later than today");
  });
} else if (part === "single") {
  run("small cold instances one after the other", async () => {
    await begin("today");
    const ids: string[] = [];
    for (let turn = 0; turn < 10; turn += 1) {
      const { ids: more, failed } = await starts(await shortInstance(), 30);
      if (failed.length > 0) throw new Error(`a start before the measurement failed: ${failed[0]!}`);
      ids.push(...more);
    }
    for (const variant of ["today", ...others] as const) await asked(variant, ids);
  });
  for (const [groups, perGroup] of [[2, 35], [4, 50]] as const) {
    run(`a large state of ${String(groups * perGroup)} open tasks`, async () => {
      await end();
      await begin("today");
      const chains = await filled(1, await smallStepsBeside(groups, perGroup), ordinaryEvents, 300_000);
      await restart(`one Run beside ${String(groups * perGroup)} open tasks`, "today", chains, 180_000);
    });
  }
} else assert.fail(`no such part: ${part}`);
