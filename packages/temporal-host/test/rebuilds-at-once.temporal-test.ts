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
 * Every figure ends green, a Run that was not rebuilt in time included. Red is only a fault of the measurement. The Service Task
 * `Hold` keeps each Run from continuing as new, but none is longer than an ordinary one at its end. A Run is woken by a Signal
 * that its Workflow does not know, the only Events it gets, so its attempts are not set back meanwhile.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { cpus, loadavg } from "node:os";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, loadWorkflowBundle, workflowPolls, type EffectResult } from "@bpmn-lean/temporal-host/worker";

import { Places, tunerOf } from "../probe/places.ts";
import type { JsonValue } from "../src/port.ts";
import { instanceId } from "./fixtures/capacity-journey.ts";
import { quiet, quietVariables, shortCommand, shortInstance, smallStepsBeside } from "./fixtures/rebuild-models.ts";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { canonicalBytes } = await load<typeof import("../src/capacity.ts")>("capacity");
const { openEngineWorker } = await load<typeof import("../src/engine-worker.ts")>("engine-worker");
const { handlerQueue } = await load<typeof import("../src/handler-queue.ts")>("handler-queue");
const { publicationQuery, stateQuery } = await load<typeof import("../src/protocol.ts")>("protocol");
const { PageKind } = await load<typeof import("../src/publication.ts")>("publication");

const [KiB, MiB] = [1_024, 1_048_576];
/** These small steps publish 2 MiB at some 3,400 Events, where an ordinary Run would continue as new. */
const ordinaryEvents = 3_300;
/** The server counts a Worker's own queue as left once nobody asked there for 10 s, and offers the Task to all (1.31.2). */
const leftAloneMs = 12_000;
/** The job's process has 960 s; what is not rebuilt by then is told as such. */
const lastWordMs = 900_000;
const effect = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };
const queue = `rebuilds-${randomUUID()}`;
const processor = `${String(cpus().length)} x ${cpus()[0]?.model ?? "?"}`;
const part = process.env["REBUILD_PART"] ?? assert.fail("REBUILD_PART names what is measured");

const suppliers = {
  "today": () => null,
  "rule from one": () => new Places(1),
  "rule from two": () => new Places(2),
  "always two": () => new Places(2, 2),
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
let engine: Readonly<{ stop: () => Promise<void> }> | undefined;
let places: Places | null = null;
const never = Promise.withResolvers<EffectResult>();
const faults: string[] = [];

const serve = (worker: { run(): Promise<void>; shutdown(): void }, name: string): Readonly<{ stop: () => Promise<void> }> => {
  let stopping = false;
  const over = worker.run().then(() => { if (!stopping) faults.push(`${name} ended by itself`); }, (error: unknown) => { faults.push(`${name} failed: ${String(error)}`); });
  return { stop: async () => {
    if (!stopping) { stopping = true; try { worker.shutdown(); } catch (error) { faults.push(`${name} did not stop: ${String(error)}`); } }
    // A Worker that failed may never end its run.
    const ended = await Promise.race([over.then(() => true), sleep(20_000, false, { ref: false })]);
    if (!ended) say(`note: ${name} still ran 20 s after it was stopped`);
  } };
};
const activities = () => createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 1_800_000, effects: () => never.promise });

/** A Worker with an empty cache in place of the one before. */
async function begin(variant: Variant): Promise<void> {
  assert.equal(engine, undefined);
  places = suppliers[variant]();
  engine = serve(await openEngineWorker({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
    activities: activities(), ...workflowPolls, ...(places === null ? {} : { tuner: tunerOf(places) }) }), "the engine's Worker");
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
const seen = (): string => places === null ? "" : `; places: ${places.summary()}`;

/** `chains` wake while no Worker runs, and a new one finds them all. */
async function restart(label: string, variant: Variant, chains: readonly Chain[], withinMs: number): Promise<void> {
  await end();
  await sleep(leftAloneMs);
  const stands = await Promise.all(chains.map(describe));
  await wake(chains);
  await begin(variant);
  const from = Date.now();
  const until = Math.min(from + withinMs, from + lastWordMs - process.uptime() * 1_000);
  const rebuilt = await watched(chains, stands, from, until);
  say(`restart: ${label}, ${variant}: ${words(rebuilt, until - from)}${seen()}`);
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
async function warm(variant: Variant, program: JsonValue): Promise<readonly string[]> {
  await begin(variant);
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
async function besides(variant: Variant, cold: readonly Chain[], program: JsonValue): Promise<void> {
  await end();
  await sleep(leftAloneMs);
  const inMemory = await warm(variant, program);
  const stands = await Promise.all(cold.map(describe));
  const from = Date.now();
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
  say(`beside ${String(cold.length)} cold, ${variant}: 60 starts ${spread(begun.tookMs)}${failures(begun.failed)}; the first command ${inSeconds(commandsMs[0] ?? 0)} s, all ${String(commandsMs.length)} ${spread(commandsMs)}; ` +
    `${words(rebuilt, 240_000)}${seen()}`);
}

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
