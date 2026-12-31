/**
 * A probe that is never merged: how long a step takes that publishes up to 2 MiB beside 240 open tasks, on a real server
 * and in the SDK's sandbox. It asserts only that every step commits; the numbers are printed, one line each.
 *
 * `probe/step-meter.cjs` times each entry into Workflow code, which the SDK ends after 5 s. Run without `--test`, so that the
 * preload reaches this process and its threads.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { cpus, loadavg } from "node:os";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling, type HostConfig, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, createHostWorker, type EffectResult } from "@bpmn-lean/temporal-host/worker";

import { flows, model, service, user } from "./fixtures/service-tasks.ts";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { canonicalBytes, chainCapacity } = await load<typeof import("../src/capacity.ts")>("capacity");
const { handlerQueue } = await load<typeof import("../src/handler-queue.ts")>("handler-queue");
const { createMemoryProcessHost } = await load<typeof import("../src/memory-host.ts")>("memory-host");
const { publicationQuery } = await load<typeof import("../src/protocol.ts")>("protocol");
const { PageKind } = await load<typeof import("../src/publication.ts")>("publication");

const KiB = 1_024;
const effect = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };
const success: EffectResult = { kind: EffectResultKind.Success, outputs: [] };
const queue = `segmented-step-${randomUUID()}`;
const config: HostConfig = { scheduling: Scheduling.Durable, historyEventBudget: null };
const openTasks = 240;
const times = 4;

const record = process.env["STEP_RECORD"] ?? assert.fail("STEP_RECORD names the meter's file");
const failures: string[] = [];
let place = 0;
const say = (line: string): void => { process.stdout.write(`PROBE ${line}\n`); };

type Entry = Readonly<{ what: string; jobs: string; ms: number; cpuMs: number; waitMs: number; limit?: number; failed?: string; heapMB?: number }>;
/** What the meter wrote since the last look. */
async function entries(): Promise<readonly Entry[]> {
  await sleep(100);
  const lines = existsSync(record) ? readFileSync(record, "utf8").split("\n").filter((line) => line !== "") : [];
  const fresh = lines.slice(place).map((line) => JSON.parse(line) as Entry);
  place = lines.length;
  return fresh;
}
/** The longest entries of all, which the 5 s are to be held against. */
let slowest: readonly (Entry & Readonly<{ label: string }>)[] = [];
async function report(label: string): Promise<void> {
  const timed = (await entries()).filter(({ what }) => what !== "heap");
  slowest = [...slowest, ...timed.map((entry) => ({ ...entry, label }))].sort((left, right) => right.ms - left.ms).slice(0, 8);
  const longest = Math.max(0, ...timed.map(({ ms }) => ms));
  say(`${label}: longest entry ${String(longest)} ms; ${timed.map(({ what, jobs, ms, cpuMs, waitMs, failed }) =>
    `${what}${jobs === "" ? "" : `(${jobs})`} ${String(ms)} ms, cpu ${String(cpuMs)}, waited ${String(waitMs)}${failed === undefined ? "" : `, FAILED ${failed}`}`).join("; ")}`);
}

const living = new Set<string>();
/**
 * Each part on its own, so that one that fails or takes four minutes leaves the numbers of the others: its instances are
 * ended, or a Workflow Task that fails for its length would stop the next Worker too.
 */
async function part(label: string, run: () => Promise<void>): Promise<void> {
  const over = new AbortController();
  const late = sleep(240_000, undefined, { signal: over.signal }).then(() => { throw new Error("not done within four minutes"); });
  late.catch(() => {});
  try { await Promise.race([run(), late]); } catch (error) {
    failures.push(`${label}: ${String(error)}`);
    say(`${label} FAILED: ${error instanceof Error ? `${error.stack ?? error.message} cause ${String(error.cause)}` : String(error)}`);
    await report(`${label}, entries before it failed`);
    for (const id of living) await environment.client.workflow.getHandle(id).terminate().catch(() => {});
    await emptyCache();
  } finally {
    over.abort();
    living.clear();
  }
}

/** `rounds` rounds of three automatic steps follow each completion of `Go`, `asked` after a service answered. */
async function program(rounds: number, asked: boolean, holding: boolean): Promise<JsonValue> {
  const inner = [["Event_Begin", "Activity_Check"], ["Activity_Check", "Activity_Price"], ["Activity_Price", "Activity_Book"], ["Activity_Book", "Event_Done"]]
    .map(([from, to], index) => `<bpmn:sequenceFlow id="Flow_i${String(index)}" sourceRef="${from!}" targetRef="${to!}"/>`).join("");
  const positions = `<bpmn:subProcess id="Activity_Position"><bpmn:multiInstanceLoopCharacteristics isSequential="true"><bpmn:loopCardinality>${String(rounds)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>
    <bpmn:startEvent id="Event_Begin"/><bpmn:manualTask id="Activity_Check"/><bpmn:manualTask id="Activity_Price"/><bpmn:manualTask id="Activity_Book"/><bpmn:endEvent id="Event_Done"/>${inner}</bpmn:subProcess>`;
  const approvals = `<bpmn:userTask id="Activity_Approve"><bpmn:multiInstanceLoopCharacteristics><bpmn:loopCardinality>${String(openTasks)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask><bpmn:endEvent id="Approved"/>`;
  return await model('<bpmn:parallelGateway id="Fork"/><bpmn:exclusiveGateway id="Again"/>', approvals, user("Go"), asked ? service("Ask") : "", positions,
    holding ? service("Hold") : user("Rest"),
    flows(["Start", "Fork"], ["Fork", "Activity_Approve"], ["Activity_Approve", "Approved"], ["Fork", holding ? "Hold" : "Rest"], [holding ? "Hold" : "Rest", "End"],
      ["Fork", "Again"], ["Again", "Go"], ...asked ? [["Go", "Ask"], ["Ask", "Activity_Position"]] as const : [["Go", "Activity_Position"]] as const, ["Activity_Position", "Again"]));
}
const start = (instanceId: string): JsonValue => ({ kind: "start", commandId: "start", instanceId, variables: [] });
const going = (instanceId: string, activation: number): JsonValue => ({ kind: "command", commandId: `go-${String(activation)}`,
  occurrence: { processInstanceId: instanceId, elementId: "Go", activation }, action: { kind: "completeUserTask", values: [] } });

/** What one completion of `Go` publishes with `rounds` rounds, and the bytes of the state it leaves, on the memory host. */
async function published(rounds: number): Promise<Readonly<{ bytes: number; steps: number; state: number; parts: number }>> {
  const host = createMemoryProcessHost({ taskQueue: "measure" });
  const instanceId = randomUUID();
  assert.equal((await host.start({ workflowId: "W", program: await program(rounds, false, false), config, start: start(instanceId) })).outcome, "committed");
  let { revision } = await host.hostView("W");
  const first = revision;
  assert.equal((await host.command("W", going(instanceId, 1))).outcome, "committed");
  let [bytes, parts] = [0, 0];
  for (;;) {
    const page = await host.publication("W", revision);
    assert.ok(page.kind === PageKind.Available);
    for (const batch of [...page.execution, ...page.occurrences]) bytes += canonicalBytes(batch);
    parts += page.execution.length;
    const through = page.execution.at(-1)?.throughRevision ?? page.headRevision;
    revision = through;
    if (through === page.headRevision) return { bytes, steps: through - first, state: canonicalBytes(await host.state("W")), parts };
  }
}
/** Rounds that publish 97 % of `target`: revisions and activations grow a digit as an instance goes on. */
async function roundsFor(target: number): Promise<number> {
  const [few, more] = [await published(20), await published(40)];
  const each = (more.bytes - few.bytes) / 20;
  return Math.floor((target * 0.97 - (few.bytes - 20 * each)) / each);
}

let environment: TestWorkflowEnvironment;
let client: ProcessClient;
let stopHandlers: () => Promise<void>;
let engine: Readonly<{ stop: () => Promise<void> }>;
const gates = new Map<string, PromiseWithResolvers<EffectResult>>();

/** The engine's Worker alone, so that it can be replaced while a service step is under way; a new one holds no instance in memory. */
async function engineWorker(): Promise<Readonly<{ stop: () => Promise<void> }>> {
  const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue: queue, scriptTimeoutMs: 1_000, effects: [] });
  const over = worker.run().catch((error: unknown) => {
    failures.push(`the Worker stopped: ${String(error)}`);
    say(`THE WORKER STOPPED BY ITSELF: ${String(error)}`);
  });
  return { stop: async () => { if (worker.getState() === "RUNNING") worker.shutdown(); await over; } };
}
async function emptyCache(): Promise<void> {
  await engine.stop();
  engine = await engineWorker();
  await entries();
}

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "segmented-step",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  const handlers = await Worker.create({ connection: environment.nativeConnection, taskQueue: handlerQueue(queue, effect), identity: "handlers",
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 900_000, effects: async ({ occurrence }) =>
      occurrence.elementId === "Hold" ? await (gates.get(occurrence.processInstanceId) ?? assert.fail("a held step has a gate")).promise : success }) } });
  const serving = handlers.run();
  stopHandlers = async () => { handlers.shutdown(); await serving; };
  engine = await engineWorker();
  client = new ProcessClient(environment.client, queue);
});

after(async () => {
  await engine.stop();
  await stopHandlers();
  await environment.teardown();
});

const runIdOf = async (id: string): Promise<string> => (await environment.client.workflow.getHandle(id).describe()).runId;
async function until<T>(label: string, read: () => Promise<T>, done: (value: T) => boolean, withinMs = 90_000): Promise<T> {
  const stop = Date.now() + withinMs;
  for (;;) {
    const value = await read();
    if (done(value)) return value;
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(withinMs)} ms`);
    await sleep(100);
  }
}
/** The instance stands at `Go` for the `activation`th time. */
const standing = (id: string, activation: number) => until(`Go ${String(activation)}`, () => client.hostView(id),
  ({ view }) => view?.openWaits.some((wait) => wait.id.elementId === "Go" && wait.id.activation === activation) === true);

async function begun(wire: JsonValue): Promise<Readonly<{ id: string; instanceId: string; firstRun: string }>> {
  const instanceId = randomUUID();
  const id = `segmented-step-${instanceId}`;
  living.add(id);
  assert.equal((await client.start({ workflowId: id, program: wire, config, start: start(instanceId) })).outcome, "committed");
  return { id, instanceId, firstRun: await runIdOf(id) };
}
/** The time of one completion of `Go` as the client sees it. */
async function completed(id: string, instanceId: string, activation: number): Promise<number> {
  const at = performance.now();
  const result = await client.command(id, going(instanceId, activation));
  assert.equal(result.outcome, "committed", JSON.stringify(result));
  return Math.round(performance.now() - at);
}

/** Reads what the Run published to its end, one Query after the other. */
async function readBack(id: string, runId: string): Promise<Readonly<{ first: number; longest: number; all: number; pages: number; bytes: number }>> {
  const handle = environment.client.workflow.getHandle(id, runId);
  const spent: number[] = [];
  let [afterRevision, bytes] = [0, 0];
  for (;;) {
    const at = performance.now();
    const page = await handle.query(publicationQuery, afterRevision, 100);
    spent.push(performance.now() - at);
    // A later Run answers for its own revisions alone, and says where they begin.
    if (page.kind === PageKind.Gap) { afterRevision = page.retainedAfterRevision; continue; }
    bytes += canonicalBytes(page);
    const through = page.execution.at(-1)?.throughRevision ?? page.headRevision;
    if (through === page.headRevision) break;
    afterRevision = through;
  }
  return { first: Math.round(spent[0]!), longest: Math.round(Math.max(...spent)), all: Math.round(spent.reduce((sum, ms) => sum + ms, 0)), pages: spent.length, bytes };
}
const told = ({ first, longest, all, pages, bytes }: Awaited<ReturnType<typeof readBack>>): string =>
  `first page ${String(first)} ms, longest ${String(longest)} ms, ${String(pages)} pages in ${String(all)} ms, ${String(bytes)} bytes`;

/** The process's memory, and the heap of the Workflows' thread, after a collection in both. */
async function memory(label: string, id: string): Promise<void> {
  await entries();
  writeFileSync(`${record}.gc`, "");
  await client.hostView(id);
  const heap = (await entries()).find(({ what }) => what === "heap")?.heapMB;
  (globalThis as { gc?: () => void }).gc?.();
  await sleep(1_000);
  const { rss, heapUsed } = process.memoryUsage();
  say(`memory, ${label}: process ${String(Math.round(rss / 1e6))} MB, heap of the main thread ${String(Math.round(heapUsed / 1e6))} MB, heap of the Workflows' thread ${String(heap)} MB`);
}

function timeOf({ eventTime }: RunHistoryEvent): number {
  assert.ok(eventTime != null, "an Event has a time");
  return Number(String(eventTime.seconds ?? 0)) * 1_000 + (eventTime.nanos ?? 0) / 1_000_000;
}
/** The Workflow Tasks of the chain that took 100 ms and more as the server saw them, and the ones that failed or timed out. */
async function tasks(label: string, id: string): Promise<void> {
  const runs = await chainHistories(environment.client, id);
  const long = runs.flatMap(({ events }, run) => {
    const begunAt = new Map(events.flatMap((event) => event.workflowTaskStartedEventAttributes == null ? [] : [[String(event.eventId), timeOf(event)] as const]));
    return events.flatMap((event) => {
      const ended = event.workflowTaskCompletedEventAttributes;
      const failed = event.workflowTaskFailedEventAttributes ?? event.workflowTaskTimedOutEventAttributes;
      const at = begunAt.get(String((ended ?? failed)?.startedEventId));
      if (at === undefined) return [];
      const ms = Math.round(timeOf(event) - at);
      return failed != null ? [`run ${String(run + 1)} FAILED after ${String(ms)}`] : ms >= 100 ? [`run ${String(run + 1)} ${String(ms)}`] : [];
    });
  });
  say(`${label}: ${String(runs.length)} Runs of ${runs.map(({ events }) => String(events.length)).join(", ")} Events; Workflow Tasks of 100 ms and more: ${long.join("; ")}`);
}

const sizes = [512, 1_024, 2_048] as const;

test("the time of a step that publishes up to 2 MiB", async () => {
  say(`machine: ${String(cpus().length)} × ${cpus()[0]?.model ?? "?"}, load ${loadavg().map((load) => load.toFixed(2)).join(" ")}, Node ${process.version}`);
  const rounds = new Map<number, number>();
  for (const size of sizes) {
    const count = await roundsFor(size * KiB);
    const { bytes, steps, state, parts } = await published(count);
    assert.ok(bytes <= chainCapacity.inputPublicationBytes && bytes > 0.9 * size * KiB, `${String(bytes)} bytes for ${String(size)} KiB`);
    rounds.set(size, count);
    say(`${String(size)} KiB: ${String(count)} rounds, ${String(steps)} micro-steps, ${String(bytes)} bytes in ${String(parts)} parts beside a state of ${String(state)} bytes`);
  }
  await entries();

  const closed: { readonly size: number; readonly id: string; readonly run: string }[] = [];
  for (const size of sizes) {
    await part(`${String(size)} KiB after a completion`, async () => {
      const { id, instanceId, firstRun } = await begun(await program(rounds.get(size)!, false, false));
      await report(`${String(size)} KiB, start with ${String(openTasks)} tasks`);
      for (let step = 1; step <= times; step += 1) {
        const ms = await completed(id, instanceId, step);
        await report(`${String(size)} KiB after a completion, ${String(step)}: client ${String(ms)} ms`);
        await standing(id, step + 1);
        await report(`${String(size)} KiB after a completion, ${String(step)}, until the next Run stands and answers`);
      }
      await tasks(`${String(size)} KiB after a completion`, id);
      // At 512 KiB only the last step fills the first Run, which ends a moment after it answered.
      await until("the end of the first Run", () => runIdOf(id), (run) => run !== firstRun, 10_000);
      closed.push({ size, id, run: firstRun });
    });
    await part(`${String(size)} KiB after a service's answer`, async () => {
      const { id, instanceId } = await begun(await program(rounds.get(size)!, true, false));
      await entries();
      for (let step = 1; step <= times; step += 1) {
        const at = performance.now();
        await completed(id, instanceId, step);
        await standing(id, step + 1);
        await report(`${String(size)} KiB after a service's answer, ${String(step)}: there after ${String(Math.round(performance.now() - at))} ms, Queries included`);
      }
      await tasks(`${String(size)} KiB after a service's answer`, id);
    });
  }

  await part("two chains at once", async () => {
    const wire = await program(rounds.get(2_048)!, false, false);
    const chains = [await begun(wire), await begun(wire)];
    for (let step = 1; step <= times; step += 1) {
      await entries();
      const spent = await Promise.all(chains.map(({ id, instanceId }) => completed(id, instanceId, step)));
      await report(`two chains at once, 2,048 KiB each, ${String(step)}: clients ${spent.join(" and ")} ms`);
      await Promise.all(chains.map(({ id }) => standing(id, step + 1)));
    }
    for (const { id } of chains) await tasks("two chains at once", id);
  });

  for (const { size, id, run } of closed) {
    for (let time = 1; time <= 3; time += 1) {
      await part(`${String(size)} KiB read back from a closed Run`, async () => {
        await emptyCache();
        const read = await readBack(id, run);
        await report(`${String(size)} KiB, closed Run, cache empty, ${String(time)}: ${told(read)}`);
      });
    }
  }

  await part("a Run that holds three steps", async () => {
    await emptyCache();
    const instanceId = randomUUID();
    const gate = Promise.withResolvers<EffectResult>();
    gates.set(instanceId, gate);
    const id = `segmented-step-${instanceId}`;
    living.add(id);
    try {
      const wire = await program(rounds.get(2_048)!, false, true);
      assert.equal((await client.start({ workflowId: id, program: wire, config, start: start(instanceId) })).outcome, "committed");
      const run = await runIdOf(id);
      await memory("before the three steps", id);
      for (let step = 1; step <= 3; step += 1) {
        const ms = await completed(id, instanceId, step);
        await report(`step ${String(step)} of three in one Run: client ${String(ms)} ms`);
        await standing(id, step + 1);
        await memory(`after step ${String(step)} of three`, id);
      }
      assert.equal(await runIdOf(id), run, "the Run waits for its service step");
      for (let time = 1; time <= 3; time += 1) {
        await entries();
        await report(`three steps, running Run in memory, ${String(time)}: ${told(await readBack(id, run))}`);
      }
      for (let time = 1; time <= 3; time += 1) {
        await emptyCache();
        await report(`three steps, running Run, cache empty, ${String(time)}: ${told(await readBack(id, run))}`);
      }
      gate.resolve(success);
      await until("the next Run", () => runIdOf(id), (next) => next !== run);
      await tasks("a Run that held three steps", id);
      await memory("after the next Run began", id);
      for (let time = 1; time <= 3; time += 1) {
        await emptyCache();
        await report(`three steps, closed Run, cache empty, ${String(time)}: ${told(await readBack(id, run))}`);
      }
    } finally {
      gate.resolve(success);
    }
  });

  for (const { label, what, jobs, ms, cpuMs } of slowest) say(`slowest: ${String(ms)} ms, cpu ${String(cpuMs)}, ${String(Math.round(ms / 50))} % of 5 s, ${what}(${jobs}), ${label}`);
  say(`failures: ${failures.length === 0 ? "none" : failures.join(" | ")}`);
  assert.deepEqual(failures, []);
});
