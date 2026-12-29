/**
 * Trial, never to land: what the polls of the engine's Worker (`workflowPolls` in `worker.ts`) do for instances whose Worker was replaced,
 * for their first command, and for ordinary commands. The Workers are the shipped process; on this branch alone `TRIAL_POLLS` changes
 * their setting. Every setting runs the same steps on one machine, today's first and last, so that neither the machine nor the order decides.
 *
 * Expected, written before the run (29 December 2026, from the sources of the server 1.31.2 and the SDK 1.27.0):
 * - Unset (1 poll on the common queue, 4 on the Worker's own): 300 one after the other in 15 to 17 s, also with two Workers; 1,000 at 8 at
 *   once, all after a start, in 16 to 20 s. First commands at rest hardly wait, those right after a round up to 0.1 or 0.2 s.
 * - 16 at 0.5 (8 and 8): 300 one after the other in 5 to 7 s, no wait that looks like 0.1 s; 1,000 in 8 to 12 s; first commands right
 *   after a round as fast as at rest.
 * - 8 at 0.5 (4 and 4) and 10 at 0.2 (2 and 8): one after the other hardly better than unset, since each partition lends its only poll
 *   away. If 4 are as good as 8, the reason given for eight is wrong.
 * - Ordinary commands, alone, 16 at once and beside rounds: no setting slower than unset by more than the two unset runs differ.
 * - A command beside replays of long histories: 20 to 60 ms longer than alone, not seconds. Seconds would mean that one replay ends
 *   before anything else has its turn.
 */
import { execFile, spawn, type ChildProcess } from "node:child_process";
import { randomUUID } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { availableParallelism, totalmem } from "node:os";
import { setTimeout as pause } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";
import { getHeapStatistics } from "node:v8";

import { EngineDefinitionStartStatus, createEngineHostRuntime, startBpmnDefinitionVersion } from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { cibProfile, deployed, limits, sha256 } from "./support.ts";

const { BpmnProcessOperationsGateway, BpmnProcessWorkGateway } = await import(new URL("../../../platform/foundation/engine-gateway/dist/index.js", import.meta.url).href) as
  typeof import("../../../platform/foundation/engine-gateway/src/index.ts");

const minuteMs = 60_000;
const beganMs = performance.now();
/** No step begins after this, and at the end the table is printed whatever still runs: the job ends at 20 minutes, its build included. */
const lastStepMs = 12 * minuteMs;
const endMs = 15 * minuteMs;
const questionLimitMs = 30_000;
const roundLimitMs = 90_000;
const buildLimitMs = 4 * minuteMs;
const taskQueue = `polls-${randomUUID()}`;
const elapsed = () => performance.now() - beganMs;
const told = (label: string, value: unknown = "") => { console.log(`${(elapsed() / 1_000).toFixed(1)} s ${label} ${typeof value === "string" ? value : JSON.stringify(value)}`); };

interface Row {
  readonly step: string; readonly workers: number; readonly instances: number; readonly atOnce: number; readonly asked: number; readonly failed: number;
  readonly median: number; readonly p95: number; readonly longest: number;
  /** All of them, the mean of the rounds, `null` for commands. */
  readonly all: number | null;
  /** Processor time a question took of the Workers, the Temporal server and the asking process. */
  readonly cpu: readonly [worker: number, server: number, asker: number] | null;
}
const rows: Row[] = [];
const leftOut: string[] = [];

const at = (sorted: readonly number[], share: number): number => sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * share))] ?? Number.NaN;
function note(row: Omit<Row, "median" | "p95" | "longest" | "asked">, times: readonly number[]): void {
  const sorted = times.toSorted((left, right) => left - right);
  const noted: Row = { ...row, asked: times.length, median: at(sorted, 0.5), p95: at(sorted, 0.95), longest: sorted.at(-1) ?? Number.NaN };
  rows.push(noted);
  told("row", noted);
}

/** Runs `step` unless the time is over; a step that fails is told and does not take the others with it. */
async function step(name: string, run: () => Promise<void>): Promise<void> {
  if (elapsed() > lastStepMs) {
    leftOut.push(`${name}: no time left`);
    return;
  }
  told("step", name);
  try {
    await run();
  } catch (error) {
    leftOut.push(`${name}: ${String(error)}`);
    console.error(error);
  }
}

async function within<T>(limitMs: number, answer: Promise<T>): Promise<T> {
  const over = new AbortController();
  try {
    return await Promise.race([answer, pause(limitMs, undefined, { signal: over.signal }).then(() => { throw new Error(`no answer within ${String(limitMs)} ms`); })]);
  } finally {
    over.abort();
  }
}

/** Calls `work` for each item, `atOnce` at a time, and begins none after `limitMs`. */
async function each<T>(items: readonly T[], atOnce: number, limitMs: number, work: (item: T) => Promise<void>): Promise<void> {
  const until = performance.now() + limitMs;
  const left = items.values();
  await Promise.all(Array.from({ length: atOnce }, async () => {
    for (const item of left) {
      if (performance.now() > until) return;
      await work(item);
    }
  }));
}

// ---- processes

const main = fileURLToPath(new URL("../../temporal-host/dist/evaluation-worker-main.js", import.meta.url));
const environment = await createCachedLocalEnvironment({ identity: "list-answers", downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
const namespace = environment.namespace ?? "default";
/** One setting of the Workers; an empty one leaves the SDK its own. */
type Polls = Readonly<{ maxConcurrentWorkflowTaskPolls?: number; nonStickyToStickyPollRatio?: number }>;
let polls: Polls = {};
const settings = (index: number): NodeJS.ProcessEnv => ({
  ...process.env, TRIAL_POLLS: JSON.stringify(polls), BPMN_TEMPORAL_ADDRESS: environment.address, BPMN_TEMPORAL_TLS: "off", BPMN_TEMPORAL_NAMESPACE: namespace, BPMN_TEMPORAL_TASK_QUEUE: taskQueue,
  BPMN_WORKER_IDENTITY: `worker-${String(index)}`, BPMN_WORKER_HEALTH_PORT: String(18_080 + index), BPMN_WORKER_SCRIPT_TIMEOUT_MS: "1000",
  BPMN_WORKER_EFFECTS_JSON: JSON.stringify([{ protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1", result: { kind: "technicalFailure" } }]),
});
let workers: ChildProcess[] = [];

async function startWorkers(count: number): Promise<void> {
  const from = performance.now();
  workers = Array.from({ length: count }, (_, index) => spawn(process.execPath, [main], { env: settings(index), stdio: ["ignore", "ignore", "inherit"] }));
  for (let index = 0; index < count; index += 1) {
    const until = performance.now() + minuteMs;
    while (!await fetch(`http://127.0.0.1:${String(18_080 + index)}/readyz`, { signal: AbortSignal.timeout(2_000) }).then(({ status }) => status === 204, () => false)) {
      if (performance.now() > until) throw new Error(`Worker ${String(index)} is not ready`);
      await pause(100);
    }
  }
  told(`${String(count)} Worker(s) ready after ms`, Math.round(performance.now() - from));
}

async function stopWorkers(): Promise<void> {
  await Promise.all(workers.map(async (worker) => {
    if (worker.exitCode !== null || worker.signalCode !== null) return;
    const ended = new Promise<void>((resolve) => { worker.once("exit", () => { resolve(); }); });
    worker.kill("SIGTERM");
    await within(30_000, ended).catch(() => { worker.kill("SIGKILL"); });
  }));
  workers = [];
}

async function restart(count: number): Promise<void> {
  await stopWorkers();
  await startWorkers(count);
}

const serverPids = readdirSync("/proc").filter((name) => {
  try { return /^\d+$/u.test(name) && readFileSync(`/proc/${name}/cmdline`, "utf8").includes("start-dev"); } catch { return false; }
});
/** Processor time of a process so far, in ms: Linux counts it in ticks of 10 ms. */
function cpuOf(pid: string): number {
  const fields = readFileSync(`/proc/${pid}/stat`, "utf8").replace(/^.*\) /u, "").split(" ");
  return 10 * (Number(fields[11]) + Number(fields[12]));
}
const sum = (values: readonly number[]): number => values.reduce((total, value) => total + value, 0);
const cpuNow = () => [sum(workers.map(({ pid }) => cpuOf(String(pid)))), sum(serverPids.map(cpuOf)), sum(Object.values(process.cpuUsage())) / 1_000] as const;
const memory = () => workers.map(({ pid }) => /VmRSS:\s*(\d+)/u.exec(readFileSync(`/proc/${String(pid)}/status`, "utf8"))?.[1]).map((kb) => `${String(Math.round(Number(kb) / 1_024))} MB`);

// ---- the engine's instances

const loop = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D" targetNamespace="urn:bpmn-lean:trial">
  <process id="Loop" isExecutable="true">
    <startEvent id="S"/><userTask id="T" name="Look"/><exclusiveGateway id="G" default="FE"/><endEvent id="E"/>
    <sequenceFlow id="F0" sourceRef="S" targetRef="T"/><sequenceFlow id="F1" sourceRef="T" targetRef="G"/><sequenceFlow id="FE" sourceRef="G" targetRef="E"/>
    <sequenceFlow id="FB" sourceRef="G" targetRef="T"><conditionExpression xsi:type="tFormalExpression">\${again}</conditionExpression></sequenceFlow>
  </process>
</definitions>`);

const runtime = createEngineHostRuntime({ address: environment.address, tls: null, namespace, connectTimeoutMs: 10_000, served: servesEverything, taskQueue,
  reportFailure: (error) => { console.error("the engine gave no answer", String(error)); } });
const { host } = runtime;
const operations = new BpmnProcessOperationsGateway(host);
const work = new BpmnProcessWorkGateway(host);
const placeOf = (id: string) => ({ locator: work.canonicalLocator(id), hostingProcessInstanceId: id });
const workflowIdOf = (id: string) => processInstanceWorkflowId(taskQueue, id);

async function stored(bytes: Uint8Array, expectedProcessId: string) {
  return { host, bytes, sourceId: expectedProcessId, expectedSha256: await sha256(bytes), profile: await cibProfile(), expectedProcessId, version: 1, limits };
}

type Model = Awaited<ReturnType<typeof stored>>;
async function start(model: Model, prefix: string, from: number, count: number): Promise<string[]> {
  const ids = Array.from({ length: count }, (_, index) => `${prefix}-${String(from + index)}`);
  const began = performance.now();
  const begun: string[] = [];
  await each(ids, 8, 2 * minuteMs, async (processInstanceId) => {
    const { status } = await within(questionLimitMs, startBpmnDefinitionVersion({ ...model, processInstanceId, initialVariables: [{ name: "again", value: { kind: "boolean", value: true } }] }));
    if (status !== EngineDefinitionStartStatus.Started) throw new Error(`${processInstanceId}: ${status}`);
    begun.push(processInstanceId);
  });
  if (begun.length < count) throw new Error(`only ${String(begun.length)} of ${String(count)} started`);
  told(`${String(count)} instances ${prefix} started in ms`, Math.round(performance.now() - began));
  return ids;
}

/** The occurrence of the task each instance waits at. */
const activations = new Map<string, number>();
async function complete(id: string): Promise<void> {
  const activation = activations.get(id) ?? 1;
  const result = await within(questionLimitMs, work.completeWork({ ...placeOf(id), stimulus: { kind: "completeUserTaskInstance", commandId: randomUUID(),
    taskId: { processInstanceId: id, elementId: "T", activation }, submittedValues: [] } }, Infinity));
  if (result.kind !== "semantic" || result.outcome !== "committed") throw new Error(`${id}: ${JSON.stringify(result)}`);
  activations.set(id, activation + 1);
}

// ---- the questions

type Question = (id: string) => Promise<boolean>;
/** What the incident list asks per instance. */
const incidentsOf: Question = async (id) => {
  const answer = await operations.observeIncidents(placeOf(id));
  return answer.status === "observed" && answer.incidents.length === 0;
};

interface Asked { readonly times: number[]; failed: number; allMs: number }
async function ask(question: Question, ids: readonly string[], atOnce: number): Promise<Asked> {
  const asked: Asked = { times: [], failed: 0, allMs: 0 };
  const from = performance.now();
  await each(ids, atOnce, roundLimitMs, async (id) => {
    const began = performance.now();
    const answered = await within(questionLimitMs, question(id)).catch(() => false);
    asked.times.push(performance.now() - began);
    if (!answered) asked.failed += 1;
  });
  asked.allMs = performance.now() - from;
  // What the round's own end left out is no answer either.
  asked.failed += ids.length - asked.times.length;
  return asked;
}

async function rounds(name: string, question: Question, ids: readonly string[], atOnce: number, repeats: number): Promise<void> {
  const [times, all]: [number[], number[]] = [[], []];
  let failed = 0;
  const before = cpuNow();
  for (let repeat = 0; repeat < repeats; repeat += 1) {
    const asked = await ask(question, ids, atOnce);
    times.push(...asked.times);
    all.push(asked.allMs);
    failed += asked.failed;
  }
  const after = cpuNow();
  const share = (index: 0 | 1 | 2) => (after[index] - before[index]) / times.length;
  note({ step: name, workers: workers.length, instances: ids.length, atOnce, failed, all: sum(all) / all.length, cpu: [share(0), share(1), share(2)] }, times);
}

/**
 * The time of a command, one after the other with a short pause, alone (`atOnce` 0) or while rounds over `ids` run beside it. It ends after
 * 60 commands, `once` with the one round it stands beside, and after 40 s in any case.
 */
async function commands(name: string, doers: readonly string[], ids: readonly string[], atOnce: number, once = false): Promise<void> {
  const [times, all]: [number[], number[]] = [[], []];
  let [failed, over, roundOver, unanswered] = [0, false, atOnce === 0, 0];
  const beside = (async () => {
    while (atOnce > 0 && !over) {
      const asked = await ask(incidentsOf, ids, atOnce);
      all.push(asked.allMs);
      unanswered += asked.failed;
      if (once) break;
    }
    roundOver = true;
  })();
  const until = performance.now() + 40_000;
  for (let index = 0; performance.now() < until && (once ? !roundOver || index < 5 : index < 60); index += 1) {
    const began = performance.now();
    await complete(doers[index % doers.length]!).catch((error: unknown) => { failed += 1; console.error(String(error)); });
    times.push(performance.now() - began);
    await pause(20);
  }
  over = true;
  await beside;
  if (unanswered > 0) leftOut.push(`${name}: ${String(unanswered)} questions beside it had no answer`);
  note({ step: name, workers: workers.length, instances: ids.length, atOnce, failed, all: all.length === 0 ? null : sum(all) / all.length, cpu: null }, times);
}

async function timed(times: number[], id: string): Promise<boolean> {
  const began = performance.now();
  const done = await complete(id).then(() => true, (error: unknown) => { console.error(String(error)); return false; });
  times.push(performance.now() - began);
  return done;
}

/** One command to each of `ids`, one after the other: until it, no Worker holds the instance as its own. */
async function firstCommands(name: string, ids: readonly string[]): Promise<void> {
  const times: number[] = [];
  let failed = 0;
  await each(ids, 1, 40_000, async (id) => {
    if (!await timed(times, id)) failed += 1;
    await pause(20);
  });
  note({ step: name, workers: workers.length, instances: ids.length, atOnce: 1, failed: failed + ids.length - times.length, all: null, cpu: null }, times);
}

/** `repeats` commands to each of `ids`, 16 instances at a time. */
async function crowd(name: string, ids: readonly string[], repeats: number): Promise<void> {
  const times: number[] = [];
  let failed = 0;
  const [from, before] = [performance.now(), cpuNow()];
  await each(ids, 16, 40_000, async (id) => {
    for (let repeat = 0; repeat < repeats; repeat += 1) if (!await timed(times, id)) failed += 1;
  });
  const [all, after] = [performance.now() - from, cpuNow()];
  const share = (index: 0 | 1 | 2) => (after[index] - before[index]) / times.length;
  note({ step: name, workers: workers.length, instances: ids.length, atOnce: 16, failed: failed + ids.length * repeats - times.length, all, cpu: [share(0), share(1), share(2)] }, times);
}

async function events(ids: readonly string[]): Promise<number> {
  const lengths: number[] = [];
  for (const id of ids.slice(0, 5)) lengths.push((await environment.client.workflow.getHandle(workflowIdOf(id)).describe()).historyLength);
  return at(lengths.toSorted((left, right) => left - right), 0.5);
}

// ---- the measurement

const ms = (value: number | null): string => value === null || Number.isNaN(value) ? "-" : value < 100 ? value.toFixed(1) : value.toFixed(0);
function table(): string {
  const lines = rows.map((row) => [row.step, row.workers, row.instances, row.atOnce, row.asked, row.failed, ms(row.median), ms(row.p95), ms(row.longest), ms(row.all),
    ...row.cpu === null ? ["-", "-", "-"] : row.cpu.map(ms)].join(" | "));
  return ["What | Workers | Open | At once | Measured | Failed | Median ms | p95 ms | Longest ms | All ms | CPU Worker | CPU server | CPU asker",
    "--- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | ---", ...lines].map((line) => `| ${line} |`).join("\n");
}

const facts: Record<string, unknown> = { cores: availableParallelism(), memoryGb: Math.round(totalmem() / 2 ** 30), heapLimitMb: Math.round(getHeapStatistics().heap_size_limit / 2 ** 20), node: process.version };
const report = () => { console.log(`\nFACTS ${JSON.stringify(facts)}\nLEFT OUT ${JSON.stringify(leftOut)}\n\n${table()}`); };
setTimeout(() => {
  leftOut.push("the time was over within a step");
  for (const worker of workers) worker.kill("SIGKILL");
  report();
  process.exit(1);
}, endMs - elapsed()).unref();
try {
  await promisify(execFile)(process.execPath, [main, "create-population"], { env: settings(0), timeout: minuteMs });
  await startWorkers(1);
  const looping = await stored(loop, "Loop");
  await deployed(looping);

  const tasks = await start(looping, "task", 0, 1_000);
  const long = await start(looping, "long", 0, 24);
  const from = performance.now();
  await each(long, 16, buildLimitMs, async (id) => {
    for (let done = 0; done < 197 && performance.now() - from < buildLimitMs; done += 1) await complete(id);
  });
  facts["historyEvents"] = { task: await events(tasks), long: await events(long) };
  const memories: Record<string, unknown> = {};
  facts["workerMemory after the 1,000"] = memories;

  const three = tasks.slice(0, 300);
  for (const [index, [name, setting]] of ([
    ["unset", {}],
    ["16 at 0.5", { maxConcurrentWorkflowTaskPolls: 16, nonStickyToStickyPollRatio: 0.5 }],
    ["8 at 0.5", { maxConcurrentWorkflowTaskPolls: 8, nonStickyToStickyPollRatio: 0.5 }],
    ["10 at 0.2", { maxConcurrentWorkflowTaskPolls: 10, nonStickyToStickyPollRatio: 0.2 }],
    ["unset again", {}],
  ] satisfies readonly (readonly [string, Polls])[]).entries()) {
    if (elapsed() > lastStepMs) {
      leftOut.push(`${name}: no time left`);
      continue;
    }
    // New ones for each setting, so that all settings replay histories of the same length.
    const doers = await start(looping, `doer${String(index)}`, 0, 120);
    const part = (which: number) => doers.slice(which * 30, (which + 1) * 30);
    await step(`${name}: one Worker`, async () => {
      polls = setting;
      await restart(1);
      await pause(3_000);
      await firstCommands(`${name}: first command to an instance, at rest`, part(0));
      await rounds(`${name}: just started, all 1,000`, incidentsOf, tasks, 8, 1);
      await firstCommands(`${name}: first command to an instance, right after a round`, part(1));
      memories[name] = memory();
      await rounds(`${name}: later round`, incidentsOf, three, 1, 1);
      await rounds(`${name}: later round`, incidentsOf, three, 8, 2);
      await commands(`${name}: ordinary command, nothing beside it`, part(0), three, 0);
      await crowd(`${name}: ordinary commands, 16 at once`, [...part(0), ...part(1)], 10);
      await commands(`${name}: ordinary command beside rounds`, part(0), three, 8);
      await commands(`${name}: ordinary command beside replays of long histories`, part(1), long, 8, true);
    });
    await step(`${name}: two Workers`, async () => {
      await restart(2);
      await rounds(`${name}: two Workers, later round`, incidentsOf, three, 8, 2);
      await rounds(`${name}: two Workers, later round`, incidentsOf, three, 1, 1);
      await firstCommands(`${name}: two Workers, first command, right after a round`, part(2));
      await pause(3_000);
      await firstCommands(`${name}: two Workers, first command, at rest`, part(3));
      await commands(`${name}: two Workers, ordinary command, nothing beside it`, part(2), three, 0);
    });
  }
} catch (error) {
  leftOut.push(`ended early: ${String(error)}`);
  console.error(error);
} finally {
  await stopWorkers();
  await runtime.close();
  await environment.teardown();
}
report();
process.exit(leftOut.length === 0 && rows.every(({ failed }) => failed === 0) ? 0 : 1);
