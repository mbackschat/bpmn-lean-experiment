/**
 * Trial, never to land: how long a real engine takes for what the platform's shared lists of incidents and tasks ask it per open
 * instance, and what a round of such questions costs an ordinary command beside it. The Workers are the shipped process
 * (`evaluation-worker-main.js`) with its own settings, the questions the shipped gateway's. Every loop has an end; what the time no longer
 * allows is left out and said so.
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

import { cibProfile, deployed, limits, scenarioBytes, sha256 } from "./support.ts";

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
const taskQueue = `list-answers-${randomUUID()}`;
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
const settings = (index: number): NodeJS.ProcessEnv => ({
  ...process.env, BPMN_TEMPORAL_ADDRESS: environment.address, BPMN_TEMPORAL_TLS: "off", BPMN_TEMPORAL_NAMESPACE: namespace, BPMN_TEMPORAL_TASK_QUEUE: taskQueue,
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
  return answer.status === "observed" && answer.incidents.length === (id.startsWith("incident") ? 1 : 0);
};
/** What the task list asks per instance. */
const tasksOf: Question = async (id) => {
  const answer = await work.observeOpenWork(placeOf(id));
  return answer.status === "open" && answer.openUserTasks.length === 1;
};
const descriptionOf: Question = async (id) => await host.processes.describe(workflowIdOf(id)) !== null;
const stateOf: Question = async (id) => await host.processes.observation(workflowIdOf(id)) !== null;
const hostViewOf: Question = async (id) => (await host.processes.hostView(workflowIdOf(id))).halt === null;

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
  const [looping, failing] = [await stored(loop, "Loop"), await stored(await scenarioBytes("service-task-effect/process.bpmn"), "Process_ServiceTaskEffectProbe")];
  await deployed(looping);
  await deployed(failing);

  const doers = await start(looping, "doer", 0, 10);
  const tasks = await start(looping, "task", 0, 100);
  const incidents = await start(failing, "incident", 0, 100);
  const raised = async (ids: readonly string[]) => {
    const until = performance.now() + minuteMs;
    while ((await ask(incidentsOf, ids, 8)).failed > 0) {
      if (performance.now() > until) throw new Error("not every incident was raised");
      await pause(500);
    }
  };
  const kinds = () => [["task", tasks], ["incident", incidents]] as const;
  const warm = async (count: number, repeats: number) => {
    for (const [kind, ids] of kinds()) {
      await ask(incidentsOf, ids, 8);
      for (const atOnce of [1, 4, 8]) await rounds(`in memory, ${kind}`, incidentsOf, ids.slice(0, count), atOnce, repeats);
    }
  };
  await step("100 in memory", async () => { await raised(incidents); await warm(100, 3); });
  await step("300 in memory", async () => {
    tasks.push(...await start(looping, "task", 100, 200));
    incidents.push(...await start(failing, "incident", 100, 200));
    await raised(incidents);
    await warm(300, 2);
    facts["historyEvents"] = { task: await events(tasks), incident: await events(incidents) };
    facts["workerMemory at 610 instances"] = memory();
  });
  await step("the parts of the question", async () => {
    await rounds("in memory, the task list's question", tasksOf, tasks, 1, 1);
    await rounds("in memory, 16 at once", incidentsOf, tasks, 16, 2);
    await rounds("Query of the state alone", stateOf, tasks, 1, 1);
    await rounds("Query of the host's view alone", hostViewOf, tasks, 1, 1);
    for (const atOnce of [1, 8, 16]) await rounds("description alone, no Worker", descriptionOf, tasks, atOnce, 1);
  });
  await step("commands beside rounds in memory", async () => {
    await commands("command, nothing beside it", doers, tasks, 0);
    for (const atOnce of [1, 4, 8]) await commands("command beside rounds in memory", doers, tasks, atOnce);
  });

  const long: string[] = [];
  await step("a history of 1,000 Events", async () => {
    const begun = await start(looping, "long", 0, 48);
    const from = performance.now();
    await each(begun, 16, buildLimitMs, async (id) => {
      for (let done = 0; done < 197 && performance.now() - from < buildLimitMs; done += 1) await complete(id);
    });
    long.push(...begun);
    told("commands per second while the histories grew", Math.round(sum(begun.map((id) => (activations.get(id) ?? 1) - 1)) / (performance.now() - from) * 1_000));
    facts["historyEvents of the long ones"] = [await events(begun), await events(begun.slice(-5))];
    for (const atOnce of [1, 4, 8]) await rounds("in memory, long history", incidentsOf, begun, atOnce, 2);
  });

  const third = (ids: readonly string[], index: number) => ids.slice(index * ids.length / 3, (index + 1) * ids.length / 3);
  await step("one Worker just started", async () => {
    await restart(1);
    for (const [index, atOnce] of [1, 4, 8].entries()) {
      for (const [kind, ids] of [...kinds(), ["long history", long] as const]) {
        if (ids.length === 0) continue;
        await rounds(`Worker just started, ${kind}`, incidentsOf, third(ids, index), atOnce, 1);
        await rounds(`the same ones again, ${kind}`, incidentsOf, third(ids, index), atOnce, 1);
      }
    }
  });
  await step("commands beside a Worker just started", async () => {
    await restart(1);
    for (const id of doers) await complete(id);
    await commands("command beside a first round after a start", doers, tasks, 8, true);
    for (const atOnce of [1, 4, 8]) await rounds("one Worker, later rounds after its start", incidentsOf, tasks, atOnce, 2);
  });
  await step("two Workers", async () => {
    await restart(2);
    await rounds("two Workers just started, task", incidentsOf, tasks, 8, 1);
    for (const repeat of ["second", "third", "fourth"]) await rounds(`two Workers, ${repeat} round, task`, incidentsOf, tasks, 8, 1);
    for (const atOnce of [1, 4, 8]) await rounds("two Workers, later rounds", incidentsOf, tasks, atOnce, 2);
    await commands("command, two Workers, nothing beside it", doers, tasks, 0);
    await commands("command, two Workers, beside rounds", doers, tasks, 8);
  });
  await step("1,000 open", async () => {
    await restart(1);
    tasks.push(...await start(looping, "task", 300, 700));
    await rounds("1,000: first round after a start", incidentsOf, tasks, 8, 1);
    for (const atOnce of [1, 8]) await rounds("1,000: later rounds", incidentsOf, tasks, atOnce, 1);
    await rounds("1,000: description alone", descriptionOf, tasks, 8, 1);
    facts["workerMemory at 1,648 instances, 1,000 of them asked"] = memory();
  });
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
