/**
 * Trial, never to land: a driver with a cron of five seconds for `TRIAL_MINUTES`, across two minutes without a Worker, a change
 * to another release's Workflow code, and a server that stands still for 40 s. Prints one JSON line and fails when a date has
 * no account: every date up to the last one started, was counted as skipped or was refused.
 */
import { execFileSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";

import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import { Scheduling, TimerClient, processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { TimerDriverState, timerDriverWorkflowId, type TimerDriverView, type TimerName } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { replayHistory } from "@bpmn-lean/temporal-host/worker";
import { timerInstanceId } from "@bpmn-lean/kernel";

import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { createdPopulation } from "./fixtures/created-population.ts";
import { servedBy } from "./fixtures/live-instance.ts";

const { openEngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");
const { workerParts } = await import(new URL("../dist/worker.js", import.meta.url).href) as typeof import("../src/worker.ts");

const minutes = Number(process.env["TRIAL_MINUTES"] ?? 60);
const periodMs = 5_000;
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const pause = (ms: number) => new Promise<void>((resolve) => { setTimeout(resolve, ms); });
const told = (label: string, value: unknown = null) => { console.log(new Date().toISOString(), label, JSON.stringify(value)); };

const environment = await createCachedLocalEnvironment({ identity: "timer-driver-load",
  downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
try {
  const { client, nativeConnection: connection } = environment;
  const queue = `timer-load-${randomUUID()}`;
  const population = await createdPopulation(client, queue, queue, config);
  const timers = new TimerClient(client, queue, config);
  const program = await wireProgram("message", [], `<bpmn:userTask id="Wait"/><bpmn:sequenceFlow id="F0" sourceRef="Start" targetRef="Wait"/><bpmn:sequenceFlow id="F1" sourceRef="Wait" targetRef="End"/>`,
    null, { key: "Timed", starting: `<bpmn:timerEventDefinition id="StartD"><bpmn:timeCycle>0/5 * * * * ?</bpmn:timeCycle></bpmn:timerEventDefinition>` });
  let name: TimerName = { population: queue, deploymentId: 0, startEvent: "Start" };
  let deployedAtMs = 0;
  const beganMs = Date.now();
  const until = (minute: number) => pause(Math.max(0, beganMs + minute * 60_000 - Date.now()));
  const read = async (label: string): Promise<TimerDriverView> => {
    const view = await timers.read(name);
    if (view === null) throw new Error("there is no driver");
    told(label, view);
    return view;
  };

  await servedBy(connection, queue, [], async () => {
    const answer = await population.registerDeployment({ deploymentRequestId: "v1", digest: "v1", program });
    if (!("deploymentId" in answer)) throw new Error(answer.refused);
    name = { ...name, deploymentId: answer.deploymentId };
    deployedAtMs = answer.deployedAtMs;
    await timers.order(name, { state: TimerDriverState.Active, revision: 0 });
    await until(minutes / 3);
    await read("steady");
  });
  told("no Worker for two minutes");
  await pause(120_000);

  const workflowBundle = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("./fixtures/unreplayable-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });
  const { engine, waiting } = workerParts({ taskQueue: queue, scriptTimeoutMs: 1_000, callsPerHandler: 1, effects: [] });
  const serving = await openEngineWorker({ connection, ...engine, workflowBundle });
  const answering = await Worker.create({ connection, ...waiting });
  const over = serving.run();
  let last: TimerDriverView;
  try {
    last = await answering.runUntil(async () => {
      await until(minutes * 2 / 3);
      await read("another release");
      const server = execFileSync("pgrep", ["-f", "server start-dev"], { encoding: "utf8" }).trim().split("\n").map(Number);
      told("the server stands still for 40 s", server);
      for (const pid of server) process.kill(pid, "SIGSTOP");
      try {
        await pause(40_000);
      } finally {
        for (const pid of server) process.kill(pid, "SIGCONT");
      }
      await until(minutes);
      // The order ends the dates; a start under way comes to its answer first.
      await timers.order(name, { state: TimerDriverState.Held, revision: 1 });
      await pause(20_000);
      return await read("the end");
    });
  } finally {
    serving.shutdown();
    await over;
  }

  const late: number[] = [];
  let missing = 0;
  const lastDueMs = Math.max(last.lastStart?.dueMs ?? 0, ...last.notMade.map((entry) => entry.lastDueMs));
  for (let dueMs = Math.floor(deployedAtMs / periodMs) * periodMs + periodMs; dueMs <= lastDueMs; dueMs += periodMs) {
    try {
      const { startTime } = await client.workflow.getHandle(processInstanceWorkflowId(queue, timerInstanceId(name.deploymentId, "Start", dueMs))).describe();
      late.push(startTime.getTime() - dueMs);
    } catch (error) {
      if ((error as Error).name !== "WorkflowNotFoundError") throw error;
      missing += 1;
    }
  }
  late.sort((a, b) => a - b);
  const counted = last.notMade.reduce((sum, { count }) => sum + count, 0);
  const runs: { runId: string; events: number; bytes: number }[] = [];
  for await (const { runId } of client.workflow.list({ query: `WorkflowId = '${timerDriverWorkflowId(queue, name.deploymentId, "Start")}'` })) {
    const handle = client.workflow.getHandle(timerDriverWorkflowId(queue, name.deploymentId, "Start"), runId);
    const { historyLength, historySize } = await handle.describe();
    runs.push({ runId, events: historyLength, bytes: historySize ?? 0 });
    await replayHistory(await handle.fetchHistory(), handle.workflowId);
  }
  told("result", { dates: late.length + missing, started: late.length, missing, counted, notMade: last.notMade,
    lateMs: { median: late[Math.floor(late.length / 2)], p95: late[Math.floor(late.length * 0.95)], max: late.at(-1) }, early: late.filter((ms) => ms < 0).length, runs });
  if (missing !== counted) throw new Error(`${String(missing)} dates have no instance and ${String(counted)} are counted`);
} finally {
  await environment.teardown();
}
