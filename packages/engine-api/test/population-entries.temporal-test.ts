/**
 * Hosted witness of the two entries over a Temporal server: a broadcast reaches both waiting tills and the Signal start,
 * an evaluation starts an instance at each Conditional start that holds, each result reads back by its command
 * identifier, and a repeat answers it and reaches nobody again, a wait opened since included.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  EnginePopulationResultStatus,
  broadcastEngineSignal,
  createEngineHostRuntime,
  engineProcessLocatorForCanonicalProcess,
  evaluateEngineStartConditions,
  observeEnginePopulationResult,
  observeOpenWork,
  startBpmnDefinitionVersion,
  type EngineHostRuntime,
  type EnginePopulationCommandAnswer,
} from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { cibProfile, deployed, limits, scenarioBytes, sha256 } from "./support.ts";

const taskQueue = `bpmn-lean-engine-api-entries-${randomUUID()}`;
const till = { path: "open-rows/signal-broadcast-population/shift-awaiting.bpmn", processId: "Process_ShiftTill" } as const;
const shiftStarts = { path: "open-rows/signal-start-compositions/shift-signals.bpmn", processId: "Process_ShiftSignals" } as const;
const routed = { path: "open-rows/conditional-start-compositions/routed-orders.bpmn", processId: "Process_RoutedOrders" } as const;

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void>;
let runtime: EngineHostRuntime;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-engine-api-entries",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  worker = await createHostWorker({
    connection: environment.nativeConnection,
    taskQueue,
    scriptTimeoutMs: 1_000,
    effects: [],
  });
  running = worker.run();
  await setUpEnginePopulation(environment.client, taskQueue, 10_000);
  runtime = createEngineHostRuntime({
    address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
    served: servesEverything, effectStartToCloseMs: 10_000, taskQueue, reportFailure: () => undefined,
  });
});

after(async () => {
  await runtime.close();
  worker.shutdown();
  await running;
  await environment.teardown();
});

async function stored(model: Readonly<{ path: string; processId: string }>) {
  const bytes = await scenarioBytes(model.path);
  return { host: runtime.host, bytes, sourceId: model.path, expectedSha256: await sha256(bytes), profile: await cibProfile(),
    expectedProcessId: model.processId, version: 1, limits };
}

async function waitingTill(processInstanceId: string): Promise<void> {
  const started = await startBpmnDefinitionVersion({ ...await stored(till), processInstanceId, initialVariables: [] });
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
}

async function tasksOf(processInstanceId: string): Promise<readonly string[] | string> {
  const work = await observeOpenWork({ host: runtime.host, hostingProcessInstanceId: processInstanceId,
    locator: engineProcessLocatorForCanonicalProcess(taskQueue, processInstanceId) });
  return work.status === EngineOpenWorkStatus.Open ? work.openUserTasks.map((task) => task.id.elementId) : work.status;
}

/** The command's result, which must also be what its identifier reads back, and which a repeat must answer. */
async function settled(commandId: string, send: () => Promise<EnginePopulationCommandAnswer>) {
  const answer = await send();
  if (answer.status !== EnginePopulationCommandStatus.Resolved) throw new Error(JSON.stringify(answer));
  assert.deepEqual(await observeEnginePopulationResult({ host: runtime.host, commandId }),
    { status: EnginePopulationResultStatus.Settled, result: answer.result });
  const { resolution } = answer.result;
  if (resolution.kind !== EnginePopulationResolutionKind.FanOut) throw new Error(JSON.stringify(resolution));
  return resolution.entries;
}

test("hosted Signal broadcast and Conditional start evaluation, their results and their repeats", async () => {
  for (const model of [till, shiftStarts, routed]) await deployed(await stored(model));
  await waitingTill("till-a");
  await waitingTill("till-b");

  const commandId = randomUUID();
  const broadcast = () => broadcastEngineSignal({ host: runtime.host, commandId, signal: { kind: "name", name: "shift-closed" }, variables: [] });
  const reached = await settled(commandId, broadcast);
  assert.deepEqual(reached.map((entry) => entry.kind === "delivered" ? entry.occurrence.processInstanceId
    : entry.kind === "started" ? entry.startEventId : entry.kind).sort(), ["StartShiftClosed", "till-a", "till-b"]);
  assert.deepEqual([await tasksOf("till-a"), await tasksOf("till-b")], [["ReconcileTill"], ["ReconcileTill"]]);

  await waitingTill("till-c");
  const repeated = await broadcast();
  assert.deepEqual(repeated.status === EnginePopulationCommandStatus.Resolved && repeated.result.resolution,
    { kind: EnginePopulationResolutionKind.FanOut, entries: reached });
  assert.deepEqual(await tasksOf("till-c"), [], "the repeat reaches no wait opened since");

  const evaluationId = randomUUID();
  const started = await settled(evaluationId, () => evaluateEngineStartConditions({ host: runtime.host, commandId: evaluationId, definition: null,
    variables: [{ name: "amount", value: { kind: "integer", value: 2_500 } }, { name: "urgent", value: { kind: "boolean", value: true } }],
    businessKey: "ORD-7" }));
  assert.deepEqual(started.map((entry) => entry.kind === "started" ? entry.startEventId : entry.kind).sort(), ["StartLargeOrder", "StartUrgentOrder"]);
  for (const entry of started) {
    if (entry.kind === "started") assert.notEqual(await tasksOf(entry.processInstanceId), EngineOpenWorkStatus.Unknown);
  }
});
