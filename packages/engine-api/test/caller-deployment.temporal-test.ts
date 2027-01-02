/**
 * Hosted witness of a version whose Call names a process of another deployment, over a Temporal server: its registration with the
 * newest version of that process, beside others under way at the same moment, and an instance that runs into the called copy.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import {
  EngineDefinitionStartStatus, EngineDeploymentStatus, createEngineHostRuntime, engineProcessWorkflowId, registerEngineDeployment, startBpmnDefinitionVersion, type EngineDeploymentRequest, type EngineHost, type EngineHostRuntime,
} from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { carried, check, document, order, overtaking, version } from "./caller-models.ts";

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "bpmn-lean-engine-api-callers",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

/**
 * `work` with the host of a population of its own and a Worker that serves it, which `anotherWorker` replaces by one that holds no
 * Workflow yet and so replays each from its history.
 */
async function served(work: (host: EngineHost, anotherWorker: () => Promise<void>) => Promise<void>): Promise<void> {
  const taskQueue = `bpmn-lean-engine-api-callers-${randomUUID()}`;
  const serve = async () => {
    const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
    const running = worker.run();
    return async () => { worker.shutdown(); await running; };
  };
  let stop = await serve();
  let runtime: EngineHostRuntime | undefined;
  try {
    await setUpEnginePopulation(environment.client, taskQueue);
    runtime = createEngineHostRuntime({ address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
      served: servesEverything, taskQueue, reportFailure: () => undefined });
    await work(runtime.host, async () => {
      await stop();
      stop = async () => undefined;
      stop = await serve();
    });
  } finally {
    await runtime?.close();
    await stop();
  }
}

/** The number `request` registers under, sent again for as long as the population did not take it. */
async function registered(request: EngineDeploymentRequest): Promise<number> {
  for (let sent = 1; sent <= 20; sent += 1) {
    const result = await registerEngineDeployment(request);
    if (result.status === EngineDeploymentStatus.Registered) return result.deploymentId;
    assert.equal(result.status, EngineDeploymentStatus.NotTaken, JSON.stringify(result));
  }
  return assert.fail("20 sendings were not taken");
}

test("a caller deployed from its own file runs the newest version of the process it calls, and is the same version when it is sent again", { timeout: 60_000 }, () => served(async (host, anotherWorker) => {
  for (const number of [1, 2]) assert.equal(await registered(await check(host, number)), number);
  const { expectedSha256: sourceSha256 } = await check(host, 2);
  const request = await order(host, 1);
  const first = await registerEngineDeployment(request);
  assert.ok(first.status === EngineDeploymentStatus.Registered, JSON.stringify(first));
  assert.deepEqual([first.deploymentId, first.versions, await carried(host, 3)], [3, [["Order", 1]], [["Check", 2, 2]]]);
  assert.equal(await registered(await check(host, 3)), 4);
  assert.deepEqual(await registerEngineDeployment(request), first);

  const workflowId = engineProcessWorkflowId(host.population.population, "I");
  const start = () => startBpmnDefinitionVersion({ ...request, processInstanceId: "I", initialVariables: [] });
  const started = await start();
  assert.equal(started.status, EngineDefinitionStartStatus.Started, JSON.stringify(started));
  await anotherWorker();
  assert.deepEqual(await start(), { ...started, found: true });
  const waits = async () => (await host.processes.hostView(workflowId)).view!.openWaits;
  const [own] = await waits();
  const command = { kind: "command", commandId: "complete", occurrence: { ...own!.id }, action: { kind: "completeUserTask", values: [] } };
  assert.equal((await host.processes.command(workflowId, command, "complete")).outcome, "committed");
  assert.deepEqual((await waits()).map(({ id, definition }) => [id.elementId, definition]),
    [["T2", { key: "Check", namespace: "urn:test", deployment: 2, version: 2, versionTag: null, tenant: null, sourceSha256 }]]);
}));

test("an overtaken caller takes the newer called process, one overtaken at every try takes no number, and another Worker goes on from there", { timeout: 60_000 }, () => served(async (host, anotherWorker) => {
  assert.equal(await registered(await check(host, 1)), 1);
  const once = await order(overtaking(host, 1, async () => registered(await check(host, 2))), 1);
  const first = await registerEngineDeployment(once);
  assert.ok(first.status === EngineDeploymentStatus.Registered, JSON.stringify(first));
  assert.deepEqual([first.deploymentId, await carried(host, 3)], [3, [["Check", 2, 2]]]);
  const always = overtaking(host, Infinity, async (reading) => registered(await check(host, 2 + reading)));
  assert.deepEqual(await registerEngineDeployment(await order(always, 2)), { status: EngineDeploymentStatus.NotTaken, code: "host.population.calledOvertaken" });
  assert.deepEqual(await host.population.deploymentIds(), [1, 2, 3, 4, 5, 6]);
  await anotherWorker();
  assert.deepEqual(await registerEngineDeployment({ ...once, host }), first);
  assert.equal(await registered(await order(host, 2)), 7);
  assert.deepEqual(await carried(host, 7), [["Check", 5, 6]]);
}));

test("callers and versions of the process they call, all deployed at once, each take a number of their own, and no caller an old version", { timeout: 120_000 }, () => served(async (host) => {
  assert.equal(await registered(await check(host, 1)), 1);
  const callers = ["Order", "Return", "Repair"];
  const [ofCallers, ofChecks] = await Promise.all([
    Promise.all(callers.map(async (key) => registered(await version(host, key, 1, document(key, { target: "t:Check" }))))),
    (async () => { const numbers = [1]; for (const number of [2, 3, 4]) numbers.push(await registered(await check(host, number))); return numbers; })(),
  ]);
  const numbers = [...ofCallers, ...ofChecks].sort((left, right) => left - right);
  assert.deepEqual(numbers, Array.from({ length: 7 }, (_, index) => index + 1), "an overtaken program used a number");
  for (const number of ofCallers) {
    const newest = Math.max(...ofChecks.filter((each) => each < number));
    assert.deepEqual(await carried(host, number), [["Check", ofChecks.indexOf(newest) + 1, newest]]);
  }
}));
