/**
 * An instance that threw a Signal and that no Worker can replay from then on, on the pinned server: the ingress takes the hand-off,
 * is given no answer, reads the Signal in the instance's history, and goes on. Nor does it wait where it tells such an instance
 * that a registration was refused. Its rules in detail are simulated
 * (`silent-sender.test.ts`, `population-activities.test.ts`).
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { Client } from "@temporalio/client";
import { MockActivityEnvironment, type TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { workerParts } from "@bpmn-lean/temporal-host/worker";

import { startedBy, wireProgram } from "../fixtures/boundary-sequence.ts";
import { completeTask, instanceId } from "../fixtures/capacity-journey.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { flows, user } from "../fixtures/service-tasks.ts";

const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { createPopulationActivities } = await import(new URL("../../dist/population-activities.js", import.meta.url).href) as typeof import("../../src/population-activities.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const signal = (element: "intermediateCatchEvent" | "intermediateThrowEvent", id: string): string =>
  `<bpmn:${element} id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="S"/></bpmn:${element}>`;
const listening = await wireProgram("signal", ["S"], [signal("intermediateCatchEvent", "Heard"), user("Next"),
  flows(["Start", "Heard"], ["Heard", "Next"], ["Next", "End"])].join(""));
const throwing = await wireProgram("signal", ["S"], [user("Before"), signal("intermediateThrowEvent", "Throw"), user("Next"),
  flows(["Start", "Before"], ["Before", "Throw"], ["Throw", "Next"], ["Next", "End"])].join(""));

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "silent-sender",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

test("the Signal of an instance that no Worker can replay once it offered it reaches its receiver, and the population goes on", { timeout: 170_000 }, async (context) => {
  const id = randomUUID();
  // The release that breaks the thrower knows it by `silent` in its name, and serves it alone.
  const [queue, throwersQueue, thrower, listener] = [`sender-${id}`, `sender-${id}-throws`, `sender-silent-${id}`, `sender-hears-${id}`];
  const { nativeConnection: connection, client } = environment;
  const [processes, throwers] = [new ProcessClient(client, queue), new ProcessClient(client, throwersQueue)];
  const population = await createdPopulation(client, queue, queue, config);
  const chain = client.workflow.getHandle(thrower);
  const start = { kind: "start", commandId: "start", variables: [] };
  // One limit for all waits together, before the test's own, so that a wait that ends says for what.
  const over = Date.now() + 155_000;
  const reached: typeof until = (label, read, done) => until(label, read, done, over - Date.now());

  await servedBy(connection, queue, [], () => servedBy(connection, throwersQueue, [], async () => {
    for (const [index, program] of [listening, throwing, await startedBy("message", "M")].entries()) {
      const deployed = await population.registerDeployment({ deploymentRequestId: String(index), label: null, digest: String(index), program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
    }
    assert.equal((await processes.start({ workflowId: listener, program: listening, config, population: { population: queue, deploymentId: 1 },
      start: { ...start, instanceId: "listener" } })).outcome, "committed");
    assert.equal((await throwers.start({ workflowId: thrower, program: throwing, config, population: { population: queue, deploymentId: 2 },
      start: { ...start, instanceId } })).outcome, "committed");
    await reached("the listener in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === 1);
  }));

  // Nobody serves the ingress while the Signal is thrown, so it stands in the instance's offer alone.
  await servedBy(connection, throwersQueue, [], async () => {
    // Its answer waits for the ingress to take the offer, and who sent it may hear that its Worker went. The offer proves the commit.
    throwers.command(thrower, completeTask("complete-Before", "Before", 1)).catch(() => undefined);
    await reached("the offer", async () => (await chain.describe()).raw.pendingActivities ?? [], (pending) => pending.some(({ activityType }) => activityType?.name === "offerEmit"));
  });

  const { engine, waiting } = workerParts({ taskQueue: throwersQueue, effects: [], scriptTimeoutMs: 1_000 });
  const breaking = await EngineWorker.create({ connection, ...engine, workflowBundle: await bundleOfRelease("unreplayable-workflows"), maxCachedWorkflows: 0 });
  const answering = await Worker.create({ connection, ...waiting });
  await breaking.runUntil(answering.runUntil(async () => {
    await assert.rejects(throwers.hostView(thrower), "no Worker can replay it");
    await servedBy(connection, queue, [], async () => {
      const began = performance.now();
      const after = (): string => `after ${String(Math.round(performance.now() - began))} ms`;
      await reached("the listener went on", () => processes.hostView(listener), hasUserTask("Next"));
      context.diagnostic(`the Signal arrived ${after()}`);
      // Sent only now, since one sent before the offer came again could go first. Its caller may hear that the population stands; its record tells what became of it.
      population.command("publish", { commandId: "behind", address: { name: "M" }, criteria: [], variables: [], mode: "any" }).catch(() => undefined);
      const told = await reached("the Message behind it", () => population.result("behind"), ({ kind }) => kind === "settled");
      context.diagnostic(`the Message behind it was answered ${after()}`);
      assert.ok(told.kind === "settled" && "resolution" in told.answer, JSON.stringify(told));
      assert.equal((told.answer.resolution as { readonly kind?: string }).kind, "fanOut");
      // As the ingress does it, of a revision that the instance never handed over, so that it changes nothing there.
      const workersClient = new Client({ connection, namespace: client.options.namespace });
      await new MockActivityEnvironment(undefined, { client: workersClient }).run(createPopulationActivities().refuseRegistration,
        { workflowId: thrower, refusal: { revision: 1_000, code: "host.population.registryShardFull" } });
      // The server writes a Signal only once no Workflow Task is under way, and each failing one of the thrower's is until its 30 s are over.
      const signals = await reached("both Signals in the thrower's history", async () => (await chain.fetchHistory()).events?.flatMap(
        ({ workflowExecutionSignaledEventAttributes: told }) => told?.signalName ?? []) ?? [], (names) => names.includes("registrationRefused"));
      assert.deepEqual(signals, ["emitSettled", "registrationRefused"], "it is told once that its Signal is dealt with");
      context.diagnostic(`the thrower's history held both Signals ${after()}`);
    });
  }));
  assert.equal((await chain.describe()).status.name, "RUNNING", "it goes on once a Worker can replay it");
});
