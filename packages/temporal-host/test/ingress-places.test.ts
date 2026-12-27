/**
 * The population ingress under the server's limit on unfinished Updates (`ingress-runtime.ts`): the compiled ingress
 * Workflow, its real client, driver, kernel and registry shards, over chains held here that register their changed waits
 * at the ingress before they answer a delivery, as a chain's Workflow does, an ended one its removal too, which is the
 * most a chain asks of the ingress while a fan-out waits for it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Order, inAWord, orderInstances, orderProgram, orderPublication, reachedBy, recall } from "./fixtures/order-burst.ts";
import { WorkflowRuntime, serverPlaces } from "./ingress-runtime.ts";
import type { JsonValue } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { createRunPopulationIngress } = await load("population-ingress") as typeof import("../src/population-ingress.ts");
const { PopulationClient } = await load("population-client") as typeof import("../src/population-client.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { emptyShard, distinctAddresses, shardLookupAll, shardRegister } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { keyedLookup, keyedRegistration } = await load("population-address") as typeof import("../src/population-address.ts");
const { registrationCapacityCode } = await load("population") as typeof import("../src/population.ts");
const { packMessageScan, packReceivers } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { noRecords } = await load("population-keys") as typeof import("../src/population-keys.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
type Contract = import("../src/population-contract.ts").PopulationActivities;

const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };
const deadlineMs = 5_000;

/** An ingress with `published` orders waiting for their Messages and `recalled` for the Signal, all registered. */
async function ingress(published: number, recalled: number) {
  const deployments = new Map(await Promise.all(Object.values(Order).map(async (order, index) => {
    const json = await orderProgram(order);
    return [order, { deploymentId: index + 1, json, program: kernelPort.decodeProgram(json) }] as const;
  })));
  const chains = new Map(orderInstances(published, recalled).map(({ order, instanceId, start }) => {
    const { deploymentId, program } = deployments.get(order)!;
    const started = kernelPort.step(program, null, kernelPort.decodeStimulus(start).input);
    if (!started.committed) throw new Error(`the start did not commit: ${started.code}`);
    return [instanceId, { deploymentId, program, state: started.state }] as const;
  }));
  const chain = (workflowId: string) => chains.get(workflowId)!;
  let shard = emptyShard;
  let revision = 0;
  const register = async (workflowId: string): Promise<void> => {
    const { deploymentId, program, state } = chain(workflowId);
    const view = kernelPort.hostView(program, state);
    revision += 1;
    const registration = keyedRegistration({ workflowId, processInstanceId: workflowId, deploymentId, revision,
      addresses: view.status === "running" ? distinctAddresses(view.addresses ?? []) : [] });
    assert.equal(await runtime.retried("register", [registration]), null);
  };
  const activities: Partial<Contract> = {
    readDeploymentRequest: async () => null,
    readKeyShard: async () => noRecords,
    keyShardRoom: async () => null,
    startDeployment: async () => undefined,
    writeKeyShard: async () => null,
    registerInShard: async ({ registration, admitsNew, keyRoom }) => {
      const [next, outcome] = shardRegister({ population: "P", shard: 0 }, shard, registration, admitsNew, registrationCapacityCode, keyRoom);
      shard = next;
      return { ...outcome, shard: 0 };
    },
    scanPopulation: async ({ action }) => {
      if (action.kind !== "scanMessage" && action.kind !== "scanSignal") throw new Error(`unexpected ${action.kind}`);
      const found = shardLookupAll(shard, keyedLookup(action.lookup)).map((workflowId) => ({ workflowId, ...chain(workflowId) }));
      return { next: null, answer: action.kind === "scanMessage"
        ? { kind: "messageScan", chains: found.map(({ workflowId, program, state }) =>
          ({ workflowId, scan: packMessageScan(populationPort.messageReceivers(program, state, action.publication)) })) }
        : { kind: "signalScan", starts: [], chains: found.map(({ workflowId, program, state }) => ({ workflowId, instanceId: workflowId,
          refusesVariables: populationPort.refusesSignalVariables(program),
          receivers: packReceivers(populationPort.signalReceivers(program, state, action.address, action.emitter) as readonly JsonValue[]) })) } };
    },
    deliverPopulation: async ({ workflowId, delivery }) => {
      const reached = chain(workflowId);
      const step = populationPort.populationReach(reached.program, reached.state, delivery, Date.now());
      if (step.kind !== "committed") throw new Error(`the delivery ${step.kind}`);
      chains.set(workflowId, { ...reached, state: step.state });
      // The registration barrier of `populationDeliver` (`workflow-host.ts`).
      await register(workflowId);
      return { kind: "committed", instanceId: workflowId, intents: [] };
    },
  };
  const runtime = new WorkflowRuntime(activities as unknown as ConstructorParameters<typeof WorkflowRuntime>[0]);
  runtime.start(createRunPopulationIngress(kernelPort, populationPort), {
    population: "P", config, rolloverEvents: null, continuationBytes: null, historyBytes: null, carried: null,
  });
  const client = () => new PopulationClient(runtime.client(), "queue", "P", config);
  for (const [order, { deploymentId, json }] of deployments) {
    const deployed = await client().registerDeployment({ deploymentRequestId: order, digest: "d", program: json });
    assert.equal("deploymentId" in deployed ? deployed.deploymentId : deployed.refused, deploymentId);
  }
  await Promise.all([...chains.keys()].map(register));
  return { runtime, client, registered: () => shard.registrations.length };
}

/** How many of `answers` settled within the deadline, and what they settled to; a hang ends the wait, not the test. */
async function settledWithin<T>(answers: readonly Promise<T>[]): Promise<readonly T[]> {
  const settled: T[] = [];
  const all = Promise.all(answers.map(async (answer) => settled.push(await answer)));
  all.catch(() => undefined);
  let timer: NodeJS.Timeout | undefined;
  await Promise.race([all, new Promise((resolve) => {
    timer = setTimeout(resolve, deadlineMs);
  })]);
  clearTimeout(timer);
  return settled;
}

for (const commands of [serverPlaces, 3 * serverPlaces]) {
  test(`${String(commands)} commands at once, whose receivers go on with other waits or end, are all answered`, async () => {
    const published = commands - 1;
    const recalled = 2 * serverPlaces;
    const { runtime, client, registered } = await ingress(published, recalled);
    try {
      const burst = [...Array.from({ length: published }, (_, order) => client().command("publish", orderPublication(order))),
        client().command("broadcast", recall)];
      const answers = await settledWithin(burst);
      assert.equal(runtime.failure, null);
      assert.equal(answers.length, commands, `the server held ${JSON.stringify(runtime.unfinished)}`);
      assert.deepEqual((await Promise.all(burst)).map(inAWord), [...Array.from({ length: published }, () => "committed"), "fanOut"]);
      assert.deepEqual(reachedBy(await burst[published]!), Array.from({ length: recalled }, () => "delivered"));
      assert.equal(registered(), 0, "no chain waits for a Message or a Signal any more");
    } finally {
      runtime.close();
    }
  });
}
