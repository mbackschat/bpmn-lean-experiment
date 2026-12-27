/**
 * The population ingress under the server's limit on unfinished Updates (`temporal-stand-in.ts`): the compiled ingress
 * Workflow, its real client, driver, kernel and registry shards, over chains held here that register their changed waits
 * at the ingress before they answer a delivery, as a chain's Workflow does, an ended one its removal too, which is the
 * most a chain asks of the ingress while a fan-out waits for it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Order, inAWord, orderInstances, orderProgram, orderPublication, reachedBy, recall } from "./fixtures/order-burst.ts";
import { TemporalStandIn, serverPlaces } from "./temporal-stand-in.ts";
import type { JsonValue } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { createRunPopulationIngress } = await load("population-ingress") as typeof import("../src/population-ingress.ts");
const { PopulationClient } = await load("population-client") as typeof import("../src/population-client.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { emptyShard, distinctAddresses, shardLookupAll, shardRegister } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { keyedLookup, keyedRegistration, populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { emptyIngress, populationCapacity, registrationCapacityCode } = await load("population") as typeof import("../src/population.ts");
const { answerReserve, restingIngressBytes } = await load("population-carry") as typeof import("../src/population-carry.ts");
const { packMessageScan, packReceivers } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { noRecords } = await load("population-keys") as typeof import("../src/population-keys.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
type Contract = import("../src/population-contract.ts").PopulationActivities;

const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");

/**
 * An ingress, its continuation bound lowered to `continuationBytes`, with `published` orders waiting for their Messages and
 * `recalled` for the Signal, all registered (`orderInstances`).
 */
async function ingress(published: number, recalled = 0, continuationBytes: number | null = null) {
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
    assert.equal(await client.workflow.getHandle(ingressId).executeUpdate("register", { args: [registration] }), null);
  };
  /** What a delivery waits for before it registers, so a test holds a fan-out under way. */
  const gate = { opened: Promise.resolve() };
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
      await gate.opened;
      // The registration barrier of `populationDeliver` (`workflow-host.ts`).
      await register(workflowId);
      return { kind: "committed", instanceId: workflowId, intents: [] };
    },
  };
  const temporal = new TemporalStandIn({
    workflows: { runPopulationIngress: createRunPopulationIngress(kernelPort, populationPort) },
    activities: activities as ConstructorParameters<typeof TemporalStandIn>[0]["activities"],
  });
  const client = temporal.client();
  temporal.begin("runPopulationIngress", { workflowId: ingressId, args: [{
    population: "P", config, rolloverEvents: null, continuationBytes, historyBytes: null, carried: null,
  }] }, null);
  const population = new PopulationClient(client, "queue", "P", config);
  let callers = 0;
  /** A call by a client of its own. */
  const call = <T>(work: (population: InstanceType<typeof PopulationClient>) => Promise<T>): Promise<T> => {
    callers += 1;
    return temporal.as(`client ${String(callers)}`, () => work(population));
  };
  /** The answers of `calls` that arrived, once all did or nothing more can happen. */
  const settled = async <T>(calls: readonly Promise<T>[]): Promise<readonly T[]> => {
    const arrived: T[] = [];
    const failures: unknown[] = [];
    for (const answer of calls) answer.then((value) => arrived.push(value), (error: unknown) => failures.push(error));
    await temporal.settle(() => arrived.length + failures.length === calls.length);
    assert.deepEqual(failures, []);
    return arrived;
  };
  const publish = (order: number, commandId?: string) => call((ingress) => ingress.command("publish", orderPublication(order, commandId)));
  /** Lets the ingress go on until `reached`. */
  const until = async (label: string, reached: () => boolean): Promise<void> => {
    assert.ok(await temporal.settle(reached), `${label} not reached`);
  };
  const run = () => temporal.run(ingressId)!;
  /** Suggests Continue-As-New to the Run, which learns of it by its next Workflow Task, here an ended chain's registration. */
  const suggest = async (): Promise<void> => {
    run().info.continueAsNewSuggested = true;
    void call(() => register(chains.keys().next().value!));
    await temporal.settle(() => false, { patient: false });
  };
  for (const [order, { deploymentId, json }] of deployments) {
    const [deployed] = await settled([call((ingress) => ingress.registerDeployment({ deploymentRequestId: order, digest: "d", program: json }))]);
    assert.equal("deploymentId" in deployed! ? deployed.deploymentId : deployed!.refused, deploymentId);
  }
  await settled([...chains.keys()].map((workflowId) => call(() => register(workflowId))));
  /** Holds every delivery until the function it returns is called. */
  const hold = (): (() => void) => {
    let open = (): void => undefined;
    gate.opened = new Promise((resolve) => {
      open = resolve;
    });
    return open;
  };
  return { temporal, call, publish, settled, until, run, suggest, hold, register: (workflowId: string) => call(() => register(workflowId)),
    backlog: () => temporal.peek(ingressId, "populationBacklog"), registered: () => shard.registrations.length,
    program: deployments.get(Order.GoesOn)!.json };
}

for (const commands of [serverPlaces, 3 * serverPlaces]) {
  test(`${String(commands)} commands at once, whose receivers go on with other waits or end, are all answered`, async () => {
    const published = commands - 1;
    const recalled = 2 * serverPlaces;
    const { call, publish, settled, run, registered } = await ingress(published, recalled);
    const burst = [...Array.from({ length: published }, (_, order) => publish(order)), call((client) => client.command("broadcast", recall))];
    const answers = await settled(burst);
    assert.deepEqual([run().status, run().taskFailure], ["RUNNING", null]);
    assert.equal(answers.length, commands, `the server held ${JSON.stringify(run().unfinished)}`);
    assert.deepEqual((await Promise.all(burst)).map(inAWord), [...Array.from({ length: published }, () => "committed"), "fanOut"]);
    assert.deepEqual(reachedBy(await burst[published]!), Array.from({ length: recalled }, () => "delivered"));
    assert.equal(registered(), 0, "no chain waits for a Message or a Signal any more");
  });
}

test("while a fan-out is under way its queue holds four places, so registrations and deployments go on", async () => {
  const commands = 2 * serverPlaces;
  const { call, publish, settled, until, run, backlog, hold, register, program } = await ingress(commands);
  const open = hold();
  const instances = orderInstances(commands, 0).map(({ instanceId }) => instanceId);
  const answers = instances.map((_, order) => publish(order));
  await until("the queue", () => backlog() === commands);
  await until("the burst's Workflow Tasks", () => run().unfinished.length <= populationCapacity.commandsWaiting);
  assert.deepEqual(run().unfinished, Array.from({ length: populationCapacity.commandsWaiting }, () => "command"));
  // Neither waits for the fan-out, whatever number of each arrives at once.
  const deployed = await settled(Array.from({ length: commands }, (_, index) =>
    call((client) => client.registerDeployment({ deploymentRequestId: `d${String(index)}`, digest: "d", program }))));
  assert.equal(deployed.length, commands);
  assert.equal((await settled(Array.from({ length: commands }, (_, order) => register(instances[order]!)))).length, commands);
  open();
  assert.deepEqual((await settled(answers)).map(inAWord), answers.map(() => "committed"));
});

test("a pending command's client reads its own answer, never that of its identifier with other content", async () => {
  const { publish, settled, until, run, backlog, hold } = await ingress(serverPlaces);
  const open = hold();
  const before = Array.from({ length: populationCapacity.commandsWaiting }, (_, order) => publish(order));
  await until("the waiting commands", () => run().unfinished.length === before.length);
  const first = publish(8, "same");
  await until("the queue", () => backlog() === before.length + 1);
  const other = publish(9, "same");
  await until("the queue", () => backlog() === before.length + 2);
  // The same command again finds the recorded outcome of its Update, `pending`, and reads the same answer.
  const again = publish(8, "same");
  open();
  assert.equal((await settled([...before, first, other, again])).length, before.length + 3);
  const [answered, mismatched, repeated] = await Promise.all([first, other, again]);
  assert.equal(inAWord(answered), "committed");
  assert.deepEqual("refused" in mismatched ? mismatched : mismatched.resolution, { kind: "rejected", code: "command-content-mismatch" });
  assert.deepEqual(repeated, answered);
});

test("the queue crosses a Continue-As-New, and every client reads its answer from the next Run", async () => {
  const { publish, settled, until, run, backlog, hold } = await ingress(serverPlaces);
  const open = hold();
  const answers = Array.from({ length: serverPlaces }, (_, order) => publish(order));
  await until("the queue", () => backlog() === serverPlaces);
  run().info.continueAsNewSuggested = true;
  open();
  assert.deepEqual((await settled(answers)).map(inAWord), answers.map(() => "committed"));
  assert.ok(run().ordinal > 1);
});

test("an answer no Update returned stays readable though the ledger yields it, and crosses a Continue-As-New", async () => {
  const pending = 2;
  const queued = populationCapacity.commandsWaiting + pending;
  const later = 12;
  const frame = { population: "P", config, rolloverEvents: null, continuationBytes: 0, historyBytes: 0, queryBytes: 196_608 };
  // Room for the queue and the few answers beside it; the ledger entries of all the commands take more.
  const bound = restingIngressBytes(frame, emptyIngress) + answerReserve(frame) + 4_000;
  const { temporal, publish, settled, until, run, suggest, backlog, hold } = await ingress(queued + later, 0, bound);
  const open = hold();
  const answers = Array.from({ length: queued }, (_, order) => publish(order));
  await until("the queue", () => backlog() === queued);
  open();
  assert.equal((await settled(answers)).length, queued);
  for (let order = queued; order < queued + later; order += 1) {
    assert.deepEqual((await settled([publish(order)])).map(inAWord), ["committed"]);
  }
  const read = () => answers.map((_, order) => (temporal.peek(ingressId, "populationResult", `confirm-${String(order)}`, null) as { kind: string }).kind);
  // The commands whose Updates returned their answers are in the ledger only, which yielded them.
  assert.deepEqual(read().sort(), [...Array.from({ length: pending }, () => "settled"),
    ...Array.from({ length: populationCapacity.commandsWaiting }, () => "unknown")]);
  await suggest();
  assert.equal(run().ordinal, 2);
  assert.equal(read().filter((kind) => kind === "settled").length, pending);
});

test("a Run stays while an answer no Update returned is young and larger than the next Run could carry", async () => {
  const waiting = populationCapacity.commandsWaiting;
  const { temporal, publish, settled, until, run, suggest, backlog, hold } = await ingress(3 * (waiting + 2));
  const long: string[] = [];
  // Each round leaves two answers whose ledger entries hold a 45,000-byte identifier twice: 540,000 bytes in all.
  for (let first = 0; first < 3 * (waiting + 2); first += waiting + 2) {
    const open = hold();
    const short = Array.from({ length: waiting }, (_, index) => publish(first + index));
    await until("the waiting commands", () => run().unfinished.length === waiting);
    const pending = [waiting, waiting + 1].map((index) => {
      const commandId = `${String(first + index)}${"i".repeat(45_000)}`;
      long.push(commandId);
      return publish(first + index, commandId);
    });
    await until("the queue", () => backlog() === waiting + 2);
    open();
    assert.deepEqual((await settled([...short, ...pending])).map(inAWord), Array.from({ length: waiting + 2 }, () => "committed"));
  }
  const settledAt = temporal.now;
  await suggest();
  assert.deepEqual([run().status, run().taskFailure, run().ordinal], ["RUNNING", null, 1]);
  for (const commandId of long) assert.equal((temporal.peek(ingressId, "populationResult", commandId, null) as { kind: string }).kind, "settled");
  await until("the next Run", () => run().ordinal === 2);
  assert.ok(temporal.now - settledAt >= populationCapacity.answerUnreadMs - 1_000, `it stayed ${String(temporal.now - settledAt)} ms`);
});
