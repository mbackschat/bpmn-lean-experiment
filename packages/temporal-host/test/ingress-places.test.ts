/**
 * The population ingress under the server's limit on unfinished Updates (`ingress-runtime.ts`): the compiled ingress
 * Workflow, its real client, driver, kernel and registry shards, over chains held here that register their changed waits
 * at the ingress before they answer a delivery, as a chain's Workflow does, an ended one its removal too, which is the
 * most a chain asks of the ingress while a fan-out waits for it.
 */
import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import { test } from "node:test";

import { WorkflowUpdateFailedError } from "@temporalio/client";

import { Order, inAWord, orderInstances, orderProgram, orderPublication, reachedBy, recall } from "./fixtures/order-burst.ts";
import { WorkflowRuntime, serverPlaces } from "./ingress-runtime.ts";
import type { JsonValue } from "../src/port.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { createRunPopulationIngress } = await load("population-ingress") as typeof import("../src/population-ingress.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { PopulationClient } = await load("population-client") as typeof import("../src/population-client.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { emptyShard, distinctAddresses, shardLookupAll, shardRegister } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { keyedLookup, keyedRegistration } = await load("population-address") as typeof import("../src/population-address.ts");
const { emptyIngress, populationCapacity, registrationCapacityCode } = await load("population") as typeof import("../src/population.ts");
const { answerReserve, restingIngressBytes } = await load("population-carry") as typeof import("../src/population-carry.ts");
const { packMessageScan, packReceivers } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { noRecords } = await load("population-keys") as typeof import("../src/population-keys.ts");
const { fireTimerStart } = await load("timer-firing") as typeof import("../src/timer-firing.ts");
const { receiverLoad } = await load("population-fence") as typeof import("../src/population-fence.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
type Contract = import("../src/population-contract.ts").PopulationActivities;

const config = { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null };
const deadlineMs = 5_000;

/**
 * An ingress, its continuation and history bounds lowered to `lowered`, with `published` orders waiting for their
 * Messages and `recalled` for the Signal, all registered (`orderInstances`), these under Workflow IDs of `idLength` characters.
 */
async function ingress(published: number, recalled = 0, continuationBytes: number | null = null,
  lowered: { readonly idLength?: number; readonly historyBytes?: number } = {}) {
  const deployments = new Map(await Promise.all(Object.values(Order).map(async (order, index) => {
    const json = await orderProgram(order);
    return [order, { deploymentId: index + 1, json, program: kernelPort.decodeProgram(json) }] as const;
  })));
  const chains = new Map(orderInstances(published, recalled).map(({ order, instanceId, start }) => {
    const { deploymentId, program } = deployments.get(order)!;
    const started = kernelPort.step(program, null, kernelPort.decodeStimulus(start).input);
    if (!started.committed) throw new Error(`the start did not commit: ${started.code}`);
    return [order === Order.Recalled ? instanceId.padEnd(lowered.idLength ?? 0, "w") : instanceId, { instanceId, deploymentId, program, state: started.state }] as const;
  }));
  const chain = (workflowId: string) => chains.get(workflowId)!;
  let shard = emptyShard;
  let revision = 0;
  /** The next registration of `workflowId`, or of a new chain `as` that holds the same waits. */
  const registration = (workflowId: string, as: string | null = null) => {
    const { instanceId, deploymentId, program, state } = chain(workflowId);
    const view = kernelPort.hostView(program, state);
    revision += 1;
    return keyedRegistration({ workflowId: as ?? workflowId, processInstanceId: as ?? instanceId, deploymentId, revision,
      addresses: view.status === "running" ? distinctAddresses(view.addresses ?? []) : [] });
  };
  const register = async (workflowId: string): Promise<void> => {
    const registered = registration(workflowId);
    for (;;) {
      try {
        assert.equal(await runtime.retried("register", [registered]), null);
        return;
      } catch (error) {
        // The Activity's retry, after the ingress's validator refused it.
        if (!(error instanceof WorkflowUpdateFailedError)) throw error;
        await new Promise((resolve) => setTimeout(resolve, 5));
      }
    }
  };
  const calls = { scans: 0, deliveries: 0 };
  /** What a delivery waits for before it registers, so a test holds a fan-out under way, and what the shard waits for. */
  const gate = { opened: Promise.resolve(), shard: Promise.resolve() };
  const activities: Partial<Contract> = {
    readDeploymentRequest: async () => null,
    readKeyShard: async () => noRecords,
    keyShardRoom: async () => null,
    // Longer than a Workflow Task, so deployments that follow each other overlap.
    startDeployment: () => new Promise((resolve) => setTimeout(resolve, 5)),
    writeKeyShard: async () => null,
    registerInShard: async ({ registration, admitsNew, keyRoom }) => {
      await gate.shard;
      const [next, outcome] = shardRegister({ population: "P", shard: 0 }, shard, registration, admitsNew, registrationCapacityCode, keyRoom);
      shard = next;
      return { ...outcome, shard: 0 };
    },
    scanPopulation: async ({ action }) => {
      if (action.kind !== "scanMessage" && action.kind !== "scanSignal") throw new Error(`unexpected ${action.kind}`);
      calls.scans += 1;
      const found = shardLookupAll(shard, keyedLookup(action.lookup)).map((workflowId) => ({ workflowId, ...chain(workflowId) }));
      return { next: null, answer: action.kind === "scanMessage"
        ? { kind: "messageScan", chains: found.map(({ workflowId, program, state }) =>
          ({ workflowId, scan: packMessageScan(populationPort.messageReceivers(program, state, action.publication)) })) }
        : { kind: "signalScan", starts: [], chains: found.map(({ workflowId, instanceId, program, state }) => ({ workflowId, instanceId,
          refusesVariables: populationPort.refusesSignalVariables(program),
          receivers: packReceivers(populationPort.signalReceivers(program, state, action.address, action.emitter) as readonly JsonValue[]) })) } };
    },
    readPopulationIntents: async () => null,
    settlePopulationEmit: async () => undefined,
    deliverPopulation: async ({ workflowId, delivery }) => {
      calls.deliveries += 1;
      const reached = chain(workflowId);
      const step = populationPort.populationReach(reached.program, reached.state, delivery, Date.now());
      if (step.kind !== "committed") throw new Error(`the delivery ${step.kind}`);
      chains.set(workflowId, { ...reached, state: step.state });
      await gate.opened;
      // The registration barrier of `populationDeliver` (`workflow-host.ts`).
      await register(workflowId);
      return { kind: "committed", instanceId: reached.instanceId, intents: [] };
    },
  };
  const runtime = new WorkflowRuntime(activities as unknown as ConstructorParameters<typeof WorkflowRuntime>[0]);
  runtime.start(createRunPopulationIngress(kernelPort, populationPort), {
    population: "P", config, rolloverEvents: null, continuationBytes, historyBytes: lowered.historyBytes ?? null, carried: null,
  });
  const client = (pollMs?: number) => new PopulationClient(runtime.client(), "queue", "P", config, null, null, null, pollMs);
  for (const [order, { deploymentId, json }] of deployments) {
    const deployed = await client().registerDeployment({ deploymentRequestId: order, digest: "d", program: json });
    assert.equal("deploymentId" in deployed ? deployed.deploymentId : deployed.refused, deploymentId);
  }
  await Promise.all([...chains.keys()].map(register));
  /** Holds every delivery until the function it returns is called. */
  const hold = (): (() => void) => {
    let open = (): void => undefined;
    gate.opened = new Promise((resolve) => {
      open = resolve;
    });
    return open;
  };
  return { runtime, client, hold, gate, registration, register, calls, chains: [...chains.keys()], registered: () => shard.registrations.length, program: deployments.get(Order.GoesOn)!.json };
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

/** Waits until `holds`, within the deadline. */
async function until(label: string, holds: () => boolean | Promise<boolean>): Promise<void> {
  const stop = Date.now() + deadlineMs;
  while (!await holds()) {
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(deadlineMs)} ms`);
    await new Promise((resolve) => setTimeout(resolve, 2));
  }
}

/** The rows of the architecture's places table, one per Update of a receiver, and whether its handler waits on a fan-out. */
async function updatePlaces(): Promise<readonly { readonly receiver: string; readonly name: string; readonly waits: boolean }[]> {
  const document = await readFile(new URL("../../../docs/kernel/ARCHITECTURE-SPEC.md", import.meta.url), "utf8");
  const section = document.split("#### Places for Updates")[1]!.split("\n\n").find((block) => block.startsWith("| Receiver | Update |"))!;
  return section.split("\n").slice(2).flatMap((row) => {
    const cells = row.split("|").slice(1, -1).map((cell) => cell.trim());
    const waits = { yes: true, no: false }[cells[4]!];
    if (cells.length !== 5 || waits === undefined) throw new Error(`the row does not class its Updates: ${row}`);
    return [...cells[1]!.matchAll(/`(\w+)`/g)].map(([, name]) => ({ receiver: cells[0]!, name: name!, waits }));
  });
}

test("the places table classes every Update the host defines, and only commands wait on the fan-out", async () => {
  const src = new URL("../src/", import.meta.url);
  const sources = (await Promise.all((await readdir(src)).filter((name) => name.endsWith(".ts")).map((name) => readFile(new URL(name, src), "utf8")))).join("\n");
  const defined = [...sources.matchAll(/\bdefineUpdate\b(?:<[^;]*>)?\("(\w+)"\)/g)].map(([, name]) => name!);
  assert.equal(defined.length, sources.match(/\bdefineUpdate\b\s*[<(]/g)!.length);
  const places = await updatePlaces();
  assert.deepEqual(places.map(({ name }) => name).sort(), defined.sort());
  assert.deepEqual(places.filter(({ waits }) => waits).map(({ receiver, name }) => `${receiver} ${name}`), ["Ingress command"]);
});

test("while a fan-out is under way its queue holds four places, so registrations and deployments go on", async () => {
  const commands = 2 * serverPlaces;
  const { runtime, client, hold, register, program } = await ingress(commands);
  try {
    const open = hold();
    const instances = orderInstances(commands, 0).map(({ instanceId }) => instanceId);
    const answers = instances.map((_, order) => client().command("publish", orderPublication(order)));
    await until("the queue", async () => await client().backlog() === commands);
    await until("the burst's Workflow Tasks", () => runtime.unfinished.length <= populationCapacity.commandsWaiting);
    assert.deepEqual(runtime.unfinished, Array.from({ length: populationCapacity.commandsWaiting }, () => "command"));
    // None waits for the fan-out, whatever number of each arrives at once.
    // The places table's ingress Updates that wait on no fan-out, none forgotten.
    assert.deepEqual((await updatePlaces()).filter(({ receiver, waits }) => receiver === "Ingress" && !waits).map(({ name }) => name).sort(),
      ["emit", "register", "registerDeployment"]);
    const offered = await settledWithin(Array.from({ length: commands }, (_, index) =>
      runtime.retried("emit", [{ workflowId: instances[index]!, commandId: `c${String(index)}`, count: 1, digest: "" }])));
    assert.deepEqual(offered, Array.from({ length: commands }, () => ({ kind: "accepted" })));
    const deployed = await settledWithin(Array.from({ length: commands }, (_, index) =>
      client().registerDeployment({ deploymentRequestId: `d${String(index)}`, digest: "d", program })));
    assert.equal(deployed.length, commands);
    assert.equal((await settledWithin(Array.from({ length: commands }, (_, order) => register(instances[order]!)))).length, commands);
    open();
    assert.deepEqual((await settledWithin(answers)).map(inAWord), answers.map(() => "committed"));
  } finally {
    runtime.close();
  }
});

test("a pending command's client reads its own answer, never that of its identifier with other content", async () => {
  const { runtime, client, hold } = await ingress(serverPlaces);
  try {
    const open = hold();
    const before = Array.from({ length: populationCapacity.commandsWaiting }, (_, order) => client().command("publish", orderPublication(order)));
    await until("the waiting commands", () => runtime.unfinished.length === before.length);
    const first = client().command("publish", orderPublication(8, "same"));
    await until("the queue", async () => await client().backlog() === before.length + 1);
    const other = client().command("publish", orderPublication(9, "same"));
    await until("the queue", async () => await client().backlog() === before.length + 2);
    // The same command again finds the recorded outcome of its Update, `pending`, and reads the same answer.
    const again = client().command("publish", orderPublication(8, "same"));
    open();
    await Promise.all(before);
    const [answered, mismatched, repeated] = await Promise.all([first, other, again]);
    assert.equal(inAWord(answered), "committed");
    assert.deepEqual("refused" in mismatched ? mismatched : mismatched.resolution, { kind: "rejected", code: "command-content-mismatch" });
    assert.deepEqual(repeated, answered);
  } finally {
    runtime.close();
  }
});

test("the queue crosses a Continue-As-New, and every client reads its answer from the next Run", async () => {
  const { runtime, client, hold } = await ingress(serverPlaces);
  try {
    const open = hold();
    const answers = Array.from({ length: serverPlaces }, (_, order) => client().command("publish", orderPublication(order)));
    await until("the queue", async () => await client().backlog() === serverPlaces);
    runtime.suggested = true;
    open();
    assert.deepEqual((await settledWithin(answers)).map(inAWord), answers.map(() => "committed"));
    assert.ok(runtime.runs > 1);
  } finally {
    runtime.close();
  }
});

test("an answer no Update returned stays readable though the ledger yields it, and crosses a Continue-As-New", async () => {
  const pending = 2;
  const queued = populationCapacity.commandsWaiting + pending;
  const later = 12;
  const frame = { population: "P", config, rolloverEvents: null, continuationBytes: 0, historyBytes: 0, queryBytes: 196_608 };
  // Room for the queue and the few answers beside it; the ledger entries of all the commands take more.
  const bound = restingIngressBytes(frame, emptyIngress) + answerReserve(frame) + 4_000;
  const { runtime, client, hold } = await ingress(queued + later, 0, bound);
  try {
    const open = hold();
    const answers = Array.from({ length: queued }, (_, order) => client().command("publish", orderPublication(order)));
    await until("the queue", async () => await client().backlog() === queued);
    open();
    await Promise.all(answers);
    for (let order = queued; order < queued + later; order += 1) {
      assert.equal(inAWord(await client().command("publish", orderPublication(order))), "committed");
    }
    const read = async () => Promise.all(answers.map(async (_, order) => (await client().result(`confirm-${String(order)}`)).kind));
    // The commands whose Updates returned their answers are in the ledger only, which yielded them.
    assert.deepEqual((await read()).sort(), [...Array.from({ length: pending }, () => "settled"),
      ...Array.from({ length: populationCapacity.commandsWaiting }, () => "unknown")]);
    runtime.suggested = true;
    await until("the next Run", () => runtime.runs === 2);
    const unread = (await read()).flatMap((kind, order) => kind === "settled" ? [order] : []);
    assert.equal(unread.length, pending);
    // The Run forgot the Updates of the one before, so the same command enters the queue again.
    for (const order of unread) assert.equal(inAWord(await client().command("publish", orderPublication(order))), "committed");
  } finally {
    runtime.close();
  }
});

test("a Run stays while an answer no Update returned is young and larger than the next Run could carry", async () => {
  const waiting = populationCapacity.commandsWaiting;
  const { runtime, client, hold } = await ingress(3 * (waiting + 2));
  try {
    const long: string[] = [];
    // Each round leaves two answers whose ledger entries hold a 45,000-byte identifier twice: 540,000 bytes in all.
    for (let first = 0; first < 3 * (waiting + 2); first += waiting + 2) {
      const open = hold();
      const short = Array.from({ length: waiting }, (_, index) => client().command("publish", orderPublication(first + index)));
      await until("the waiting commands", () => runtime.unfinished.length === waiting);
      const pending = [waiting, waiting + 1].map((index) => {
        const commandId = `${String(first + index)}${"i".repeat(45_000)}`;
        long.push(commandId);
        return client().command("publish", orderPublication(first + index, commandId));
      });
      await until("the queue", async () => await client().backlog() === waiting + 2);
      open();
      assert.deepEqual((await Promise.all([...short, ...pending])).map(inAWord), Array.from({ length: waiting + 2 }, () => "committed"));
    }
    runtime.suggested = true;
    await new Promise((resolve) => setTimeout(resolve, 200));
    assert.equal(runtime.failure, null);
    assert.equal(runtime.runs, 1);
    for (const commandId of long) assert.equal((await client().result(commandId)).kind, "settled");
  } finally {
    runtime.close();
  }
});

/** A command that reaches nothing, its content `bytes` long. */
const wide = (commandId: string, bytes: number) => ({ ...orderPublication(0, commandId),
  criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: { kind: "string", value: "n".repeat(bytes) } }] });

const notTaken = (error: unknown): boolean => error instanceof NotTakenError;

test("a command the ingress had no room for is taken when it is made again", async () => {
  const { runtime, client, hold } = await ingress(1);
  try {
    const open = hold();
    const first = client().command("publish", orderPublication(0));
    await until("the queue", async () => await client().backlog() === 1);
    const queued: Promise<unknown>[] = [];
    let refused: string | null = null;
    for (let index = 0; refused === null; index += 1) {
      const command = client().command("publish", wide(`wide-${String(index)}`, 60_000));
      const taken = await Promise.race([command.then(() => true, () => false),
        until("the queue", async () => await client().backlog() === index + 2).then(() => true)]);
      if (taken) queued.push(command);
      else {
        await assert.rejects(command, notTaken);
        refused = `wide-${String(index)}`;
      }
    }
    open();
    assert.equal((await settledWithin([first, ...queued])).length, queued.length + 1);
    assert.equal(inAWord(await client().command("publish", wide(refused, 60_000))), "noMatch");
  } finally {
    runtime.close();
  }
});

test("a Run ends though deployers who never pause keep registering, and each request is answered", async () => {
  const { runtime, client, program } = await ingress(1);
  try {
    let stop = false;
    const deployers = Array.from({ length: 3 }, async (_, deployer) => {
      let deployed = 0;
      for (; !stop; deployed += 1) {
        const answer = await client().registerDeployment({ deploymentRequestId: `${String(deployer)}-${String(deployed)}`, digest: "d", program });
        assert.ok("deploymentId" in answer);
      }
      return deployed;
    });
    await until("the deployers", () => runtime.updates > 10);
    runtime.suggested = true;
    await until("the next Run", () => runtime.runs === 2).finally(() => {
      stop = true;
    });
    assert.ok((await Promise.all(deployers)).every((deployed) => deployed > 0));
  } finally {
    runtime.close();
  }
});

/** A bound with room for the answer in flight and `bytes` more. */
const boundWith = (bytes: number): number => {
  const frame = { population: "P", config, rolloverEvents: null, continuationBytes: 0, historyBytes: 0, queryBytes: 196_608 };
  return restingIngressBytes(frame, emptyIngress) + answerReserve(frame) + bytes;
};

/** Waits until the Run takes no more Updates, its count standing. */
async function standing(runtime: WorkflowRuntime): Promise<void> {
  for (let last = -1; last !== runtime.updates;) {
    last = runtime.updates;
    await new Promise((resolve) => setTimeout(resolve, 100));
  }
}

test("a broadcast under way reaches every receiver though commands behind it lengthen what the next Run must carry", async () => {
  const recalled = 30;
  const { runtime, client, hold, register, chains } = await ingress(serverPlaces, recalled, boundWith(190_000), { idLength: 12_000 });
  let stop = false;
  try {
    const open = hold();
    const broadcast = client().command("broadcast", recall);
    await until("the fan-out", async () => await client().backlog() === 1);
    // Room at rest for each, which the receivers still to reach need as well.
    const behind = [0, 1, 2].map((index) => client(1).command("publish", wide(`behind-${String(index)}`, 60_000)).then(inAWord, (error: unknown) => notTaken(error) || String(error)));
    await standing(runtime);
    const registering = Promise.all(chains.slice(0, serverPlaces).map(async (workflowId) => {
      while (!stop) await register(workflowId);
    }));
    registering.catch(() => undefined);
    await standing(runtime);
    open();
    const [answer] = await settledWithin([broadcast]);
    assert.ok(answer !== undefined, "not answered");
    assert.deepEqual(reachedBy(answer), Array.from({ length: recalled }, () => "delivered"));
    stop = true;
    await registering;
    for (const each of await settledWithin(behind)) assert.ok(each === true || each === "noMatch", String(each));
  } finally {
    stop = true;
    runtime.close();
  }
});

test("a receiver not yet reached registers once while the ingress turns others away", async () => {
  const { runtime, client, hold, register, chains } = await ingress(serverPlaces, 30, boundWith(60_000), { idLength: 12_000 });
  let stop = false;
  try {
    const open = hold();
    const broadcast = client().command("broadcast", recall);
    await until("the fan-out", async () => await client().backlog() === 1);
    const registering = Promise.all(chains.slice(0, serverPlaces).map(async (workflowId) => {
      while (!stop) await register(workflowId);
    }));
    registering.catch(() => undefined);
    await standing(runtime);
    // The last ones the broadcast reaches.
    assert.equal((await settledWithin(chains.slice(-5).map(register))).length, 5);
    open();
    assert.equal((await settledWithin([broadcast])).length, 1);
    stop = true;
    await registering;
  } finally {
    stop = true;
    runtime.close();
  }
});

test("a fan-out no Run could carry yet ends though registrations of others would use up the Run's Updates", async () => {
  const recalled = 30;
  // The Workflow IDs of the receivers still to reach take 360,000 bytes, which the next Run could not carry.
  const { runtime, client, hold, register, chains } = await ingress(serverPlaces, recalled, boundWith(60_000), { idLength: 12_000 });
  let stop = false;
  try {
    const open = hold();
    const broadcast = client().command("broadcast", recall);
    await until("the fan-out", async () => await client().backlog() === 1);
    const others = chains.slice(0, serverPlaces);
    const registering = Promise.all(others.map(async (workflowId) => {
      while (!stop) await register(workflowId);
    }));
    registering.catch(() => undefined);
    await standing(runtime);
    open();
    const [answer] = await settledWithin([broadcast]);
    assert.ok(answer !== undefined, `not answered; the Run took ${String(runtime.updates)} Updates`);
    assert.deepEqual(reachedBy(answer), Array.from({ length: recalled }, () => "delivered"));
    await until("the next Run", () => runtime.runs > 1);
    stop = true;
    await registering;
  } finally {
    stop = true;
    runtime.close();
  }
});

test("a broadcast whose fan-out no Run can bring to where it is carried is refused before its first receiver", async () => {
  const { runtime, client, calls } = await ingress(0, 34, boundWith(90_000), { idLength: 12_000, historyBytes: receiverLoad.addresses + 1_300_000 });
  try {
    // The next Run's history begins without the registrations.
    runtime.suggested = true;
    await until("the next Run", () => runtime.runs === 2);
    // Each of the deliveries needed records the broadcast's variables.
    const [answer] = await settledWithin([client().command("broadcast",
      { ...recall, variables: [{ name: "note", value: { kind: "string", value: "n".repeat(60_000) } }] })]);
    assert.ok(answer !== undefined && "resolution" in answer, JSON.stringify(answer));
    assert.deepEqual(answer.resolution, { kind: "rejected", code: "host.population.historyBudget" });
    assert.ok(calls.scans > 0);
    assert.equal(calls.deliveries, 0);
  } finally {
    runtime.close();
  }
});

test("a new chain registers beside others while the population's count has room for it", async () => {
  const { runtime, gate, registration, registered, chains } = await ingress(2);
  const capacity = populationCapacity as { registrations: number };
  const { registrations } = capacity;
  try {
    // One more than registered: a new chain goes to its shard alone, and so does whatever else waited with it.
    capacity.registrations = 3;
    let open = (): void => undefined;
    gate.shard = new Promise((resolve) => {
      open = resolve;
    });
    const running = (count: number) => until("the registrations", () => runtime.running === count);
    const first = runtime.retried("register", [registration(chains[0]!)]);
    await running(1);
    const second = runtime.retried("register", [registration(chains[1]!)]);
    await running(2);
    const added = runtime.retried("register", [registration(chains[0]!, "new")]);
    await running(3);
    open();
    assert.deepEqual(await Promise.all([first, second, added]), [null, null, null]);
    assert.equal(registered(), 3);
  } finally {
    capacity.registrations = registrations;
    runtime.close();
  }
});

test("a Timer firing waits for its answer in its Workflow, no Activity running meanwhile", async () => {
  const answer = { commandId: "ingress", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const asked: unknown[] = [];
  const runtime = new WorkflowRuntime({
    fireTimerStart: async () => ({ kind: "pending" }),
    readTimerStart: async ({ reads }: { reads: number }) => {
      asked.push(reads);
      return reads < 2 ? { kind: "pending" } : { kind: "answered", answer };
    },
  } as unknown as ConstructorParameters<typeof WorkflowRuntime>[0]);
  try {
    const fired = new Promise((resolve, reject) => {
      runtime.start((args: Parameters<typeof fireTimerStart>[0]) => fireTimerStart(args).then(resolve, reject),
        { population: "P", config, deploymentId: 1, startEvent: "Start", dueMs: 0 });
    });
    assert.deepEqual(await fired, answer);
    assert.deepEqual(asked, [1, 2]);
  } finally {
    runtime.close();
  }
});
