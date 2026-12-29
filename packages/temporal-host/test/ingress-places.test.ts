/**
 * The population ingress under the server's limit on unfinished Updates (`temporal-stand-in.ts`): the compiled ingress
 * Workflow, its real client, driver, kernel and registry shards, over chains held here that hand the registration of their
 * changed waits over as they answer a delivery and ask for the verdict on it, as a chain's Workflow does, an ended one its
 * removal too.
 */
import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import { test } from "node:test";

import { ServiceError, WorkflowUpdateFailedError } from "@temporalio/client";

import { SignalAddressTag } from "@bpmn-lean/kernel";

import { cibProgram, sizingModel } from "./fixtures/capacity-journey.ts";
import { Order, inAWord, orderInstances, orderProgram, orderPublication, reachedBy, recall } from "./fixtures/order-burst.ts";
import { TemporalStandIn, serverPlaces } from "./temporal-stand-in.ts";
import type { JsonValue } from "../src/port.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { createRunPopulationIngress } = await load("population-ingress") as typeof import("../src/population-ingress.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { PopulationClient } = await load("population-client") as typeof import("../src/population-client.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { emptyShard, distinctAddresses, shardLookupAll, shardRegister } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { emitUpdateId, keyedLookup, keyedRegistration, populationIngressWorkflowId, registrationUpdateId, verdictUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { emptyIngress, nextRunCode, populationCapacity } = await load("population") as typeof import("../src/population.ts");
const { registrationCapacityCode } = await load("population-registration") as typeof import("../src/population-registration.ts");
const { answerReserve, besideFanOutBytes, restingIngressBytes, widestCounts } = await load("population-carry") as typeof import("../src/population-carry.ts");
const { packMessageScan, packReceivers } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { noRecords } = await load("population-keys") as typeof import("../src/population-keys.ts");
const { fireTimerStart } = await load("timer-firing") as typeof import("../src/timer-firing.ts");
const { countedDigits, loads, receiverLoad, updateBudget } = await load("population-fence") as typeof import("../src/population-fence.ts");
const { dueOffers, handedBack, noOffers, offered } = await load("emit-offers") as typeof import("../src/emit-offers.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { historyBudget } = await load("population-history") as typeof import("../src/population-history.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
type Contract = import("../src/population-contract.ts").PopulationActivities;

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");

/**
 * An ingress, its continuation and history bounds lowered to `lowered`, with `published` orders waiting for their
 * Messages and `recalled` for the Signal, all registered (`orderInstances`), these under Workflow IDs of `idLength` characters,
 * and `starts` deployments that the Signal starts; each delivery makes its receiver throw `throws`.
 */
async function ingress(published: number, recalled = 0, continuationBytes: number | null = null,
  lowered: { readonly idLength?: number; readonly historyBytes?: number; readonly starts?: number;
    readonly throws?: readonly JsonValue[] } = {}) {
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
  const shards = new Map<number, typeof emptyShard>();
  let revision = 0;
  /** The next registration of `workflowId`, or of a new chain `as` that holds the same waits. */
  const registration = (workflowId: string, as: string | null = null) => {
    const { instanceId, deploymentId, program, state } = chain(workflowId);
    const view = kernelPort.hostView(program, state);
    revision += 1;
    return keyedRegistration({ workflowId: as ?? workflowId, processInstanceId: as ?? instanceId, deploymentId, revision,
      addresses: view.status === "running" ? distinctAddresses(view.addresses ?? []) : [] });
  };
  /** An Update of the ingress by whoever acts. */
  const update = (name: string, request: unknown, updateId?: string) =>
    client.workflow.getHandle(ingressId).executeUpdate(name, { args: [request], ...(updateId === undefined ? {} : { updateId }) });
  const register = (workflowId: string, as: string | null = null): Promise<void> => made(registration(workflowId, as));
  const made = async (registered: ReturnType<typeof registration>): Promise<void> => {
    for (;;) {
      try {
        assert.notEqual((await update("register", registered, registrationUpdateId(registered)) as { readonly kind: string }).kind, "refused");
        return;
      } catch (error) {
        // The Activity's retry, after the ingress's validator or the server refused it.
        if (!(error instanceof WorkflowUpdateFailedError || error instanceof ServiceError)) throw error;
        await new Promise((resolve) => setTimeout(resolve, 1_000));
      }
    }
  };
  /** What a chain hands over with its answer, which it registers by itself as well, as the Activity `registerPopulation` does. */
  const handsOver = (reach: string, workflowId: string, as: string | null = null) => {
    const registered = registration(workflowId, as);
    const id = registrationUpdateId(registered);
    const { processInstanceId, revision: at } = registered;
    void call(async () => {
      await update("registrationVerdict", { reach, id, workflowId: registered.workflowId, processInstanceId, revision: at }, verdictUpdateId(id))
        .catch(async (error: unknown) => {
          if (!(error instanceof WorkflowUpdateFailedError || error instanceof ServiceError)) throw error;
          await made(registered);
        });
    });
    return { id, registration: registered };
  };
  const starts = Array.from({ length: lowered.starts ?? 0 }, (_, index) => {
    const { program } = deployments.get(Order.Recalled)!;
    const held = populationPort.registerSummary(populationPort.emptyRegistry, index + 1, populationPort.deploymentSummary(program), 0);
    if (!("summary" in held)) throw new Error(held.refused);
    return { deploymentId: index + 1, refusesVariables: false, summary: held.summary, receivers: [populationPort.startReceiver(index + 1, "Start")] };
  });
  /** The Signals of each read that closed a cascade, none of which anybody waits for. */
  const closed: (readonly unknown[])[] = [];
  const started = new Set<string>();
  const calls = { scans: 0, deliveries: 0, deployments: 0, requestRecords: 0 };
  /** What a delivery waits for before it registers, so a test holds a fan-out under way, and what the shard and a deployment's start wait for. */
  const gate = { opened: Promise.resolve(), scan: Promise.resolve(), shard: Promise.resolve(), deployment: Promise.resolve(), keys: Promise.resolve() };
  /** The chain that offered an emit, told that it was handed back or settled. */
  const emitter = { wake: (_wake: import("../src/population-contract.ts").EmitWake): void | Promise<void> => undefined, settle: (_revision: number): void | Promise<void> => undefined };
  /** The hand-off a chain owes, for which it refuses deliveries until the ingress read it, and the Signals of that hand-off. */
  const owed = new Map<string, import("../src/population-contract.ts").OwedEmit & { readonly intents: readonly JsonValue[] }>();
  /** The commands' records, as their Workflows keep them. */
  const records = new Map<string, import("../src/population-contract.ts").CommandRecord>();
  const activities: Partial<Contract> = {
    readCommandRecord: async ({ commandId }) => records.get(commandId) ?? null,
    writeCommandRecord: async ({ record }) => {
      records.set(record.answer.commandId, record);
      return record;
    },
    startShard: async () => "first",
    openShard: async () => true,
    findDeploymentRequest: async () => null,
    readShardRecords: async () => noRecords,
    measureKeyShard: async () => null,
    startDeployment: async () => {
      calls.deployments += 1;
      await gate.deployment;
    },
    writeShardRecords: async ({ writes }) => {
      if (writes.requests.length > 0) calls.requestRecords += 1;
      else await gate.keys;
      return null;
    },
    registerAtShard: async ({ shard, registration, admitsNew, keyRoom }) => {
      await gate.shard;
      const [next, outcome] = shardRegister({ population: "P", shard }, shards.get(shard) ?? emptyShard, registration, admitsNew, registrationCapacityCode, keyRoom);
      shards.set(shard, next);
      return outcome;
    },
    askReceivers: async ({ action }) => {
      if (action.kind !== "scanMessage" && action.kind !== "scanSignal") throw new Error(`unexpected ${action.kind}`);
      calls.scans += 1;
      await gate.scan;
      const found = [...shards.values()].flatMap((shard) => shardLookupAll(shard, keyedLookup(action.lookup))).sort().map((workflowId) => ({ workflowId, ...chain(workflowId) }));
      return { next: null, answer: action.kind === "scanMessage"
        ? { kind: "messageScan", chains: found.map(({ workflowId, program, state }) =>
          ({ workflowId, scan: packMessageScan(populationPort.messageReceivers(program, state, action.publication)) })) }
        : { kind: "signalScan", starts, chains: found.map(({ workflowId, instanceId, program, state }) => ({ workflowId, instanceId,
          refusesVariables: populationPort.refusesSignalVariables(program),
          receivers: packReceivers(populationPort.signalReceivers(program, state, action.address, action.emitter) as readonly JsonValue[]) })) } };
    },
    /** What a hand-off reaches here: the Signal starts, and no chain. */
    readSnapshot: async () => ({ next: null, answer: { kind: "signalScan", chains: [], starts } }),
    findFirstReceiver: async ({ signals }) => {
      closed.push(signals.map((signal) => signal.address));
      return { passed: signals.length, first: null, lost: null };
    },
    startPopulation: async ({ reach, instanceId }) => {
      started.add(instanceId);
      // Its first waits, and those after an input it committed meanwhile: the most one receiver may bring.
      const like = chains.keys().next().value!;
      await register(like, instanceId);
      return { outcome: { kind: "committed", instanceId, intents: [] }, registration: handsOver(reach, like, instanceId) };
    },
    readPopulationIntents: async ({ workflowId }) => {
      const owes = owed.get(workflowId);
      owed.delete(workflowId);
      return owes === undefined ? null : { instanceId: chain(workflowId).instanceId, intents: owes.intents };
    },
    settlePopulationEmit: async ({ revision }) => { await emitter.settle(revision); },
    wakePopulationEmit: async ({ wake }) => { await emitter.wake(wake); },
    deliverInOrder: async ({ reach, workflowId, delivery }) => {
      const owes = owed.get(workflowId);
      if (owes !== undefined) {
        const { revision, commandId, count } = owes;
        await gate.opened;
        return { outcome: { kind: "owes", emit: { revision, commandId, count } }, registration: null };
      }
      calls.deliveries += 1;
      const reached = chain(workflowId);
      const step = populationPort.populationReach(reached.program, reached.state, delivery, Date.now());
      if (step.kind !== "committed") throw new Error(`the delivery ${step.kind}`);
      chains.set(workflowId, { ...reached, state: step.state });
      await gate.opened;
      return { outcome: { kind: "committed", instanceId: reached.instanceId, intents: lowered.throws ?? [] }, registration: handsOver(reach, workflowId) };
    },
  };
  const temporal = new TemporalStandIn({
    workflows: { runPopulationIngress: createRunPopulationIngress(kernelPort, populationPort) },
    activities: activities as ConstructorParameters<typeof TemporalStandIn>[0]["activities"],
  });
  const client = temporal.client();
  createdIngress(temporal, config, { continuationBytes, historyBytes: lowered.historyBytes ?? null });
  const population = new PopulationClient(client, "P", config);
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
  /** Lets the ingress go on until its Run takes no more Updates: at rest, or the most it held unchanged for longer than a refused sender pauses. */
  const standing = async (): Promise<void> => {
    let [most, since] = [0, temporal.now];
    await temporal.settle(() => {
      if (run().updates.size > most) [most, since] = [run().updates.size, temporal.now];
      return temporal.now - since > 15_000;
    });
  };
  /** Suggests Continue-As-New to the Run, which learns of it by its next Workflow Task, here an ended chain's registration. */
  const suggest = async (): Promise<void> => {
    run().info.continueAsNewSuggested = true;
    void call(() => register(chains.keys().next().value!));
    await temporal.settle(() => false, { patient: false });
  };
  for (const [order, { deploymentId, json }] of deployments) {
    const [deployed] = await settled([call((ingress) => ingress.registerDeployment({ deploymentRequestId: order, label: null, digest: "d", program: json }))]);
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
  return { temporal, client, call, publish, settled, until, run, suggest, standing, hold, gate, emitter, owed, started, registration, calls, closed, chains: [...chains.keys()],
    update: (name: string, request: unknown, updateId?: string) => call(() => update(name, request, updateId)), register: (workflowId: string) => call(() => register(workflowId)),
    backlog: () => temporal.peek(ingressId, "populationBacklog"), registered: () => [...shards.values()].reduce((sum, shard) => sum + shard.registrations.length, 0),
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

test("the places table classes every Update the host defines, and only commands and a reached chain's question wait on the fan-out", async () => {
  const src = new URL("../src/", import.meta.url);
  const sources = (await Promise.all((await readdir(src)).filter((name) => name.endsWith(".ts")).map((name) => readFile(new URL(name, src), "utf8")))).join("\n");
  const defined = [...sources.matchAll(/\bdefineUpdate\b(?:<[^;]*>)?\("(\w+)"\)/g)].map(([, name]) => name!);
  assert.equal(defined.length, sources.match(/\bdefineUpdate\b\s*[<(]/g)!.length);
  const places = await updatePlaces();
  assert.deepEqual(places.map(({ name }) => name).sort(), defined.sort());
  assert.deepEqual(places.filter(({ waits }) => waits).map(({ receiver, name }) => `${receiver} ${name}`), ["Ingress command", "Ingress registrationVerdict"]);
});

test("while a fan-out is under way its queue holds four places, so registrations and deployments go on", async () => {
  const commands = 2 * serverPlaces;
  const { call, publish, settled, until, run, backlog, hold, register, update, program } = await ingress(commands);
  const open = hold();
  const instances = orderInstances(commands, 0).map(({ instanceId }) => instanceId);
  const answers = instances.map((_, order) => publish(order));
  await until("the queue", () => backlog() === commands);
  await until("the burst's Workflow Tasks", () => run().unfinished.length <= populationCapacity.commandsWaiting);
  assert.deepEqual(run().unfinished, Array.from({ length: populationCapacity.commandsWaiting }, () => "command"));
  // None waits for the fan-out, whatever number of each arrives at once.
  // The places table's ingress Updates that wait on no fan-out, none forgotten.
  assert.deepEqual((await updatePlaces()).filter(({ receiver, waits }) => receiver === "Ingress" && !waits).map(({ name }) => name).sort(),
    ["emit", "register", "registerDeployment"]);
  const offered = await settled(Array.from({ length: commands }, (_, index) =>
    update("emit", { reference: { workflowId: instances[index]!, revision: 1, commandId: `c${String(index)}`, count: 1, digest: "" }, behind: null })));
  assert.deepEqual(offered, Array.from({ length: commands }, () => ({ kind: "accepted" })));
  const deployed = await settled(Array.from({ length: commands }, (_, index) =>
    call((client) => client.registerDeployment({ deploymentRequestId: `d${String(index)}`, label: null, digest: "d", program }))));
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
  const unread = read().flatMap((kind, order) => kind === "settled" ? [order] : []);
  assert.equal(unread.length, pending);
  // The Run forgot the Updates of the one before, so the same command enters the queue again.
  for (const order of unread) assert.deepEqual((await settled([publish(order)])).map(inAWord), ["committed"]);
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

/** The Signal `name` as the instance `processInstanceId` threw it. */
const thrownBy = (processInstanceId: string, name: string) =>
  ({ address: { tag: SignalAddressTag.Named, name }, variables: [], businessKey: null, origin: { processInstanceId, element: "Throw", activation: 1 }, issuer: null });

/** A command that reaches nothing, its content `bytes` long. */
const wide = (commandId: string, bytes: number) => ({ ...orderPublication(0, commandId),
  criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: { kind: "string", value: "n".repeat(bytes) } }] });

test("a command the ingress had no room for is taken when it is made again", async () => {
  const { call, publish, settled, until, backlog, hold } = await ingress(1);
  const open = hold();
  const first = publish(0);
  await until("the queue", () => backlog() === 1);
  const queued: Promise<unknown>[] = [];
  let refused: string | null = null;
  for (let index = 0; refused === null; index += 1) {
    const command = call((client) => client.command("publish", wide(`wide-${String(index)}`, 60_000)));
    let failure: unknown = null;
    command.catch((error: unknown) => { failure = error; });
    await until("the queue or a refusal", () => failure !== null || backlog() === index + 2);
    if (failure === null) queued.push(command);
    else {
      assert.ok(failure instanceof NotTakenError);
      refused = `wide-${String(index)}`;
    }
  }
  open();
  assert.equal((await settled([first, ...queued])).length, queued.length + 1);
  assert.deepEqual((await settled([call((client) => client.command("publish", wide(refused, 60_000)))])).map(inAWord), ["noMatch"]);
});

test("a command sent again while its first sending waits in the queue takes no other place and gets that one's answer, room or none", async () => {
  for (const full of [false, true]) {
    const { temporal, call, publish, settled, until, run, backlog, hold, calls } = await ingress(2);
    const wideOne = () => call((client) => client.command("publish", wide("wide-0", 60_000)));
    const open = hold();
    const queued: Promise<unknown>[] = [publish(0), publish(1), wideOne()];
    await until("the queue behind the first delivery", () => backlog() === 3 && calls.deliveries === 1);
    for (let refused = !full; !refused;) {
      const command = call((client) => client.command("publish", wide(`wide-${String(queued.length)}`, 60_000)));
      command.catch(() => { refused = true; });
      await until("the queue or a refusal", () => refused || backlog() === queued.length + 1);
      if (!refused) queued.push(command);
    }
    run().info.continueAsNewSuggested = true;
    const openNext = hold();
    open();
    await until("the next Run's first delivery", () => run().ordinal === 2 && calls.deliveries === 2);
    const again = wideOne();
    let failure: unknown = null;
    again.catch((error: unknown) => { failure = error; });
    const other = call((client) => client.command("publish", wide("other", 60_000)));
    const told = full ? assert.rejects(other, NotTakenError, "there is no room for another command") : other;
    await temporal.settle(() => false, { patient: false });
    assert.equal(failure, null);
    assert.equal(backlog(), queued.length - 1 + (full ? 0 : 1));
    openNext();
    await settled([...queued, again, told]);
    assert.deepEqual(await again, await queued[2]);
  }
});

// The repeat's caller and the first sending's, whose Run told it `pending`, both read the one answer. A repeat that took it
// away left the first caller nothing once the ledger forgot the command: a refusal of other content is in no record.
for (const [content, bytes, told] of [["other content under its identifier", 10, "command-content-mismatch"], ["the same content", 60_000, "noMatch"]] as const) {
  test(`a repeat that joins a queued command leaves its answer to the caller told pending before, though the identifier answered ${content}`, async () => {
    const { temporal, call, publish, settled, until, run, backlog, hold, calls } = await ingress(3);
    const command = wide("wide", 60_000);
    await settled([call((client) => client.command("publish", wide("wide", bytes)))]);
    // In the same Run the server itself joins a repeat to the first Update.
    run().info.continueAsNewSuggested = true;
    await settled([call((client) => client.command("publish", wide("before", 1)))]);
    await until("the second Run", () => run().ordinal === 2);
    const open = hold();
    const orders: Promise<unknown>[] = [publish(0), publish(1)];
    const submit = () => call((client) => client.submit("publish", command));
    const original = submit();
    await until("the queue behind the first delivery", () => backlog() === 3 && calls.deliveries === 1);
    run().info.continueAsNewSuggested = true;
    const openNext = hold();
    open();
    await until("the third Run's first delivery", () => run().ordinal === 3 && calls.deliveries === 2);
    assert.deepEqual(await original, { kind: "pending" });
    const again = submit();
    await until("the repeat at the ingress", () => run().updates.size > 0);
    openNext();
    await settled([...orders, again]);
    // As many commands as the ingress takes behind a delivery, for whose room its ledger yields every entry.
    const openLast = hold();
    const last = publish(2);
    await until("the last delivery", () => calls.deliveries === 3);
    const later: Promise<unknown>[] = [];
    for (const width of [...Array.from({ length: 8 }, () => 60_000), ...Array.from({ length: 100 }, (_, index) => 10_000 - 100 * index)]) {
      later.push(call((client) => client.submit("publish", wide(`later-${String(later.length)}`, width)))
        .catch((error: unknown) => { assert.ok(error instanceof NotTakenError); }));
      await temporal.settle(() => false, { patient: false });
    }
    const [answer] = await settled([call((client) => client.answered("publish", command, 1))]);
    assert.ok(answer != null, "settled");
    assert.equal(JSON.stringify(answer.resolution).includes(told), true, JSON.stringify(answer.resolution));
    assert.deepEqual(await again, { kind: "pending" }, "the repeat reads the answer as the first caller does");
    openLast();
    await settled([last, ...later]);
  });
}

// Whoever finds the request's record takes the registration for complete, so it says so of every other shard too.
test("a deployment request is recorded only once every other key shard took the deployment's records", async () => {
  const { temporal, call, settled, program, calls, gate, client } = await ingress(1);
  const { deployments, requestRecords } = calls;
  let open = (): void => undefined;
  gate.keys = new Promise((resolve) => { open = resolve; });
  const registering = call((client) => client.registerDeployment({ deploymentRequestId: "request", label: null, digest: "d", program }));
  await temporal.settle(() => false, { patient: false });
  assert.deepEqual([calls.deployments - deployments, calls.requestRecords - requestRecords], [1, 0]);
  // So a refusal that knows no earlier sending decides nothing about the request: this one is registering meanwhile.
  const others = new PopulationClient(client, "P", { ...config, historyEventBudget: 5 });
  assert.deepEqual(await settled([call(() => others.registerDeployment({ deploymentRequestId: "request", label: null, digest: "d", program }))]),
    [{ refused: "host.population.configurationConflict" }]);
  open();
  const [answer] = await settled([registering]);
  assert.ok(answer !== undefined && "deploymentId" in answer);
  assert.equal(calls.requestRecords - requestRecords, 1);
});

test("a Run ends though deployers who never pause keep registering, and each request is answered", async () => {
  const { call, settled, until, run, program } = await ingress(1);
  let stop = false;
  const deployers = Array.from({ length: 3 }, (_, deployer) => call(async (client) => {
    let deployed = 0;
    for (; !stop; deployed += 1) {
      const answer = await client.registerDeployment({ deploymentRequestId: `${String(deployer)}-${String(deployed)}`, label: null, digest: "d", program });
      assert.ok("deploymentId" in answer);
    }
    return deployed;
  }));
  await until("the deployers", () => run().updates.size > 10);
  run().info.continueAsNewSuggested = true;
  await until("the next Run", () => run().ordinal === 2);
  stop = true;
  assert.ok((await settled(deployers)).every((deployed) => deployed > 0));
  assert.equal((await Promise.all(deployers)).length, 3);
});

/** A bound with room for the answer in flight and `bytes` more. */
const boundWith = (bytes: number): number => {
  const frame = { population: "P", config, rolloverEvents: null, continuationBytes: 0, historyBytes: 0, queryBytes: 196_608 };
  return restingIngressBytes(frame, emptyIngress) + answerReserve(frame) + bytes;
};

test("deployments made while a scan takes its time fill the Run to its history budget and no further, and all are taken in the end", async () => {
  // Above the room a scan wants of its Run, and as the real budget far above what the server suggests to end a Run at.
  const historyBytes = 16 * 1_048_576;
  const { call, settled, until, run, standing, gate, calls } = await ingress(0, 1, null, { historyBytes });
  const program = await cibProgram(sizingModel(1, [], 150_000));
  let open = (): void => undefined;
  gate.scan = new Promise((resolve) => { open = resolve; });
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the scan", () => calls.scans === 1);
  const first = run().info.runId;
  const deployers = Array.from({ length: 60 }, (_, index) => call(async (client) => {
    for (;;) {
      try {
        const answer = await client.registerDeployment({ deploymentRequestId: `more-${String(index)}`, label: null, digest: "d", program });
        return "deploymentId" in answer ? answer.deploymentId : assert.fail(answer.refused);
      } catch (error) {
        // Its caller makes it again.
        if (!(error instanceof NotTakenError) || error.code !== nextRunCode) throw error;
      }
      await new Promise((resolve) => setTimeout(resolve, 5_000));
    }
  }));
  await standing();
  const { runId, historySize } = run().info;
  assert.equal(runId, first, "a Run with a scan under way does not end");
  assert.ok(historySize <= historyBytes, `${String(historySize)} bytes`);
  assert.ok(historySize > historyBytes / 2, `${String(historySize)} bytes, so the budget is what turned the others away`);
  open();
  assert.equal(new Set(await settled(deployers)).size, deployers.length);
  assert.deepEqual((await settled([broadcast])).map(inAWord), ["fanOut"]);
  assert.notEqual(run().info.runId, first);
  assert.equal(run().taskFailure, null);
});

test("a delivery under way keeps its room in the Run's history from a deployment, which the next Run takes", async () => {
  const { call, settled, until, run, hold, calls, program, update } = await ingress(0, 1);
  const request = { deploymentRequestId: "more", label: null, digest: "d", program, config };
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the delivery", () => calls.deliveries === 1);
  const first = run().info.runId;
  // Room for the deployment and a few Workflow Tasks, and not for what the delivery and the answer's record may write.
  run().info.historySize = historyBudget.bytes - loads.registerDeployment(request).bytes - 100_000;
  const refused = update("registerDeployment", request).then(() => null, (error: unknown) => error);
  assert.ok((await settled([refused]))[0] instanceof WorkflowUpdateFailedError);
  open();
  assert.deepEqual((await settled([broadcast])).map(inAWord), ["fanOut"]);
  const [deployed] = await settled([call((client) => client.registerDeployment({ deploymentRequestId: "more", label: null, digest: "d", program }))]);
  assert.ok(deployed !== undefined && "deploymentId" in deployed);
  assert.notEqual(run().info.runId, first);
});

test("a broadcast under way reaches every receiver though commands behind it lengthen what the next Run must carry", async () => {
  const recalled = 30;
  const { call, settled, until, backlog, standing, hold, register, calls, chains } = await ingress(serverPlaces, recalled, boundWith(190_000), { idLength: 12_000 });
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the fan-out", () => backlog() === 1);
  // Room at rest for each, which the receivers still to reach need as well.
  const behind = [0, 1, 2].map((index) => call((client) => client.command("publish", wide(`behind-${String(index)}`, 60_000))
    .then(inAWord, (error: unknown) => error instanceof NotTakenError || String(error))));
  await standing();
  let stop = false;
  const registering = chains.slice(0, serverPlaces).map(async (workflowId) => {
    while (!stop) await register(workflowId);
  });
  await standing();
  open();
  // They go on until the last delivery. The answer comes by a read that waits, for which time must pass.
  await until("the last receiver", () => calls.deliveries === recalled);
  stop = true;
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined, "not answered");
  assert.deepEqual(reachedBy(answer), Array.from({ length: recalled }, () => "delivered"));
  assert.equal((await settled(registering)).length, registering.length);
  const after = await settled(behind);
  assert.equal(after.length, behind.length);
  for (const each of after) assert.ok(each === true || each === "noMatch", String(each));
});

// The time of a step counts from its own beginning, so a healthy fan-out may take longer than a step that waits for nobody.
test("a fan-out that reaches a receiver every fifty seconds is not told as standing, however long it takes", async () => {
  const recalled = 30;
  const { temporal, call, settled, until, gate, calls } = await ingress(serverPlaces, recalled);
  Object.defineProperty(gate, "opened", { get: () => new Promise((resolve) => { setTimeout(resolve, 50_000); }) });
  const began = temporal.now;
  const broadcast = call((client) => client.command("broadcast", recall)).catch((error: unknown) => error);
  await until("most receivers", () => calls.deliveries === recalled - 2);
  assert.ok(temporal.now - began > 20 * 60_000, String(temporal.now - began));
  assert.deepEqual(await settled([call(async (client) => (await client.standing()).stands)]), [[]]);
  assert.ok(!((await settled([broadcast]))[0] instanceof Error));
});

test("a receiver not yet reached registers once while the ingress turns others away", async () => {
  const { call, settled, until, backlog, standing, hold, register, chains } = await ingress(serverPlaces, 30, boundWith(60_000), { idLength: 12_000 });
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the fan-out", () => backlog() === 1);
  let stop = false;
  const registering = chains.slice(0, serverPlaces).map(async (workflowId) => {
    while (!stop) await register(workflowId);
  });
  await standing();
  // The last ones the broadcast reaches.
  assert.equal((await settled(chains.slice(-5).map(register))).length, 5);
  open();
  assert.equal((await settled([broadcast])).length, 1);
  stop = true;
  assert.equal((await settled(registering)).length, registering.length);
});

// A chain whose Run holds all the Updates it may take refuses the settlement until its next Run, which begins only once the
// ingress took what the chain owes it: the population stood for good (found 2026-12-27, reproduced in process).
test("a chain whose hand-off is settled registers and offers its next Signals while the ingress turns others away", async () => {
  const { settled, until, run, emitter, standing, register, update, chains } = await ingress(serverPlaces);
  const [chain, ...others] = chains.toReversed();
  const offer = (revision: number, workflowId = chain!) =>
    update("emit", { reference: { workflowId, revision, commandId: `threw ${String(revision)}`, count: 1, digest: "" }, behind: null });
  let [settling, end] = [false, (): void => undefined];
  emitter.settle = () => {
    settling = true;
    return new Promise<void>((resolve) => { end = resolve; });
  };
  assert.deepEqual(await settled([offer(1)]), [{ kind: "accepted" }]);
  await until("the settlement", () => settling);
  let stop = false;
  const registering = others.map(async (workflowId) => {
    while (!stop) await register(workflowId);
  });
  await standing();
  const full = run();
  await settled([assert.rejects(offer(1, others[0]!), WorkflowUpdateFailedError, "another chain has to wait for the next Run")]);
  let taken = false;
  const owes = Promise.all([register(chain!), offer(2)]).then(() => { taken = true; });
  await until("what the chain owes", () => taken);
  assert.equal(run(), full, "no other Run took it");
  emitter.settle = () => undefined;
  end();
  stop = true;
  assert.equal((await settled([owes, ...registering])).length, registering.length + 1);
});

test("a fan-out no Run could carry yet ends though registrations of others would use up the Run's Updates", async () => {
  const recalled = 30;
  // The Workflow IDs of the receivers still to reach take 360,000 bytes, which the next Run could not carry.
  const { call, settled, until, run, backlog, standing, hold, register, chains } = await ingress(serverPlaces, recalled, boundWith(60_000), { idLength: 12_000 });
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the fan-out", () => backlog() === 1);
  let stop = false;
  const registering = chains.slice(0, serverPlaces).map(async (workflowId) => {
    while (!stop) await register(workflowId);
  });
  await standing();
  open();
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined, `not answered; the Run took ${String(run().updates.size)} Updates`);
  assert.deepEqual(reachedBy(answer), Array.from({ length: recalled }, () => "delivered"));
  await until("the next Run", () => run().ordinal > 1);
  stop = true;
  assert.equal((await settled(registering)).length, registering.length);
});

// Each receiver that throws is one instance's ordinary step, and a broadcast that stops part way cannot be taken back.
test("a broadcast interrupted by a hand-off keeps the places of the receivers it has still to reach", async () => {
  const recalled = 30;
  const { call, calls, settled, until, backlog, standing, hold, register, emitter, owed, chains } = await ingress(serverPlaces, recalled, boundWith(60_000), { idLength: 12_000 });
  owed.set(chains[serverPlaces + 1]!, { revision: 1, commandId: "threw", count: 1, intents: [] });
  const during: string[] = [];
  emitter.settle = async () => {
    // One that the broadcast has still to reach is taken for a receiver of it, whatever is under way.
    setTimeout(() => { void register(chains.at(-1)!).then(() => { during.push("registered"); }); }, 5_000);
    await new Promise((resolve) => setTimeout(resolve, 10_000));
    during.push("settled");
  };
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the fan-out", () => backlog() === 1);
  let stop = false;
  const registering = chains.slice(0, serverPlaces).map(async (workflowId) => {
    while (!stop) await register(workflowId);
  });
  await standing();
  open();
  await until("the last receiver, or the end of the broadcast", () => calls.deliveries === recalled || backlog() === 0);
  stop = true;
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined, "not answered");
  assert.deepEqual(reachedBy(answer), Array.from({ length: recalled }, () => "delivered"));
  assert.deepEqual(during, ["registered", "settled"]);
  assert.equal((await settled(registering)).length, registering.length);
});

test("a hand-off that goes before a delivery begins in the next Run where this one is full and could no longer be carried with it", async () => {
  const starts = 3;
  // The hand-off names its chain once more, for which the carry has no room.
  const { call, calls, settled, until, run, backlog, standing, hold, register, owed, started, chains } = await ingress(serverPlaces, 1, boundWith(70_000), { idLength: 140_000, starts });
  owed.set(chains.at(-1)!, { revision: 1, commandId: "threw", count: 1, intents: [thrownBy("thrower", "no chain waits for it")] });
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the fan-out", () => backlog() === 1);
  let stop = false;
  const registering = chains.slice(0, serverPlaces).map(async (workflowId) => {
    while (!stop) await register(workflowId);
  });
  await standing();
  assert.ok(run().updates.size >= updateBudget.perRun - updateBudget.margin, String(run().updates.size));
  open();
  await until("the end of the broadcast", () => backlog() === 0);
  stop = true;
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined, "not answered");
  assert.deepEqual(reachedBy(answer), ["delivered", "started", "started", "started"]);
  assert.equal(started.size, 2 * starts, "the hand-off and the broadcast start one instance of each");
  assert.equal((await settled(registering)).length, registering.length);
});

test("a broadcast whose fan-out no Run can bring to where it is carried is refused before its first receiver", async () => {
  const { call, settled, until, run, calls } = await ingress(0, 34, boundWith(90_000), { idLength: 12_000, historyBytes: receiverLoad.addresses + 1_300_000 });
  // The next Run's history begins without the registrations.
  run().info.continueAsNewSuggested = true;
  // Each of the deliveries needed records the broadcast's variables.
  const broadcast = call((client) => client.command("broadcast", { ...recall, variables: [{ name: "note", value: { kind: "string", value: "n".repeat(60_000) } }] }));
  await until("the next Run", () => run().ordinal === 2);
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined && "resolution" in answer, JSON.stringify(answer));
  assert.deepEqual(answer.resolution, { kind: "rejected", code: "host.population.historyBudget" });
  assert.ok(calls.scans > 0);
  assert.equal(calls.deliveries, 0);
});

test("a cascade no Run can carry, whose Run's history is used up, looks up all its receiver threw at once and stops at the next receiver", async () => {
  const throws = ["S-0", "S-1", "S-2"].map((name) => thrownBy("thrower", name));
  const signals = throws.map(({ address }) => address);
  const { call, settled, until, hold, run, calls, closed } = await ingress(0, 34, boundWith(90_000), { idLength: 12_000, throws });
  const open = hold();
  const broadcast = call((client) => client.command("broadcast", recall));
  await until("the first delivery", () => calls.deliveries === 1);
  // Room for the receiver's outcome and the answer's record, and for no page.
  run().info.historySize = historyBudget.bytes - 1_000_000;
  open();
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined, "not answered");
  assert.deepEqual(reachedBy(answer), ["delivered", "failed"]);
  assert.deepEqual([closed, calls.deliveries], [[signals], 1]);
  await until("the next Run", () => run().ordinal === 2);
});

test("a broadcast's receivers write no more than the share the Run keeps for each, and none registers a second time what it handed over", async () => {
  const recalled = 203;
  const command = { ...recall, commandId: "c".repeat(32_000) };
  // The Workflow IDs of the receivers still to reach take more than the next Run could carry until most are reached.
  const { temporal, call, settled, until, run } = await ingress(0, recalled, boundWith(100_000), { idLength: 1_700 });
  run().info.continueAsNewSuggested = true;
  const broadcast = call((client) => client.command("broadcast", command));
  await until("the next Run", () => run().ordinal === 2);
  const held = run();
  const { historySize } = held.info;
  const [answer] = await settled([broadcast]);
  assert.ok(answer !== undefined);
  assert.deepEqual(reachedBy(answer), Array.from({ length: recalled }, () => "delivered"));
  await temporal.settle(() => false, { patient: false });
  const asked = temporal.executions.get(ingressId)!.flatMap(({ updates }) => [...updates.values()]).filter(({ name }) => name !== "command");
  assert.equal(asked.filter(({ name }) => name === "registrationVerdict").length, recalled);
  assert.equal(asked.filter(({ name }) => name === "register").length, recalled, "those made before the broadcast, and no whole one after it");
  const inOneRun = [...held.updates.values()].filter(({ name }) => name === "registrationVerdict").length;
  assert.ok(inOneRun > 100, String(inOneRun));
  // The share is that of the item, in which the identifier stands twice.
  assert.ok(held.info.historySize - historySize < inOneRun * (2 * canonicalBytes(command) + receiverLoad.each.bytes) + 2 * chainCapacity.queryBytes);
});

test("a broadcast whose starts lengthen the carry past the bound goes on in the next Run before they do", async () => {
  const starts = 160;
  const { call, settled } = await ingress(1, 0, boundWith(44_000), { starts });
  const budget = updateBudget as { perRun: number };
  const { perRun } = budget;
  try {
    // Enough for the starts until the carry has grown, or for those from there until it fits again, and not for both.
    budget.perRun = updateBudget.margin + 160;
    const broadcast = call((client) => client.command("broadcast", { ...recall, commandId: "c".repeat(980),
      variables: Array.from({ length: 44 }, (_, index) => ({ name: `v${String(index).padStart(2, "0")}`, value: { kind: "string", value: "n".repeat(860) } })) }));
    const [answer] = await settled([broadcast]);
    assert.ok(answer !== undefined, "not answered");
    assert.deepEqual(reachedBy(answer), Array.from({ length: starts }, () => "started"));
  } finally {
    budget.perRun = perRun;
  }
});

for (const [what, wake] of [["never answers", () => new Promise<void>(() => undefined)], ["refuses", () => Promise.reject(new Error("refused"))]] as const) {
  test(`a Run ends though the chain it hands an emit back to ${what} its wake`, async () => {
    const { temporal, call, settled, until, hold, run, calls, emitter, update } = await ingress(0, 3, boundWith(60_000));
    let wakes = 0;
    emitter.wake = () => {
      wakes += 1;
      return wake();
    };
    const open = hold();
    const broadcast = call((client) => client.command("broadcast", recall));
    await until("the first delivery", () => calls.deliveries === 1);
    const [verdict] = await settled([update("emit", { reference: { workflowId: "emitter", revision: 1, commandId: "e".repeat(70_000), count: 1, digest: "" }, behind: null })]) as
      [{ readonly kind: "deferred"; readonly run: string }];
    assert.deepEqual(verdict, { kind: "deferred", run: run().info.runId });
    run().info.continueAsNewSuggested = true;
    const began = temporal.now;
    open();
    await until("the next Run", () => run().ordinal === 2);
    assert.ok(temporal.now - began <= 15_000, String(temporal.now - began));
    assert.equal(wakes, 1);
    // The next Run knows nothing of the chain's deferred emit, so it takes no later one before the chain offered that.
    const later = { workflowId: "emitter", revision: 2, commandId: "later", count: 1, digest: "" };
    const refused = update("emit", { reference: later, behind: verdict.run }).then(() => null, (error: unknown) => error);
    const [error] = await settled([refused]);
    assert.ok(error instanceof WorkflowUpdateFailedError && error.cause instanceof Error, String(error));
    assert.equal(error.cause.message, "earlier-emits-wait");
    assert.deepEqual(reachedBy((await settled([broadcast]))[0]!), ["delivered", "delivered", "delivered"]);
  });
}

test("a Run that began to end and goes on, since a deployment took the room, keeps its deferred emits and hands them back once", async () => {
  /** A broadcast to receivers of 12,000-byte Workflow IDs, a command behind it, and the Run told to end at its 13th delivery, which is held. */
  const fanning = async (bound: number | null) => {
    const population = await ingress(1, 30, bound, { idLength: 12_000 });
    const { call, until, backlog, hold, calls, run } = population;
    let open = hold();
    const answers = [call((client) => client.command("broadcast", recall))];
    await until("the fan-out", () => backlog() === 1);
    answers.push(call((client) => client.command("publish", wide("behind", 50_000))));
    await until("the queue", () => backlog() === 2);
    for (let delivery = 1; delivery < 13; delivery += 1) {
      await until("the delivery", () => calls.deliveries === delivery);
      const next = hold();
      open();
      open = next;
    }
    await until("the 13th delivery", () => calls.deliveries === 13);
    run().info.continueAsNewSuggested = true;
    return { ...population, answers, open };
  };
  // What an ingress carries at that instant tells the bound that has room for it and not for a deployment more.
  const roomy = await fanning(null);
  roomy.open();
  await roomy.until("the next Run", () => roomy.run().ordinal === 2);
  const { carried } = roomy.run().args as { readonly carried: import("../src/population.ts").IngressState<import("../src/port.ts").Wire> };
  const frame = { population: "P", config, rolloverEvents: null, continuationBytes: 300_000, historyBytes: historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
  // The digits the fence spares, less the one its counts gained since the scan, and half of the two bytes a deployment takes.
  const bound = besideFanOutBytes(frame, carried, widestCounts(emptyIngress, updateBudget.perRun)) + canonicalBytes(carried.current) + countedDigits - 1 + 1;

  const { call, until, settled, standing, hold, run, gate, emitter, update, calls, program, answers, open } = await fanning(bound);
  const first = run();
  const reference = { workflowId: "emitter", revision: 1, commandId: "e".repeat(40_000), count: 1, digest: "" };
  // The chain's side as its Workflow keeps it, which offers whatever is due; bounded, as one that spins would not end.
  let emits: readonly import("../src/population-contract.ts").UnsettledEmit[] = [{ revision: 1, commandId: reference.commandId, held: { instanceId: "emitter", intents: [] }, accepted: false }];
  let offers = noOffers;
  const verdicts: string[] = [];
  const offerDue = async (): Promise<void> => {
    while (dueOffers(emits, offers).length > 0 && verdicts.length < 50) {
      try {
        const verdict = await update("emit", { reference, behind: null }, emitUpdateId(reference, offers.handedBack)) as import("../src/population-contract.ts").EmitVerdict;
        verdicts.push(verdict.kind === "deferred" ? verdict.run : verdict.kind);
        ({ emits, offers } = offered(emits, offers, 1, verdict));
      } catch (error) {
        if (!(error instanceof WorkflowUpdateFailedError || error instanceof ServiceError)) throw error;
        await call(() => new Promise((resolve) => setTimeout(resolve, 1_000)));
      }
    }
  };
  const wakes: string[] = [];
  emitter.wake = (wake) => {
    wakes.push(wake.run);
    offers = handedBack(offers, wake);
    void offerDue();
  };
  emitter.settle = () => { emits = []; };
  void offerDue();
  await until("the deferral", () => verdicts.length === 1);
  assert.deepEqual(verdicts, [first.info.runId]);
  let start = (): void => undefined;
  gate.deployment = new Promise((resolve) => { start = resolve; });
  const before = calls.deployments;
  // One alone: those behind it would go to the next Run, before they are judged.
  const deployed = [call((client) => client.registerDeployment({ deploymentRequestId: "late", label: null, digest: "d", program }))];
  await until("the deployment's start", () => calls.deployments === before + 1);
  const go = hold();
  open();
  await standing();
  assert.equal(calls.deliveries, 13, "the Run began to end");
  start();
  await until("the 14th delivery", () => calls.deliveries === 14);
  await standing();
  assert.equal(run(), first, "the Run goes on");
  assert.deepEqual([verdicts, wakes], [[first.info.runId], []], "the emit waits where it is");
  go();
  assert.equal((await settled(deployed)).length, deployed.length);
  assert.deepEqual((await settled(answers)).length, answers.length);
  await until("the emit's settlement", () => emits.length === 0);
  assert.deepEqual(wakes.filter((woken) => woken === first.info.runId), [first.info.runId]);
  assert.equal(new Set(wakes).size, wakes.length, "no Run hands it back twice");
});

test("a new chain registers beside others while the population's count has room for it", async () => {
  const { settled, until, run, gate, registration, registered, update, chains } = await ingress(2);
  const capacity = populationCapacity as { registrations: number };
  const { registrations } = capacity;
  try {
    // One more than registered: a new chain goes to its shard alone, and so does whatever else waited with it.
    capacity.registrations = 3;
    let open = (): void => undefined;
    gate.shard = new Promise((resolve) => {
      open = resolve;
    });
    const waiting: Promise<unknown>[] = [];
    for (const next of [registration(chains[0]!), registration(chains[1]!), registration(chains[0]!, "new")]) {
      waiting.push(update("register", next));
      await until("the registrations", () => run().running === waiting.length);
    }
    open();
    assert.deepEqual(await settled(waiting), Array.from({ length: 3 }, () => ({ kind: "current" })));
    assert.equal(registered(), 3);
  } finally {
    capacity.registrations = registrations;
  }
});

test("a Timer firing waits for its answer in its Workflow, no Activity running meanwhile", async () => {
  const answer = { commandId: "ingress", ordinal: 1, atMs: 0, resolution: { kind: "noMatch" }, chain: null };
  const asked: unknown[] = [];
  const temporal = new TemporalStandIn({
    workflows: { fireTimerStart },
    activities: {
      fireTimerStart: async () => ({ kind: "pending" }),
      readTimerStart: async ({ reads }: { reads: number }) => {
        asked.push(reads);
        return reads < 2 ? { kind: "pending" } : { kind: "answered", answer };
      },
    } as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"],
  });
  const firing = temporal.begin("fireTimerStart", { workflowId: "ingress", args: [{ population: "P", config, deploymentId: 1, startEvent: "Start", dueMs: 0 }] }, null);
  assert.ok(await temporal.settle(() => firing.status !== "RUNNING"));
  assert.deepEqual([firing.status, firing.closed], ["COMPLETED", { value: answer }]);
  assert.deepEqual(asked, [1, 2]);
});
