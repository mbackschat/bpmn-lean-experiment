/**
 * Hosted witnesses of the capacity table (PC-QUALIFY-10), run in hosted CI only: a real Continue-As-New carrying exactly
 * the most an admission lets it carry and the candidate one byte past it refused before Event History; the rollover at the server's
 * history-size suggestion; one byte pair through an Update validator; one byte
 * pair of effect results returned by a real Activity, whose refusal halts the chain; an effect Activity of an instance
 * whose identity exceeds Temporal's identifier limit; the
 * realistic sixteen-body parallel Multi-Instance journey on durable scheduling with its sixteen effects as concurrent
 * Activities, forced across Runs mid-Multi-Instance; an emitted hand-off the full population ingress defers, delivered
 * once room appears; a Run draining while a hand-off is deferred, which still registers a commit made during the
 * drain and continues as new; a start whose Signal is deferred, whose caller's next population command waits behind it;
 * an ingress continuing as new while a hand-off is deferred, which hands it back for its successor Run to deliver
 * exactly once; under a lowered Event History budget, a broadcast rolling over before its scan and a publication
 * refused uncommitted before it; an ingress that stands, whose Event History stays as it is while Temporal repeats its call, one that stands until a terminated registry shard is back, and one that goes on past an instance its Worker cannot replay; a scan's page that goes on over several attempts, which end themselves or time out; an ingress Run that ends under deployers who never pause; a burst of commands past
 * the server's limit on one execution's unfinished Updates, each answered; large Messages to an instance whose service is silent,
 * which stop at 32 MiB of its Run's history, are refused alike by a Worker that has to rebuild the Run, and pass again once the service is withdrawn; and a population command sent again once the
 * ingress forgot it, answered from its record while Temporal retains that, at the widest and terminated. The memory host finds each exact knob (`memory-host-capacity.test.ts`), since it judges candidates
 * with the Workflow's own measure.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

import { Context } from "@temporalio/activity";
import { WorkflowNotFoundError, defaultPayloadConverter } from "@temporalio/client";
import { MockActivityEnvironment, type TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import {
  PopulationClient, ProcessClient, ResultKind, Scheduling, type HostConfig, type HostSnapshot, type JsonValue, type ProcessHost,
} from "@bpmn-lean/temporal-host/client";
import { canonicalBytes, chainCapacity } from "@bpmn-lean/temporal-host/host";
import { createMemoryProcessHost, type MemoryProcessHost } from "@bpmn-lean/temporal-host/memory-host";
import {
  chainHistories, createCachedLocalEnvironment, fetchRunHistory, replayClosedRuns, type RunHistory,
} from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostWorker, loadWorkflowBundle, workerParts, type EffectResult, type HostWorker } from "@bpmn-lean/temporal-host/worker";

import type { EmitOffer, PopulationActivities } from "../../src/population-contract.ts";
import * as fx from "../fixtures/capacity-journey.ts";
import type { PageName, readPage } from "../fixtures/page-caller.ts";
import { Order, inAWord, orderInstances, orderProgram, orderPublication, reachedBy, reachedTask, recall } from "../fixtures/order-burst.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { wireProgram } from "../fixtures/boundary-sequence.ts";
import { listener } from "../fixtures/closed-receiver.ts";
import { servedBy } from "../fixtures/live-instance.ts";
import { openShards } from "../fixtures/population-requests.ts";
import { flows, service } from "../fixtures/service-tasks.ts";

const { ChainState } = await import(new URL("../../dist/process-port.js", import.meta.url).href) as
  typeof import("../../src/process-port.ts");
const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { NotTakenError } = await import(new URL("../../dist/not-taken.js", import.meta.url).href) as typeof import("../../src/not-taken.ts");
const { PopulationStandsError } = await import(new URL("../../dist/population-gone.js", import.meta.url).href) as typeof import("../../src/population-gone.ts");
const { commandRecordWorkflowId, populationCommandDigest, populationIngressWorkflowId, registryShardWorkflowId } =
  await import(new URL("../../dist/population-address.js", import.meta.url).href) as typeof import("../../src/population-address.ts");
const { readCommandRecord } = await import(new URL("../../dist/population-client.js", import.meta.url).href) as
  typeof import("../../src/population-client.ts");
const { commandRecordWorkflowType } = await import(new URL("../../dist/population-contract.js", import.meta.url).href) as
  typeof import("../../src/population-contract.ts");
const { receiverUnansweredCode, silenceLimit } = await import(new URL("../../dist/population-silent.js", import.meta.url).href) as
  typeof import("../../src/population-silent.ts");
const { emptyIngress } = await import(new URL("../../dist/population.js", import.meta.url).href) as typeof import("../../src/population.ts");
const { answerReserve, restingIngressBytes } = await import(new URL("../../dist/population-carry.js", import.meta.url).href) as
  typeof import("../../src/population-carry.ts");

const { haltReserveBytes } = await import(new URL("../../dist/chain-candidate.js", import.meta.url).href) as
  typeof import("../../src/chain-candidate.ts");
const { inputUpdateId } = await import(new URL("../../dist/population-address.js", import.meta.url).href) as
  typeof import("../../src/population-address.ts");
const { holdReserveBytes } = await import(new URL("../../dist/held-steps.js", import.meta.url).href) as
  typeof import("../../src/held-steps.ts");
const { inputLedgerReserveBytes } = await import(new URL("../../dist/input-ledger.js", import.meta.url).href) as
  typeof import("../../src/input-ledger.ts");

const { canonicalJson } = await import(new URL("../../dist/canonical-json.js", import.meta.url).href) as typeof import("../../src/canonical-json.ts");
const { createPopulationActivities, pageContinues } = await import(new URL("../../dist/population-activities.js", import.meta.url).href) as
  typeof import("../../src/population-activities.ts");
const { registryCapacity, registryShardOf } = await import(new URL("../../dist/population-registry.js", import.meta.url).href) as
  typeof import("../../src/population-registry.ts");

const projectRoot = new URL("../../../../", import.meta.url);
const taskQueue = "bpmn-lean-temporal-host-capacity-test";
const deadlineMs = 60_000;

const external = (historyEventBudget: number | null): HostConfig =>
  ({ scheduling: Scheduling.External, historyEventBudget });
const durable = (historyEventBudget: number | null): HostConfig =>
  ({ scheduling: Scheduling.Durable, historyEventBudget });

/** The one handler the models of this file name (`fixtures/capacity-journey.ts`, `service`). */
const probe = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };

let environment: TestWorkflowEnvironment;
let worker: HostWorker;
let running: Promise<void>;
let client: ProcessClient;
const workflowId = (label: string): string => `temporal-host-capacity-${label}-${randomUUID()}`;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-temporal-host-capacity-test",
    downloadDirectory: fileURLToPath(new URL(".cache/temporal-cli/", projectRoot)),
    // The server removes a closed Workflow, here a command's record, only once it stored that it handled the close. By default it
    // stores that every 30 s with a jitter of 0.15 and looks again after up to 22.8 s, so a removal takes up to 57.3 s (Server
    // 1.31.2, `transfer_queue_task_executor_base.go:253-259`, `common/util.go:80-82`). Nothing else here depends on the interval.
    serverArguments: ["--dynamic-config-value", 'history.transferProcessorUpdateAckInterval="1s"'],
  });
  worker = await createHostWorker({
    connection: environment.nativeConnection,
    taskQueue,
    scriptTimeoutMs: 1_000,
    // *Send* answers with a result `extra` bytes past the effect-result bound; *Validate* answers each body with its
    // business-sized validation record.
    effects: [{
      ...probe,
      handler: async (request) => {
        const extra = request.arguments.find((binding) => binding.name === "extra")?.value as { value: number } | undefined;
        if (request.occurrence.elementId === "Send" && extra !== undefined) return fx.effectOutcomeAtBound(extra.value) as EffectResult;
        return { kind: EffectResultKind.Success, outputs: [{ name: "result", value: fx.validationRecord(request.occurrence.activation) }] };
      },
    }],
  });
  running = worker.run();
  client = new ProcessClient(environment.client, taskQueue);
});

after(async () => {
  worker.shutdown();
  await running;
  await environment.teardown();
});

async function until<T>(label: string, read: () => Promise<T>, done: (value: T) => boolean): Promise<T> {
  const stop = Date.now() + deadlineMs;
  for (;;) {
    const value = await read();
    if (done(value)) return value;
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(deadlineMs)} ms`);
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
}

/** The canonical bytes of the argument a Run continued as new with. */
function carriedBytes(history: RunHistory | undefined): number {
  const payload = history?.events?.at(-1)?.workflowExecutionContinuedAsNewEventAttributes?.input?.payloads?.[0];
  assert.ok(payload != null, "the Run continued as new");
  return canonicalBytes(defaultPayloadConverter.fromPayload(payload));
}

async function committed(id: string, stimuli: readonly JsonValue[]): Promise<void> {
  for (const stimulus of stimuli) {
    const kind = (stimulus as { readonly kind: string }).kind;
    const result = kind === "effectResult" ? await client.effectResult(id, stimulus) : await client.command(id, stimulus);
    assert.equal(result.outcome, "committed", JSON.stringify(result));
  }
}

test("continuation: a Run continues as new carrying exactly 448 KiB less the room kept for its input ledger, its held steps and a halt, and the candidate one byte more is refused", async () => {
  const { program, inputs, last } = await fx.continuationCase();
  // A one-Event budget rolls the chain over after every commit, so the fitting candidate is carried at once. The
  // configuration travels in the carried argument, so the memory host measures under the same one.
  const config = external(1);
  const memory = async (knob: number) => {
    const host = createMemoryProcessHost({ taskQueue: "measure" });
    await host.start({ workflowId: "W", program, config, start: inputs[0]! });
    for (const stimulus of inputs.slice(1)) await host.command("W", stimulus);
    return (await host.command("W", last(knob))).outcome === "committed";
  };
  const knob = await fx.continuationKnob(memory);
  const fits = workflowId("continuation-fits");
  assert.equal((await client.start({ workflowId: fits, program, config, start: inputs[0]! })).outcome, "committed");
  await committed(fits, [...inputs.slice(1), last(knob)]);
  // Each input commits in a Run of its own, so the exact fit commits in the sixth Run and the seventh holds the effect
  // *Send* open with the carried state: on external scheduling it waits for the caller's effect result.
  const chain = await until("the Run after the exact fit", () => chainHistories(environment.client, fits), (runs) => runs.length >= inputs.length + 2);
  assert.equal(chain.length, inputs.length + 2);
  // The inputs were sent without the name the engine API gives them, so the ledger is empty.
  const holdFrame = holdReserveBytes(0) - canonicalBytes({ issued: 0, keys: "00000000", open: [], line: [] });
  assert.equal(carriedBytes(chain[1]), chainCapacity.continuationBytes - inputLedgerReserveBytes - haltReserveBytes - holdFrame);
  await replayClosedRuns(fits, chain.slice(1));
  assert.ok((await client.hostView(fits)).view?.openWaits.some((wait) => wait.id.elementId === "Send"));

  const over = workflowId("continuation-over");
  await client.start({ workflowId: over, program, config, start: inputs[0]! });
  await committed(over, inputs.slice(1));
  const head = (await client.hostView(over)).revision;
  assert.deepEqual(await client.command(over, last(knob + 1)), { outcome: "rejected", code: "host.capacity.continuation", revision: null });
  assert.equal((await client.hostView(over)).revision, head, "nothing published");
});

/** `temporal.api.enums.v1.SuggestContinueAsNewReason.SUGGEST_CONTINUE_AS_NEW_REASON_HISTORY_SIZE_TOO_LARGE`. */
const historySizeTooLarge = 1;

test("Event History bytes: a Run continues as new in the first Workflow Task the server suggests it for history size", async () => {
  const program = await fx.cibProgram(fx.armingModel("timer"));
  const id = workflowId("history-bytes");
  await client.start({ workflowId: id, program, config: external(null), start: { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [] } });
  const handle = environment.client.workflow.getHandle(id);
  const firstRun = (await handle.describe()).runId;
  // Each completion overwrites four 15,000-character variables: history grows by about 62 KB an input, while the
  // state, the retained publication (about 2 KB a batch) and the Event count stay far below their triggers.
  for (let activation = 1; activation <= 200 && (await handle.describe()).runId === firstRun; activation += 1) {
    await committed(id, [fx.completeTask(`arm-${String(activation)}`, "Arm", activation, fx.sizingVariables(["blob"], 15_000)
      .concat(fx.sizingVariables(["blob2"], 15_000), fx.sizingVariables(["blob3"], 15_000), fx.sizingVariables(["blob4"], 15_000)))]);
  }
  const events = (await fetchRunHistory(environment.client, id, firstRun)).events;
  assert.ok(events.at(-1)?.workflowExecutionContinuedAsNewEventAttributes != null, "the first Run continued as new");
  const tasks = events.map((event) => event.workflowTaskStartedEventAttributes).filter((task) => task != null);
  const suggested = tasks.findIndex((task) => task.suggestContinueAsNew === true);
  assert.equal(suggested, tasks.length - 1, "the Run continued as new in the first Workflow Task the server suggested it");
  assert.deepEqual([...tasks[suggested]?.suggestContinueAsNewReasons ?? []], [historySizeTooLarge], "suggested for its history size");
  // Temporal Server 1.31.2 suggests it at 4 MiB by default (`limit.historySize.suggestContinueAsNew`), before the table's
  // own trigger.
  assert.ok(Number(tasks[suggested]?.historySizeBytes) < chainCapacity.historyBytes,
    `suggested below 8 MiB (${String(tasks[suggested]?.historySizeBytes)})`);
});

test("effect result on durable scheduling: an Activity's result of exactly 64 KiB commits, one byte more holds its step", async () => {
  const program = await fx.cibProgram(fx.sizingModel(1, ["extra"], 0));
  const run = async (extra: number) => {
    const id = workflowId(`effect-result-${String(extra)}`);
    await client.start({ workflowId: id, program, config: durable(null),
      start: { kind: "start", commandId: "s", instanceId: fx.instanceId, variables: [{ name: "extra", value: fx.int(extra) }] } });
    await committed(id, [fx.completeTask("fill-1", "Fill1", 1)]);
    return id;
  };
  const fits = await run(0);
  await until("the fitting result's commit", () => client.hostView(fits),
    (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Final") === true);
  const over = await run(1);
  const { holds, halt } = await until("the hold", () => client.hostView(over), (snapshot) => snapshot.holds.length > 0);
  assert.deepEqual([holds.map(({ number, reason, received }) => [number, reason, received]), halt], [[[1, "answerTooLarge", "answer"]], null]);
  assert.ok((await client.hostView(over)).view?.openWaits.every((wait) => wait.id.elementId !== "Final"), "the result was never applied");
});

test("an effect of an instance whose identity exceeds Temporal's identifier limit runs as its Activity and commits its result", async () => {
  const program = await fx.cibProgram(fx.sizingModel(1, ["extra"], 0));
  const id = workflowId("effect-long-identity");
  // 2,000 characters: the effect's key embeds them, past the server's default `limit.maxIDLength` of 1,000.
  const instanceId = `I${"i".repeat(1_999)}`;
  await client.start({ workflowId: id, program, config: durable(null),
    start: { kind: "start", commandId: "s", instanceId, variables: [{ name: "extra", value: fx.int(0) }] } });
  await committed(id, [{ kind: "command", commandId: "fill-1", occurrence: { processInstanceId: instanceId, elementId: "Fill1", activation: 1 },
    action: { kind: "completeUserTask", values: [] } }]);
  await until("the effect's commit", () => client.hostView(id),
    (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Final") === true);
});

test("one byte pair through the Update validator: a state of exactly 256 KiB commits, one byte more never enters history", async () => {
  const program = await fx.scenarioProgram(fx.parallelModel);
  const journey = (knob: number) => fx.realisticJourney(fx.padVariables("pad", knob, 4));
  const memoryState = async (knob: number) => {
    const host = createMemoryProcessHost({ taskQueue: "measure" });
    const phases = journey(knob);
    await host.start({ workflowId: "W", program, config: external(null), start: phases.start });
    for (const stimulus of [...phases.commercial, ...phases.compliance]) {
      assert.equal((await host.command("W", stimulus)).outcome, "committed", `knob ${String(knob)}`);
    }
    return canonicalBytes(await host.state("W"));
  };
  const knob = await fx.exactly(chainCapacity.stateBytes, memoryState, 0);
  for (const [label, padding, outcome] of [["fits", knob, "committed"], ["over", knob + 1, "rejected"]] as const) {
    const id = workflowId(`state-${label}`);
    const phases = journey(padding);
    await client.start({ workflowId: id, program, config: external(null), start: phases.start });
    await committed(id, [...phases.commercial, ...phases.compliance.slice(0, 15)]);
    const head = (await client.hostView(id)).revision;
    const result = await client.command(id, phases.compliance[15]!);
    assert.equal(result.outcome, outcome);
    if (outcome === "rejected") {
      // A validator's refusal: the Update is never accepted, so no Event records it.
      assert.equal(result.code, "host.capacity.state");
      assert.equal((await client.hostView(id)).revision, head);
    }
  }
});

test("the realistic sixteen-body parallel journey runs on durable scheduling across Runs, its sixteen effects as Activities", async () => {
  const program = await fx.scenarioProgram(fx.parallelModel);
  const journey = fx.realisticJourney();
  const id = workflowId("journey");
  // A 40-Event budget rolls the chain over several times between the Commercial completions and the effects.
  assert.equal((await client.start({ workflowId: id, program, config: durable(40), start: journey.start })).outcome, "committed");
  await committed(id, [...journey.commercial, ...journey.compliance]);
  await until("every body validated", () => client.hostView(id), (snapshot) =>
    snapshot.view?.openWaits.some((wait) => wait.id.elementId === "UserTask_Publish") ?? false);
  await committed(id, [journey.publish]);
  const result = await client.result(id);
  assert.equal(result.kind === ResultKind.Ended ? result.status : result.kind, "completed");
  const chain = await chainHistories(environment.client, id);
  await replayClosedRuns(id, chain);
  assert.ok(chain.length > 2, "the journey crossed Runs mid-Multi-Instance");
});

/**
 * `handoffGap` bytes below the lowest continuation bound at which the witness's hand-off (`handOff`) is accepted, as the
 * memory host measures it under the same population and Workflow IDs: the ingress's bound is lowered for the test
 * (`PopulationIngressArgs.continuationBytes`), since nothing it holds at rest fills it.
 */
async function handoffBound(population: string, config: HostConfig, chains: fx.HandoffChains, emitter: "emitter" | "watcher" | "thrower",
  handOff: (memory: MemoryProcessHost) => Promise<unknown>, receiver: "receiver" | "collector" = "receiver"): Promise<number> {
  return await fx.handoffBound(async (bound) => {
    const memory = createMemoryProcessHost({ taskQueue: "measure", now: Date.now, populationContinuationBytes: bound });
    const held = memory.createPopulation(population, config);
    if (!await fx.handoffPopulation(memory, held, config, chains, emitter, receiver)) return false;
    await handOff(memory);
    return await held.backlog() === 0;
  }) - fx.handoffGap;
}

test("hand-off: an emit the full population ingress defers waits outside its queue and is delivered once a new version of a deployment frees room", async () => {
  const population = `capacity-handoff-${randomUUID()}`;
  const config = external(null);
  const chains = { emitter: workflowId("handoff-emitter"), receiver: workflowId("handoff-receiver") };
  const bound = await handoffBound(population, config, chains, "emitter",
    (memory) => memory.command(chains.emitter, fx.emitterCompletion(1, 20_000)));
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { continuationBytes: bound });
  assert.ok(await fx.handoffPopulation(client, ingress, config, chains));
  // The completion's Update answers once the ingress answered its hand-off, deferred: no Update waits for room.
  assert.equal((await within("the completion", client.command(chains.emitter, fx.emitterCompletion(1, 20_000)))).outcome, "committed");
  assert.equal(await ingress.backlog(), 1, "the deferred hand-off waits, counted in the backlog");
  assert.ok((await client.hostView(chains.receiver)).view?.openWaits.some((wait) => wait.id.elementId === "Catch"));
  await fx.freeHandoffRoom(ingress);
  await until("the receiver's Signal", () => client.hostView(chains.receiver),
    (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Hold") ?? false);
});

/** `answer` once it settles within the deadline; a hang fails the test instead of holding it open. */
async function within<T>(label: string, answer: Promise<T>): Promise<T> {
  let timer: NodeJS.Timeout | undefined;
  const late = new Promise<never>((_, reject) => {
    timer = setTimeout(() => reject(new Error(`${label} not answered within ${String(deadlineMs)} ms`)), deadlineMs);
  });
  try {
    return await Promise.race([answer, late]);
  } finally {
    clearTimeout(timer);
  }
}

// #140 and the cold audit's R1: a draining Run waited only for its handlers, so a commit made during the drain, whose
// Update waits for a registration only the main loop performs, never answered, and the Run never ended.
test("drain: a Run draining while a hand-off is deferred registers a commit made meanwhile, answers both Updates and continues as new", async () => {
  const population = `capacity-drain-${randomUUID()}`;
  // An event budget of one makes every committed input due for Continue-As-New, so the completion's Run drains at once.
  const config = external(1);
  const chains = { emitter: workflowId("drain-watcher"), receiver: workflowId("drain-receiver") };
  const bound = await handoffBound(population, config, chains, "watcher",
    (memory) => memory.command(chains.emitter, fx.emitterCompletion(1, 20_000)));
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { continuationBytes: bound });
  assert.ok(await fx.handoffPopulation(client, ingress, config, chains, "watcher"));
  const completing = client.command(chains.emitter, fx.emitterCompletion(1, 20_000));
  await until("the completion's commit", () => client.hostView(chains.emitter),
    (snapshot) => snapshot.view !== null && snapshot.view.openWaits.every((wait) => wait.id.elementId !== "Task"));
  // Closing the watcher's Message wait changes its registered addresses and throws no Signal.
  const watching = client.deliver(chains.emitter, fx.watchDelivery);
  await until("the delivery's commit", () => client.hostView(chains.emitter),
    (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Watched") ?? false);
  await fx.freeHandoffRoom(ingress);
  assert.equal((await within("the completion", completing)).outcome, "committed");
  assert.equal((await within("the Message delivery", watching)).outcome, "committed");
  await until("the receiver's Signal", () => client.hostView(chains.receiver),
    (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Hold") ?? false);
  await until("the emitter's Continue-As-New after both commits", () => chainHistories(environment.client, chains.emitter),
    (runs) => runs.length >= 3);
});

// A start's own Signals hold the same barrier as an input's: its verdict answers only once the ingress answered them, so
// the caller's next population command waits behind the deferred hand-off instead of overtaking it.
test("start barrier: a start whose Signal the full ingress defers answers after the deferral, and the caller's next command waits behind it", async () => {
  const population = `capacity-start-barrier-${randomUUID()}`;
  const config = external(null);
  const chains = { emitter: workflowId("barrier-thrower"), receiver: workflowId("barrier-receiver") };
  const programs = await fx.handoffPrograms();
  const late = workflowId("barrier-late-thrower");
  const lateStart = (host: ProcessHost, deploymentId: number) => host.start({ workflowId: late, program: programs.thrower, config,
    population: { population, deploymentId },
    start: { kind: "start", commandId: `start-${"x".repeat(20_000)}`, instanceId: "Thrower_2", variables: [] } });
  // The emitter's deployment is the population's first.
  const bound = await handoffBound(population, config, chains, "thrower", (memory) => lateStart(memory, 1));
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { continuationBytes: bound });
  assert.ok(await fx.handoffPopulation(client, ingress, config, chains, "thrower"));
  // The same request answers its recorded deployment again and takes no room.
  const deployed = await ingress.registerDeployment({ deploymentRequestId: "emitter", label: null, digest: "emitter", program: programs.thrower });
  assert.ok("deploymentId" in deployed);
  assert.equal(deployed.deploymentId, 1);
  const started = await within("the late start", lateStart(client, deployed.deploymentId));
  assert.equal(started.outcome, "committed");
  const behind = () => ingress.command("broadcast",
    { kind: "broadcast", commandId: "after-start", address: { kind: "named", name: "go" }, variables: [] } as never);
  await assert.rejects(behind(),
    (error: unknown) => error instanceof NotTakenError && error.code === "host.population.handOffsWaiting",
    "the caller's next command waits behind the start's Signal");
  await fx.freeHandoffRoom(ingress);
  await until("the start's hand-off settled", () => ingress.backlog(), (backlog) => backlog === 0);
  // Temporal keeps the outcome of an accepted Update under its ID, so a refusal after acceptance would answer this too.
  const repeated = await within("the same command again", behind());
  assert.ok("resolution" in repeated, JSON.stringify(repeated));
});

// The ingress accepts a hand-off by reference and reads its Signals from the chain (`ended-debt.test.ts` decides the orders).
test("ended debt: an instance that ends while its hand-off is deferred continues as new, is closed to its callers, and closes once its Signal was delivered", async () => {
  const population = `capacity-ended-debt-${randomUUID()}`;
  const config = external(1);
  const chains = { emitter: workflowId("ended-thrower"), receiver: workflowId("ended-collector") };
  const programs = await fx.handoffPrograms();
  const ending = workflowId("ended-late-thrower");
  const lateStart = (host: ProcessHost, deploymentId: number) => host.start({ workflowId: ending, program: programs.thrower, config,
    population: { population, deploymentId },
    start: { kind: "start", commandId: `start-${"x".repeat(20_000)}`, instanceId: "Thrower_2", variables: [] } });
  const bound = await handoffBound(population, config, chains, "thrower", (memory) => lateStart(memory, 1), "collector");
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { continuationBytes: bound });
  assert.ok(await fx.handoffPopulation(client, ingress, config, chains, "thrower", "collector"));
  assert.equal((await within("the late start", lateStart(client, 1))).outcome, "committed");
  const completing = (commandId: string): JsonValue => ({ kind: "command", commandId,
    occurrence: { processInstanceId: "Thrower_2", elementId: "Held", activation: 1 }, action: { kind: "completeUserTask", values: [] } });
  const first = completing("end");
  const ended = await within("the completion", client.command(ending, first, inputUpdateId("command", first)));
  assert.equal(ended.outcome, "committed", JSON.stringify(ended));
  // The completion's Run is due at once, so a later Run of the ended instance answers from here on.
  await until("the ended instance's next Run", () => chainHistories(environment.client, ending), (runs) => runs.length >= 3);
  const snapshot = await client.hostView(ending);
  assert.deepEqual([snapshot.view?.status, snapshot.halt, snapshot.owed?.signals], ["completed", null, 1]);
  assert.equal((await client.describe(ending))?.chain, ChainState.Running, "its Workflow keeps the payload");
  assert.deepEqual(await client.command(ending, completing("late")), { outcome: "rejected", code: "workflow-closed", revision: null });
  assert.deepEqual(await within("the completion again", client.command(ending, first, inputUpdateId("command", first))), ended);
  const caught = async () => (await client.hostView(chains.receiver)).view?.openWaits.map((wait) => [wait.id.elementId, wait.id.activation]);
  assert.deepEqual(await caught(), [["Catch", 2]], "the collector caught the first instance's Signal alone");
  await fx.freeHandoffRoom(ingress);
  const result = await within("the chain's end", client.result(ending));
  assert.deepEqual(result, { kind: ResultKind.Ended, status: "completed", revision: ended.revision });
  assert.equal((await client.hostView(ending)).owed, null);
  // The settlement follows the delivery, so the ended instance's Signal is there once its Workflow closed.
  assert.deepEqual(await caught(), [["Catch", 3]], "the ended instance's Signal reached the collector, once");
  const delivered = scheduled(await chainHistories(environment.client, populationIngressWorkflowId(population)), "deliverInOrder");
  assert.deepEqual(delivered.map((request) => [request.workflowId, [chains.emitter, ending].find((thrower) => request.deliveryId.includes(`"${thrower}"`))]),
    [[chains.receiver, chains.emitter], [chains.receiver, ending]], "a delivery's identifier names the chain that threw");
  await replayClosedRuns(ending, (await chainHistories(environment.client, ending)).slice(1));
});

// Another Update accepted by a Run that is ending keeps it open, so callers who never pause would keep it from ending.
test("the ingress's Runs end though three deployers register without a pause, and every request is answered", async () => {
  const population = `capacity-deployers-${randomUUID()}`;
  const config = durable(null);
  const rolloverEvents = 100;
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { rolloverEvents });
  const program = await orderProgram(Order.GoesOn);
  assert.ok("deploymentId" in await ingress.registerDeployment({ deploymentRequestId: `${population}:first`, label: null, digest: "d", program }));
  // A forced rollover waits for the Run's first action.
  assert.equal(inAWord(await ingress.command("publish", orderPublication(0))), "noMatch");
  const id = populationIngressWorkflowId(population);
  let stop = false;
  const deployers = Array.from({ length: 3 }, async (_, deployer) => {
    let deployed = 0;
    for (; !stop; deployed += 1) {
      const answer = await ingress.registerDeployment({ deploymentRequestId: `${population}:${String(deployer)}:${String(deployed)}`, label: null, digest: "d", program });
      assert.ok("deploymentId" in answer, JSON.stringify(answer));
    }
    return deployed;
  });
  try {
    await until("the ingress's next Run", () => chainHistories(environment.client, id), (runs) => runs.length >= 2);
  } finally {
    stop = true;
    const deployed = await Promise.allSettled(deployers);
    assert.ok(deployed.every((each) => each.status === "fulfilled" && each.value > 0), JSON.stringify(deployed));
    await environment.client.workflow.getHandle(id).terminate("the deployers are done").catch(() => undefined);
  }
});

/**
 * The request of every Activity named `name` that the Runs scheduled, oldest Run first: one per ingress action, however
 * many attempts its transport took.
 */
function scheduled<N extends keyof PopulationActivities>(runs: readonly RunHistory[], name: N): Parameters<PopulationActivities[N]>[0][] {
  return [...runs].reverse().flatMap((history) => history.events).flatMap((event) => {
    const attributes = event.activityTaskScheduledEventAttributes;
    const payload = attributes?.input?.payloads?.[0];
    return attributes?.activityType?.name === name && payload != null
      ? [defaultPayloadConverter.fromPayload<Parameters<PopulationActivities[N]>[0]>(payload)] : [];
  });
}

/**
 * The Runs that deferred each emit, by command identifier, oldest first, as the ingress's emit Updates answered them: a
 * deferral names the Run that holds it (`populationEmitUpdate`, named "emit").
 */
function deferrals(runs: readonly RunHistory[]): ReadonlyMap<string, readonly string[]> {
  const found = new Map<string, string[]>();
  for (const history of [...runs].reverse()) {
    const offered = new Map(history.events.flatMap((event) => {
      const request = event.workflowExecutionUpdateAcceptedEventAttributes?.acceptedRequest;
      const payload = request?.input?.args?.payloads?.[0];
      return request?.input?.name === "emit" && payload != null && event.eventId != null
        ? [[String(event.eventId), defaultPayloadConverter.fromPayload<EmitOffer>(payload).reference.commandId] as const] : [];
    }));
    for (const event of history.events) {
      const completed = event.workflowExecutionUpdateCompletedEventAttributes;
      const commandId = offered.get(String(completed?.acceptedEventId));
      const payload = completed?.outcome?.success?.payloads?.[0];
      if (commandId === undefined || payload == null) continue;
      const verdict = defaultPayloadConverter.fromPayload<{ readonly kind: string; readonly run?: string }>(payload);
      if (verdict.kind === "deferred" && verdict.run !== undefined) found.set(commandId, [...found.get(commandId) ?? [], verdict.run]);
    }
  }
  return found;
}

// A lost hand-back is a lost Signal and a repeated one a repeated Signal, and only a real Continue-As-New of the ingress
// hands a deferred emit back (`handBack` in `population-ingress.ts`); `emit-offers.test.ts` covers the chain's side only.
test("hand-back: an ingress continuing as new while a hand-off is deferred hands it back, and its successor Runs deliver it exactly once", async () => {
  const population = `capacity-hand-back-${randomUUID()}`;
  const config = external(null);
  const chains = { emitter: workflowId("hand-back-emitter"), receiver: workflowId("hand-back-collector") };
  const bound = await handoffBound(population, config, chains, "emitter",
    (memory) => memory.command(chains.emitter, fx.emitterCompletion(1, 20_000)), "collector");
  // A rollover override of one Event makes every Run of the ingress continue as new right after its first action, and
  // never before it. The setup's Timer start firings act, each reading its deployment and the key shards, so the setup
  // spans several Runs; both deferrals take no action, so the Run that defers both rolls over after the first hand-off's
  // first action, while the second still waits.
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { rolloverEvents: 1, continuationBytes: bound });
  assert.ok(await fx.handoffPopulation(client, ingress, config, chains, "emitter", "collector"));
  const completions = [fx.emitterCompletion(1, 20_000), fx.emitterCompletion(2, 20_000)];
  const answers: Awaited<ReturnType<typeof client.command>>[] = [];
  for (const completion of completions) answers.push(await within("a completion", client.command(chains.emitter, completion)));
  assert.deepEqual(answers.map(({ outcome }) => outcome), ["committed", "committed"]);
  assert.equal(await ingress.backlog(), 2, "the full ingress deferred both hand-offs");
  // The freeable deployments' new versions free room for one 20 KB hand-off, not two: the second waits until the first
  // settles.
  await fx.freeHandoffRoom(ingress);
  const caught = (snapshot: HostSnapshot) => snapshot.view?.openWaits.map((wait) => [wait.id.elementId, wait.id.activation]);
  await until("both Signals at the collector", () => client.hostView(chains.receiver),
    (snapshot) => caught(snapshot)?.some(([elementId, activation]) => elementId === "Catch" && activation === 3) ?? false);
  // A delivered hand-off stays in the backlog until it settles, so an empty backlog follows both settlements.
  await until("the ingress drained", () => ingress.backlog(), (backlog) => backlog === 0);
  assert.deepEqual(caught(await client.hostView(chains.receiver)), [["Catch", 3]], "the collector caught exactly two Signals");
  const [first, second] = completions.map((completion) => (completion as { readonly commandId: string }).commandId);
  const runs = await chainHistories(environment.client, populationIngressWorkflowId(population));
  assert.ok(runs.length >= 2, `the ingress continued as new (${String(runs.length)} Runs)`);
  assert.deepEqual(scheduled(runs, "deliverInOrder").map((request) => request.workflowId), [chains.receiver, chains.receiver],
    "each hand-off reached the collector once");
  assert.deepEqual(scheduled(runs, "settlePopulationEmit").map((request) => request.revision), answers.map(({ revision }) => revision),
    "each hand-off settled once, in arrival order");
  // Each Run's start names the Run it continued, so these are the closed Runs, newest first. The second hand-off left the
  // ingress with its hand-back, so only the emitter's offer to a later Run brought it to the collector.
  const closed = runs.slice(0, -1).map((history) => history.events[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId);
  const handBacks = scheduled(runs, "wakePopulationEmit");
  const deferred = deferrals(runs);
  const holder = deferred.get(second!)?.[0];
  assert.ok(holder !== undefined && deferred.get(first!)?.[0] === holder, "one Run deferred both hand-offs");
  assert.ok(closed.includes(holder), "the Run that deferred both continued as new");
  assert.equal(handBacks[0]?.wake.run, holder, "the Run that deferred both handed one back as it continued as new");
  assert.deepEqual(handBacks.map(({ workflowId, wake }) => [workflowId, wake.revisions]), handBacks.map(() => [chains.emitter, [answers[1]!.revision]]),
    "only the hand-off still deferred was handed back, to its emitter");
  assert.ok(handBacks.every(({ wake }) => closed.includes(wake.run)), "only a Run that continued as new hands back");
  assert.equal(new Set(handBacks.map(({ wake }) => wake.run)).size, handBacks.length, "no Run hands one back twice");
  await replayClosedRuns(populationIngressWorkflowId(population), runs.slice(1));
});

/** The ingress's lowered Event History budgets: one below a capped scan's widest answer, one below what a single page may write and above a deployment. */
const roomyHistory = 4 * 1_048_576;
const crampedHistory = 1_048_576;

/** A population whose ingress budgets `historyBytes`, with `program` deployed and one chain of it started as `instanceId`. */
async function budgetedPopulation(label: string, historyBytes: number, program: JsonValue, instanceId: string) {
  const population = `capacity-history-${label}-${randomUUID()}`;
  const config = external(null);
  const ingress = await createdPopulation(environment.client, taskQueue, population, config, { historyBytes });
  const deployed = await ingress.registerDeployment({ deploymentRequestId: label, label: null, digest: label, program });
  assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
  const chain = workflowId(`history-${label}`);
  const started = await client.start({ workflowId: chain, program, config, population: { population, deploymentId: deployed.deploymentId },
    start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  assert.equal(started.outcome, "committed");
  return { population, ingress, chain };
}

// CIB-LIM-0158: below a capped scan's widest answer, a Run that acted always has less room than a scan needs. The look for
// a broadcast's record is an action already, so each broadcast rolls over before its scan, and the fresh Run reads every
// page it fits.
test("history budget: a broadcast rolls over before its scan once its Run acted and has less room than a capped scan's widest answer", async () => {
  const programs = await fx.handoffPrograms();
  const { population, ingress, chain } = await budgetedPopulation("rollover", roomyHistory, programs.collector, "Collector_1");
  for (const commandId of ["first", "second"]) {
    const answer = await within(commandId, ingress.command("broadcast", { kind: "broadcast", commandId, address: { name: "go" }, variables: [] }));
    assert.ok(!("refused" in answer), JSON.stringify(answer));
    assert.equal((answer.resolution as { readonly kind: string }).kind, "fanOut", JSON.stringify(answer));
  }
  await until("both Signals at the collector", () => client.hostView(chain),
    (snapshot) => snapshot.view?.openWaits.some((wait) => wait.id.elementId === "Catch" && wait.id.activation === 3) ?? false);
  const id = populationIngressWorkflowId(population);
  const runs = await chainHistories(environment.client, id);
  const scans = runs.map((run) => scheduled([run], "askReceivers").length);
  assert.equal(scans.at(-1), 0, "the first Run, which looked for the first broadcast's record, scanned for none");
  assert.deepEqual(scans.filter((count) => count > 0), [1, 1], "each broadcast scanned once, in a fresh Run of its own");
  await replayClosedRuns(id, runs.slice(1));
});

// CIB-LIM-0158: below one page, no Run of the ingress holds the publication's scan, so it is refused at the scan action,
// before any receiver, and its receiver still waits.
test("history budget: a publication whose scan no Run of the budget holds is refused uncommitted, its receiver still waiting", async () => {
  const programs = await fx.handoffPrograms();
  const { population, ingress, chain } = await budgetedPopulation("publication", crampedHistory, programs.watcher, fx.instanceId);
  const answer = await within("the publication", ingress.command("publish", { kind: "publish", commandId: "watch", address: { name: "watch" },
    variables: [], criteria: [], mode: "executionsOnly" }));
  assert.ok(!("refused" in answer), JSON.stringify(answer));
  assert.deepEqual(answer.resolution, { kind: "rejected", code: "host.population.historyBudget" });
  assert.ok((await client.hostView(chain)).view?.openWaits.some((wait) => wait.id.elementId === "Watch"), "the Message wait still waits");
  const runs = await chainHistories(environment.client, populationIngressWorkflowId(population));
  assert.deepEqual([scheduled(runs, "askReceivers").length, scheduled(runs, "deliverInOrder").length], [0, 0], "no page read, nothing delivered");
});

/** An attempt at a page: when it began, the place it found, and the registry shards it asked. */
interface PageAttempt {
  readonly begun: number;
  readonly found: { readonly at: { readonly shard: number; readonly after?: string | null } | null } | undefined;
  readonly shards: string[];
}

/**
 * A population of collectors, and a Worker of its own whose page Activities run on the clock `clock` and whose lookups each
 * wait for `wait`. `read` reads the page the ingress asked for last, `whole` the same page in one attempt.
 */
async function slowPages(clock: () => number, wait: (name: PageName, attempt: number, asked: number) => Promise<unknown>) {
  const collectors = 12;
  const programs = await fx.handoffPrograms();
  const population = `capacity-pages-${randomUUID()}`;
  const config = external(null);
  const ingress = await createdPopulation(environment.client, taskQueue, population, config);
  const start = async (label: "collector" | "emitter", deploymentId: number, instanceId: string) => {
    const chain = workflowId(`pages-${instanceId}`);
    const started = await client.start({ workflowId: chain, program: programs[label], config, population: { population, deploymentId },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } });
    assert.equal(started.outcome, "committed");
    return chain;
  };
  const deploy = async (label: "collector" | "emitter") => {
    const deployed = await ingress.registerDeployment({ deploymentRequestId: label, label: null, digest: label, program: programs[label] });
    return "deploymentId" in deployed ? deployed.deploymentId : assert.fail(JSON.stringify(deployed));
  };
  const collector = await deploy("collector");
  const chains = await Promise.all(Array.from({ length: collectors }, (_, index) => start("collector", collector, `Collector_${String(index)}`)));
  // The identity `fx.completeTask` names.
  const emitter = await start("emitter", await deploy("emitter"), fx.instanceId);
  // A broadcast and a thrown Signal make the ingress ask for a page of either kind, and every collector waits again after each.
  assert.ok(!("refused" in await within("the broadcast", ingress.command("broadcast", { kind: "broadcast", commandId: "go", address: { name: "go" }, variables: [] }))));
  await committed(emitter, [fx.completeTask("throw", "Task", 1)]);
  await until("both Signals at every collector", () => Promise.all(chains.map((chain) => client.hostView(chain))), (snapshots) => snapshots.every((snapshot) =>
    snapshot.view?.openWaits.some((open) => open.id.elementId === "Catch" && open.id.activation === 3) ?? false));
  const runs = await chainHistories(environment.client, populationIngressWorkflowId(population));

  const attempts: Record<PageName, PageAttempt[]> = { askReceivers: [], readSnapshot: [] };
  const paged = createPopulationActivities(clock);
  const noted = <Request, Page>(page: (request: Request) => Promise<Page>) => (request: Request): Promise<Page> => {
    const { activityType, attempt, heartbeatDetails } = Context.current().info;
    attempts[activityType as PageName][attempt - 1] = { begun: performance.now(), found: heartbeatDetails as PageAttempt["found"], shards: [] };
    return page(request);
  };
  const pagesQueue = `${taskQueue}-pages-${randomUUID()}`;
  const pages = await Worker.create({
    connection: environment.nativeConnection,
    taskQueue: pagesQueue,
    workflowBundle: await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("../fixtures/page-caller.ts", import.meta.url)), logger: new DefaultLogger("ERROR") }),
    activities: { askReceivers: noted(paged.askReceivers), readSnapshot: noted(paged.readSnapshot) },
    interceptors: { client: { workflow: [{ query: async (input, next) => {
      if (input.queryType === "registryLookup" || input.queryType === "registryIdentityLookup") {
        const { activityType, attempt } = Context.current().info;
        const { shards } = attempts[activityType as PageName][attempt - 1]!;
        shards.push(input.workflowExecution.workflowId);
        await wait(activityType as PageName, attempt, shards.length);
      }
      // The request below tells of every shard as open, and one that never was holds no chain.
      return next(input).catch((error: unknown) => {
        if (error instanceof WorkflowNotFoundError) return { chains: [], more: false };
        throw error;
      });
    } }] } },
  });
  const requested = (name: PageName) => scheduled(runs, name).at(-1) ?? assert.fail(`the ingress read no ${name}`);
  return {
    collectors, attempts, pages,
    whole: (name: PageName) => new MockActivityEnvironment(undefined, { client: environment.client })
      .run(createPopulationActivities(() => 0)[name] as (request: unknown) => Promise<{ readonly answer: { readonly chains: readonly unknown[] } }>, requested(name)),
    read: async (name: PageName, startToCloseMs: number) => {
      const handle = await environment.client.workflow.start<typeof readPage>("readPage",
        { taskQueue: pagesQueue, workflowId: workflowId(`page-${name}`), args: [name, { ...requested(name) as object, openShards }, startToCloseMs] });
      const page = await within(name, handle.result());
      const begun = (await handle.fetchHistory()).events?.find((event) => event.activityTaskStartedEventAttributes != null)?.activityTaskStartedEventAttributes;
      return { page, lastFailure: begun?.lastFailure };
    },
  };
}

// The Worker passes a heartbeat on at most every 30 s where the Activity has no heartbeat timeout, so that no shard is asked
// twice, but the one an attempt stood in, shows that the server hands the next attempt the place that came with the
// failure, not the one last heartbeaten.
test("a scan's page that takes longer than an attempt goes on in the next where the last ended itself, and asks no registry shard before that again", async () => {
  // Thirty times as fast, so that half the ingress's minute is over after a second. A page asks the shards one after another, a snapshot's sixteen together.
  const slow = { askReceivers: 16, readSnapshot: 250 };
  const { collectors, attempts, pages, whole, read } = await slowPages(() => 30 * performance.now(), (name) => sleep(slow[name]));
  await pages.runUntil(Promise.all((["askReceivers", "readSnapshot"] as const).map(async (name) => {
    const expected = await whole(name);
    assert.equal(expected.answer.chains.length, collectors, name);
    const { page, lastFailure } = await read(name, 60_000);
    assert.equal(canonicalJson(page), canonicalJson(expected), `${name}: the answer of one unhurried page`);
    assert.ok(attempts[name].length >= 3, `${name}: ${String(attempts[name].length)} attempts`);
    assert.deepEqual(attempts[name].map(({ found }) => found != null), attempts[name].map((_, index) => index > 0), `${name}: each but the first began at a place`);
    const asked = new Set<string>();
    for (const [index, { shards }] of attempts[name].entries()) {
      const stoodIn = attempts[name][index - 1]?.shards.at(-1);
      assert.deepEqual(shards.filter((shard) => asked.has(shard) && shard !== stoodIn), [], `${name}: shards attempt ${String(index + 1)} asked again`);
      for (const shard of shards) asked.add(shard);
    }
    assert.equal(asked.size, registryCapacity.shards, `${name}: every shard`);
    assert.equal(lastFailure?.applicationFailureInfo?.type, pageContinues);
  })));
});

test("a scan's page whose attempt times out goes on in the next from the place the first heartbeat left", async () => {
  const startToCloseMs = 3_000;
  const { attempts, pages, whole, read } = await slowPages(() => performance.now(),
    (_, attempt, asked) => sleep(attempt === 1 && asked === 20 ? startToCloseMs + 1_000 : 4));
  await pages.runUntil(async () => {
    const expected = await whole("askReceivers");
    const { page } = await read("askReceivers", startToCloseMs);
    assert.equal(canonicalJson(page), canonicalJson(expected));
  });
  const [first, second] = attempts.askReceivers;
  assert.ok(first !== undefined && second !== undefined && second.begun - first.begun >= startToCloseMs, "the server ended the first");
  // Past the first shard, or within it where it holds a collector.
  const at = second.found?.at ?? assert.fail("the first step's heartbeat went out at once");
  assert.ok(at.shard === 1 || (at.shard === 0 && at.after != null), JSON.stringify(at));
  assert.equal(second.shards[0], first.shards[at.shard], "the second began there");
});

// Temporal records no attempt of a pending Activity; the stand-in takes that for granted (`population-standing.test.ts`, which
// shows an hour and twelve instances).
test("standing: Temporal repeats a call the service refuses as invalid without an Event in the ingress's history, and the call takes effect once it can", async () => {
  const [queue, population, config] = [`${taskQueue}-standing`, `capacity-standing-${randomUUID()}`, external(null)];
  const id = populationIngressWorkflowId(population);
  const parts = workerParts({ taskQueue: queue, effects: [], scriptTimeoutMs: 1_000 });
  const activities = parts.engine.activities as PopulationActivities;
  let refused = false;
  // The server refuses a Signal beyond `limit.blobSize.error`, 2 MiB, and the Activity makes of it what it makes of any such refusal. A
  // Workflow ID beyond `limit.maxIDLength` is no such case: an Update to it never failed for good (Verify 52244615738).
  const registerAtShard: PopulationActivities["registerAtShard"] = async (request) => {
    if (refused) await activities.refuseRegistration({ workflowId: id, refusal: { revision: "1".repeat(2 * 1_048_576) as unknown as number, code: "host.population.registrationCapacity" } });
    return activities.registerAtShard(request);
  };
  const connection = environment.nativeConnection;
  const engine = await EngineWorker.create({ connection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(), activities: { ...activities, registerAtShard } });
  const waiting = await Worker.create({ connection, ...parts.waiting });
  const ingress = await createdPopulation(environment.client, queue, population, config);
  /** How often Temporal tried the pending registration. */
  const attempts = async (): Promise<number> => (await environment.client.workflow.getHandle(id).describe()).raw.pendingActivities
    ?.find(({ activityType }) => activityType?.name === "registerAtShard")?.attempt ?? 0;
  await engine.runUntil(waiting.runUntil(async () => {
    const program = await orderProgram(Order.GoesOn);
    assert.ok("deploymentId" in await within("the deployment", ingress.registerDeployment({ deploymentRequestId: "first", label: null, digest: "d", program })));
    refused = true;
    const { start } = orderInstances(1, 0)[0]!;
    const started = new ProcessClient(environment.client, queue).start({ workflowId: workflowId("standing"), program, config,
      population: { population, deploymentId: 1 }, start });
    // The first call fails at its first attempt, so a second one is the repeated call's.
    const tried = await until("the repeated call", attempts, (attempt) => attempt >= 2);
    const { events } = await fetchRunHistory(environment.client, id);
    await assert.rejects(within("a command", ingress.command("publish", orderPublication(0))),
      (error: unknown) => error instanceof NotTakenError && error.code === "host.population.actionFailed");
    await until("three more attempts", attempts, (attempt) => attempt >= tried + 3);
    assert.equal((await fetchRunHistory(environment.client, id)).events.length, events.length);
    refused = false;
    assert.equal((await within("the start", started)).outcome, "committed");
    assert.equal(await attempts(), 0);
    assert.equal(inAWord(await within("the command again", ingress.command("publish", orderPublication(0)))), "committed", "the Message reaches the instance");
  }));
});

// The stand-in lets a terminated shard go on as it was (`population-shards.test.ts`); that a Reset gives back what the
// shard held, its last Update included, and that its new Run still counts as opened, only the server shows.
test("a registry shard an operator terminated: the ingress stands, takes nothing and loses nothing, and goes on once a Reset brought the shard back", async () => {
  const [population, config, code] = [`capacity-lost-shard-${randomUUID()}`, external(null), "host.population.shardLost"];
  const ingress = await createdPopulation(environment.client, taskQueue, population, config);
  const program = await orderProgram(Order.GoesOn);
  assert.ok("deploymentId" in await within("the deployment", ingress.registerDeployment({ deploymentRequestId: "first", label: null, digest: "d", program })));
  const shardOf = (id: string): number => registryShardOf(id, registryCapacity.shards);
  const first = workflowId("lost-shard");
  const beside = Array.from({ length: 10_000 }, () => workflowId("lost-shard")).find((id) => shardOf(id) === shardOf(first)) ?? assert.fail("no chain of the same shard");
  const [one, , other] = orderInstances(3, 0);
  for (const [id, { start }] of [[first, one!], [beside, other!]] as const) {
    const started = await within("a start", client.start({ workflowId: id, program, config, population: { population, deploymentId: 1 }, start }));
    assert.equal(started.outcome, "committed");
  }
  const shard = environment.client.workflow.getHandle(registryShardWorkflowId(population, shardOf(first)));
  await shard.terminate("an operator's mistake");
  // Its scan is the first to read the shard, before anybody is reached.
  await assert.rejects(within("the first command", ingress.command("publish", orderPublication(0))),
    (error: unknown) => error instanceof PopulationStandsError && error.code === code);
  const written = async (): Promise<number> => (await fetchRunHistory(environment.client, populationIngressWorkflowId(population))).events.length;
  // The server discards the Workflow Task of a refused Update, except while it records an attempt of a pending Activity: that
  // stores the instance, the Task included, as three Events (1.31.2, `mutable_state_impl.go`,
  // `closeTransactionHandleSpeculativeWorkflowTask`; Verify job 161619454288). The third attempt has four seconds behind it.
  const looks = async (): Promise<number> => (await environment.client.workflow.getHandle(populationIngressWorkflowId(population)).describe())
    .raw.pendingActivities?.find(({ activityType }) => activityType?.name === "findShard")?.attempt ?? 0;
  const tried = await until("a long pause between two looks for the shard", looks, (attempt) => attempt >= 4);
  const taken = await written();
  await assert.rejects(within("a command while it stands", ingress.command("publish", orderPublication(2))),
    (error: unknown) => error instanceof NotTakenError && error.code === code);
  await assert.rejects(within("a deployment while it stands", ingress.registerDeployment({ deploymentRequestId: "second", label: null, digest: "e", program })),
    (error: unknown) => error instanceof NotTakenError && error.code === code);
  const left = await written();
  assert.equal(await looks(), tried, "no look for the shard meanwhile");
  assert.equal(left, taken);
  const last = (await shard.fetchHistory()).events?.findLast((event) => event.workflowTaskCompletedEventAttributes != null) ?? assert.fail("the shard completed no Workflow Task");
  await environment.client.workflowService.resetWorkflowExecution({
    namespace: environment.client.options.namespace, workflowExecution: { workflowId: shard.workflowId }, requestId: randomUUID(),
    reason: "the shard is needed", workflowTaskFinishEventId: last.eventId!,
  });
  const settled = await until("the first command's answer", () => ingress.result(orderPublication(0).commandId), ({ kind }) => kind === "settled");
  assert.equal(settled.kind === "settled" && inAWord(settled.answer), "committed");
  assert.equal(inAWord(await within("the second command", ingress.command("publish", orderPublication(2)))), "committed", "the shard still holds the other instance");
  assert.ok("deploymentId" in await within("the second deployment", ingress.registerDeployment({ deploymentRequestId: "second", label: null, digest: "e", program })));
});

// What a Query of such an instance fails with, and how soon, only the server and its Worker show; the stand-in's fails at
// once (`population-silent.test.ts`).
test("instances their Worker cannot replay: the commands that ask them are refused, after a wait only the first, the others go on, and each takes one again once its Worker can", async (context) => {
  // The population is not named `silent`: the fixture's release could not run its ingress either.
  const [queue, population, config] = [`${taskQueue}-silent-${randomUUID()}`, `capacity-unanswered-${randomUUID()}`, external(null)];
  const parts = workerParts({ taskQueue: queue, effects: [], scriptTimeoutMs: 1_000 });
  /** Without a cache, so that every Query replays its instance. */
  const served = async <T>(workflowBundle: Awaited<ReturnType<typeof loadWorkflowBundle>>, act: () => Promise<T>): Promise<T> => {
    const connection = environment.nativeConnection;
    const engine = await EngineWorker.create({ connection, ...parts.engine, workflowBundle, maxCachedWorkflows: 0 });
    const waiting = await Worker.create({ connection, ...parts.waiting });
    return engine.runUntil(waiting.runUntil(act));
  };
  const ingress = await createdPopulation(environment.client, queue, population, config);
  const processes = new ProcessClient(environment.client, queue);
  const [silent, alsoSilent, beside] = [workflowId("silent"), workflowId("silent"), workflowId("beside")];
  const refusal = { kind: "rejected", code: receiverUnansweredCode };
  const resolutionOf = (answer: Awaited<ReturnType<typeof ingress.command>>): unknown => "resolution" in answer ? answer.resolution : answer;
  const [forMessage, forSignal] = orderInstances(1, 1);
  await served(await loadWorkflowBundle(), async () => {
    for (const [index, [id, program, start]] of ([[silent, await orderProgram(Order.GoesOn), forMessage!.start], [alsoSilent, await orderProgram(Order.Recalled), forSignal!.start],
      [beside, listener, { kind: "start", commandId: "start-beside", instanceId: "beside", variables: [] }]] as const).entries()) {
      const deployed = await within("a deployment", ingress.registerDeployment({ deploymentRequestId: String(index), label: null, digest: String(index), program }));
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
      const started = await within("a start", processes.start({ workflowId: id, program, config, population: { population, deploymentId: index + 1 }, start }));
      assert.equal(started.outcome, "committed");
    }
  });
  const usual = silenceLimit.ms;
  silenceLimit.ms = 25_000;
  try {
    const unreplayable = await bundleOfRelease("unreplayable-workflows");
    await served(unreplayable, async () => {
      const asked = performance.now();
      const failure = await within("a Query of the instance", environment.client.workflow.getHandle(silent).query("messageReceivers", orderPublication(0))
        .then(() => assert.fail("it answered"), (error: unknown) => error as Error));
      context.diagnostic(`a Query of it fails after ${String(Math.round(performance.now() - asked))} ms: ${failure.name}: ${failure.message.slice(0, 300)}`);
      const first = ingress.command("publish", orderPublication(0));
      const behind = ingress.command("broadcast", { commandId: "behind", address: { name: "S" }, variables: [] });
      const attempts = async (): Promise<string> => (await environment.client.workflow.getHandle(populationIngressWorkflowId(population)).describe())
        .raw.pendingActivities?.[0]?.lastFailure?.message ?? "";
      await until("a failure that names the instance", attempts, (message) => message.startsWith(`${silent} did not answer: `));
      assert.deepEqual(resolutionOf(await within("the first command", first)), refusal);
      const waited = performance.now() - asked;
      context.diagnostic(`the first command is refused after ${String(Math.round(waited))} ms`);
      assert.ok(waited >= silenceLimit.ms);
      assert.deepEqual(reachedBy(await within("the command behind it", behind)), ["delivered"], "it reaches the other instance");
      assert.deepEqual((await processes.hostView(beside)).view?.openWaits.map((wait) => wait.id.elementId), ["Last"], "which went on");
      for (const [what, send] of [["another instance", () => ingress.command("broadcast", recall)], ["the same", () => ingress.command("publish", orderPublication(0, "second"))]] as const) {
        const began = performance.now();
        assert.deepEqual(resolutionOf(await within(what, send())), refusal);
        const took = performance.now() - began;
        context.diagnostic(`a command that asks ${what} is refused after ${String(Math.round(took))} ms`);
        assert.ok(took < silenceLimit.ms, "not waited for again");
      }
    });
  } finally {
    silenceLimit.ms = usual;
  }
  await served(await loadWorkflowBundle(), async () => {
    assert.equal(inAWord(await within("a third command", ingress.command("publish", orderPublication(0, "third")))), "committed", "it still waits");
    assert.deepEqual(reachedBy(await within("a second recall", ingress.command("broadcast", { ...recall, commandId: "recalled again" }))), ["delivered"], "so does the other");
  });
});

test("a burst of thirty commands, past the ten unfinished Updates Temporal allows the ingress, whose receivers go on with other waits or end, is answered whole", async () => {
  const population = `capacity-burst-${randomUUID()}`;
  const config = durable(null);
  const ingress = await createdPopulation(environment.client, taskQueue, population, config);
  const deployed = new Map<Order, Readonly<{ deploymentId: number; program: JsonValue }>>();
  for (const order of Object.values(Order)) {
    const program = await orderProgram(order);
    const answer = await ingress.registerDeployment({ deploymentRequestId: `${population}:${order}`, label: null, digest: order, program });
    assert.ok("deploymentId" in answer, JSON.stringify(answer));
    deployed.set(order, { deploymentId: answer.deploymentId, program });
  }
  const published = 29;
  const recalled = 12;
  const orders = orderInstances(published, recalled).map((instance) => ({ ...instance, id: workflowId(instance.instanceId) }));
  const commands = [...Array.from({ length: published }, (_, order) => ["publish", orderPublication(order)] as const), ["broadcast", recall] as const];
  const answered = new Map<string, string>();
  const failed = new Set<string>();
  let receivers: readonly string[] = [];
  let burst: Promise<unknown> = Promise.resolve();
  try {
    await Promise.all(orders.map(async ({ order, id, start }) => {
      const { deploymentId, program } = deployed.get(order)!;
      const started = await client.start({ workflowId: id, program, config, population: { population, deploymentId }, start });
      assert.equal(started.outcome, "committed");
    }));
    let settled = 0;
    burst = Promise.all(commands.map(async ([kind, command]) => {
      try {
        const answer = await ingress.command(kind, command);
        answered.set(command.commandId, inAWord(answer));
        if (kind === "broadcast") receivers = reachedBy(answer);
      } catch (error) {
        failed.add(error instanceof Error ? `${error.message}: ${String(error.cause)}` : String(error));
      }
      settled += 1;
    }));
    // A blockade ends this wait and not the test's own timeout, so what the burst holds is ended behind it.
    const stop = Date.now() + deadlineMs;
    while (settled < commands.length && Date.now() < stop) await new Promise((resolve) => setTimeout(resolve, 100));
    assert.deepEqual({ unanswered: commands.flatMap(([, { commandId }]) => answered.has(commandId) ? [] : [commandId]), failed: [...failed] },
      { unanswered: [], failed: [] });
    assert.deepEqual(commands.map(([, { commandId }]) => answered.get(commandId)), commands.map(([kind]) => kind === "publish" ? "committed" : "fanOut"));
    assert.deepEqual(receivers, Array.from({ length: recalled }, () => "delivered"));
    for (const { order, id } of orders) {
      const view = (await client.hostView(id)).view;
      assert.deepEqual([view?.status, view?.openWaits.map((wait) => wait.id.elementId)],
        order === Order.GoesOn ? ["running", [reachedTask]] : ["completed", []], id);
    }
  } finally {
    // The ingress first: its end fails the Updates it holds, so every command of a blocked burst settles.
    for (const id of [populationIngressWorkflowId(population), ...orders.map((order) => order.id)]) {
      await environment.client.workflow.getHandle(id).terminate("the burst is over").catch(() => undefined);
    }
    await burst;
  }
});

// Temporal ends a Run at 50 MiB (`limit.historySize.error`). What a Message leaves in the history that the server counts, and
// that the refusal comes before that end, only the server shows.
test("Messages of about 60 KB to an instance whose service is silent are refused from 32 MiB of its Run's history on, another instance is reached, and the way out stays open", async (context) => {
  const queue = `${taskQueue}-large-${randomUUID()}`;
  const [population, config] = [`capacity-large-${randomUUID()}`, durable(null)];
  const caught = (element: string, id: string, attached: string, name: string) =>
    `<bpmn:${element} id="${id}"${attached}><bpmn:messageEventDefinition id="${id}D" messageRef="${name}"/></bpmn:${element}>`;
  const program = await wireProgram("message", ["Note", "Cancel"], [service("S"), caught("boundaryEvent", "Late", ' attachedToRef="S"', "Cancel"),
    caught("intermediateCatchEvent", "Beside", "", "Note"), '<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Again"/>',
    flows(["Start", "Split"], ["Split", "S"], ["Split", "Again"], ["Again", "Beside"], ["Beside", "Again"], ["S", "End"], ["Late", "End"])].join(""), null, { key: "Large" });
  const answered = Promise.withResolvers<EffectResult>();
  // It lets go of a Worker that stops, so that the next one can take the call.
  const silent = (_request: unknown, { cancellationSignal }: { readonly cancellationSignal: AbortSignal }): Promise<EffectResult> => Promise.race([answered.promise,
    new Promise<never>((_resolve, reject) => { cancellationSignal.addEventListener("abort", () => { reject(new Error("the Worker stops")); }, { once: true }); })]);
  const sending = (ingress: PopulationClient) => async (commandId: string, name: string, given: readonly JsonValue[]) =>
    resolutionOf(await ingress.command("publish", { commandId, address: { name }, criteria: [], variables: given, mode: "executionsOnly" })) as unknown as Readonly<{ kind: string; code?: string }>;
  const served = (work: () => Promise<void>) => servedBy(environment.nativeConnection, queue, [{ ...probe, timeoutMs: 600_000, handler: silent }], work);
  const processes = new ProcessClient(environment.client, queue);
  const [full, other] = [workflowId("large"), workflowId("large-other")];
  const variables = Array.from({ length: 15 }, (_, index) => ({ name: `text${String(index + 10)}`, value: { kind: "string", value: "x".repeat(4_000) } }));
  try {
    await served(async () => {
      const ingress = await createdPopulation(environment.client, queue, population, config);
      for (const [id, digest, deployed] of [[full, "large", program], [other, "listener", listener]] as const) {
        const answer = await ingress.registerDeployment({ deploymentRequestId: id, label: null, digest, program: deployed });
        assert.ok("deploymentId" in answer, JSON.stringify(answer));
        const started = await processes.start({ workflowId: id, program: deployed, config, population: { population, deploymentId: answer.deploymentId },
          start: { kind: "start", commandId: `start-${id}`, instanceId: id, variables: [] } });
        assert.equal(started.outcome, "committed");
      }
      // Signals that the instance's Workflow does not know fill all but 4 MiB. By Messages alone it would be 538, one after the other, and
      // one that reaches nobody takes 0.3 s already (hosted run of 2026-12-31): nearly three minutes, the time of a whole test.
      const handle = environment.client.workflow.getHandle(full);
      const filled = chainCapacity.populationHistoryBytes - 4 * 1_048_576;
      for (let sent = 0; sent < filled; sent += 1_048_576) await handle.signal("fills", "x".repeat(1_048_576));
      // The server keeps a Signal that comes during a Workflow Task out of the history until that Task ends.
      const { historySize: before = 0 } = await until("the Signals in the history", () => handle.describe(), ({ historySize = 0 }) => historySize >= filled);
      const send = sending(ingress);
      const began = performance.now();
      const most = Math.ceil(4 * 1_048_576 / 60_000);
      // One after the other: the ingress takes only what a next Run of it could be handed, and of four such Messages at once it refuses one for the moment.
      let taken = 0;
      let answer = await send("note-0", "Note", variables);
      for (; answer.kind === "committed" && taken < most; answer = await send(`note-${String(taken)}`, "Note", variables)) taken += 1;
      const { historySize = 0 } = await handle.describe();
      const eachBytes = Math.round((historySize - before) / taken);
      context.diagnostic(`${String(taken)} Messages were taken in ${String(Math.round(performance.now() - began))} ms, each left ${String(eachBytes)} bytes, and the Run holds ${String(historySize)}`);
      assert.deepEqual([answer.kind, answer.code], ["failed", "host.capacity.history"], "the mark was reached");
      assert.ok(eachBytes <= 65_536, "what `populationHistoryBytes` counts on");
      assert.ok(historySize >= chainCapacity.populationHistoryBytes && historySize < chainCapacity.populationHistoryBytes + 1_048_576, String(historySize));
      assert.deepEqual(reachedBy(await ingress.command("broadcast", { commandId: "to the other", address: { name: "S" }, variables: [] })), ["delivered"]);
    });
    // The next Worker holds no Run, so its first question has the full one rebuilt from its history.
    await served(async () => {
      const send = sending(new PopulationClient(environment.client, population, config));
      const began = performance.now();
      const { kind, code } = await send("to the next Worker", "Note", variables);
      context.diagnostic(`the next Worker's refusal took ${String(Math.round(performance.now() - began))} ms, with the rebuild of the Run and of the ingress`);
      assert.deepEqual([kind, code], ["failed", "host.capacity.history"], "refused as full, not as one that does not answer");
      assert.equal((await send("cancel", "Cancel", [])).kind, "committed", "the Message that withdraws the service");
      assert.equal((await send("as a new one", "Note", variables)).kind, "committed", "the next Run takes it");
    });
  } finally {
    answered.resolve({ kind: EffectResultKind.Success, outputs: [] });
    for (const id of [populationIngressWorkflowId(population), full, other]) {
      await environment.client.workflow.getHandle(id).terminate("the instance is no longer needed").catch(() => undefined);
    }
  }
});

/** A population `label` with the orders that go on once their Message arrives deployed, whose ingress has `ledger` bytes for settled commands. */
async function forgetful(label: string, ledger: number, rolloverEvents: number) {
  const population = `${label}-${randomUUID()}`;
  const config = external(null);
  const frame = { population, config, rolloverEvents, continuationBytes: 0, historyBytes: 0, queryBytes: chainCapacity.queryBytes };
  const ingress = await createdPopulation(environment.client, taskQueue, population, config,
    { rolloverEvents, continuationBytes: restingIngressBytes(frame, emptyIngress) + answerReserve(frame) + ledger });
  const program = await orderProgram(Order.GoesOn);
  const deployed = await ingress.registerDeployment({ deploymentRequestId: "orders", label: null, digest: "d", program });
  assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
  const { deploymentId } = deployed;
  /** Starts an instance that waits for the Message of order 0. */
  const start = async (): Promise<string> => {
    const [{ start: stimulus } = assert.fail()] = orderInstances(1, 0);
    const id = workflowId(label);
    assert.equal((await client.start({ workflowId: id, program, config, population: { population, deploymentId },
      start: { ...stimulus as Record<string, JsonValue>, instanceId: id } })).outcome, "committed");
    return id;
  };
  const waits = async (id: string): Promise<readonly string[] | undefined> => (await client.hostView(id)).view?.openWaits.map((wait) => wait.id.elementId);
  const handle = environment.client.workflow.getHandle(populationIngressWorkflowId(population));
  return { population, ingress, start, waits, handle };
}

const resolutionOf = (answer: Awaited<ReturnType<PopulationClient["command"]>>): JsonValue =>
  "refused" in answer ? assert.fail(answer.refused) : answer.resolution;

test("a command sent again after the ingress rolled over without it is answered from its record, and acts again only once Temporal removed that", async (context) => {
  // A Run must last until its ledger, of some five answers, has forgotten the command: the next Run holds every answer it is
  // handed for `answerUnreadMs` more. The first one also opens the shards, about 50 Events.
  const { population, ingress, start, waits, handle } = await forgetful("record", 1_500, 350);
  const publication = orderPublication(0, "again");
  const one = await start();
  const first = await ingress.command("publish", publication);
  assert.equal(inAWord(first), "committed");
  assert.deepEqual(await waits(one), [reachedTask]);
  const two = await start();
  const waiting = await waits(two);
  const spent: number[] = [];
  let other = 100;
  /**
   * Publishes to nobody until a Run after the present one holds nothing of the command. The ledger forgets it within a Run
   * already, but Temporal answers a repeated Update of one Run with its first answer.
   */
  const forgotten = async (): Promise<void> => {
    const present = (await handle.describe()).runId;
    const heldOn = async (): Promise<boolean> => (await handle.describe()).runId === present
      || (await handle.query("populationResult", "again", null) as { readonly kind: string }).kind !== "unknown";
    for (const last = other + 60; await heldOn();) {
      other += 1;
      assert.ok(other < last, "the ingress rolls over and forgets the command");
      const before = await handle.describe();
      const startedAt = performance.now();
      assert.equal(inAWord(await ingress.command("publish", orderPublication(other))), "noMatch");
      const after = await handle.describe();
      if (after.runId === before.runId) spent.push(after.historyLength - before.historyLength, Math.round(performance.now() - startedAt));
    }
  };
  await forgotten();
  context.diagnostic(`events and milliseconds of each publication that reached nobody: ${JSON.stringify(spent)}`);
  assert.deepEqual(resolutionOf(await ingress.command("publish", publication)), resolutionOf(first));
  assert.deepEqual(await waits(two), waiting, "nobody else is reached");

  // The retention timer deletes a closed Workflow as this call does; a Namespace's least retention is far past a test's time.
  const record = commandRecordWorkflowId(population, "again");
  await environment.client.workflowService.deleteWorkflowExecution({ namespace: environment.namespace ?? "default", workflowExecution: { workflowId: record } });
  await until("the record's removal", () => readCommandRecord(environment.client, population, "again"), (found) => found === null);
  await forgotten();
  assert.deepEqual(await ingress.result("again"), { kind: "unknown" });
  assert.equal(inAWord(await ingress.command("publish", publication)), "committed");
  assert.deepEqual(await waits(two), [reachedTask], "past its retention the same command is a new one");
});

test("a record of the widest answer, its Workflow's input, answers its command though that was terminated and never ran", async () => {
  const { population, ingress, start, waits } = await forgetful("record-wide", 200_000, 10_000);
  const publication = orderPublication(0, "wide");
  const waitsAt = await start();
  const before = await waits(waitsAt);
  const answer = (pad: number) => ({ commandId: "wide", ordinal: 1, atMs: 0, resolution: { kind: "unsupported", code: "x".repeat(pad) }, chain: null });
  const widest = answer(chainCapacity.queryBytes - canonicalBytes({ kind: "settled", answer: answer(0) }));
  // No Worker serves this Task Queue, so the record stays open until it is terminated.
  const record = await environment.client.workflow.start(commandRecordWorkflowType, {
    workflowId: commandRecordWorkflowId(population, "wide"), taskQueue: `${taskQueue}-unserved`, workflowIdReusePolicy: "REJECT_DUPLICATE",
    args: [{ population, record: { digest: populationCommandDigest("publish", publication), answer: widest } }],
  });
  await record.terminate("an operator ended it");
  assert.deepEqual(await ingress.result("wide"), { kind: "settled", answer: widest });
  assert.deepEqual(resolutionOf(await ingress.command("publish", publication)), widest.resolution);
  assert.deepEqual(await waits(waitsAt), before, "the publication acts on nothing");
});
