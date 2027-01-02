/**
 * That a Worker rebuilds one cold instance at a time (`rebuild-gate.ts`) on what the pinned SDK and server do, none of which either
 * promises: the Worker waits for `createWorkflow` without holding up other Runs, and an error of it fails the Workflow Task alone; the core
 * marks a Run that comes back from its history as one that replays, and a new one not; it keeps the next attempt at a Task whose
 * time ran out while its Workflow is still being built, and goes on with it once the old one fails; and the server tells of the
 * attempt under way which one it is and when it began. So several long Runs get home of which none would beside the others, and no
 * Signal misses one of them, also while others make up on the same thread for the dates that their Timers missed. The order
 * of the turns is a test of its own (`rebuild-gate.test.ts`).
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker, type Logger } from "@temporalio/worker";

import { PopulationClient, ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment, type RunHistoryEvent } from "@bpmn-lean/temporal-host/testing";
import { loadWorkflowBundle, workerParts } from "@bpmn-lean/temporal-host/worker";

import type { JsonValue } from "../../src/port.ts";
import { completeTask, instanceId } from "../fixtures/capacity-journey.ts";
import { createdPopulation } from "../fixtures/created-population.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { deadlined, looping, manyDates } from "../fixtures/missed-dates.ts";
import { flows, model, user } from "../fixtures/service-tasks.ts";

const load = (name: string): Promise<unknown> => import(new URL(`../../dist/${name}.js`, import.meta.url).href);
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../../src/capacity.ts");
const { RunKind, workflowType } = await load("host-contract") as typeof import("../../src/host-contract.ts");
const { EngineWorker, faultLine } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { awaitsRebuild, wasGivenBack } = await load("rebuild-gate") as typeof import("../../src/rebuild-gate.ts");

/** The Task Queue of a Worker that is gone gives its Workflow Tasks back after ten seconds. */
const leftAloneMs = 12_000;

type Built = (activation: Readonly<{ runId?: string | null }>, ...rest: unknown[]) => Promise<unknown>;
const sdk = Worker.prototype as unknown as { createWorkflow: Built };
const build = sdk.createWorkflow;
/** The Runs whose building waits here, behind the gate, or fails, and those that were built, in order, with when each began last. */
const held = new Map<string, Promise<void>>();
const built: string[] = [];
const begunMs = new Map<string, number>();

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "rebuild-gate",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
  sdk.createWorkflow = async function (activation, ...rest) {
    built.push(activation.runId!);
    begunMs.set(activation.runId!, performance.now());
    await held.get(activation.runId!);
    return build.call(this, activation, ...rest);
  };
}, { timeout: 60_000 });
after(async () => {
  sdk.createWorkflow = build;
  await environment.teardown();
}, { timeout: 60_000 });

interface Chain { readonly id: string; readonly runId: string }

/** `count` instances of one User Task on a queue of their own, which no Worker has in memory any more; the last one's Workflow ID begins with `lastNamed`. */
async function cold(count: number, lastNamed = "rebuilt"): Promise<Readonly<{ queue: string; program: JsonValue; client: ProcessClient; chains: readonly Chain[] }>> {
  const queue = `rebuild-gate-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const program = await model(user("U"), flows(["Start", "U"], ["U", "End"]));
  const chains: Chain[] = [];
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (let index = 0; index < count; index += 1) {
      const id = `${index === count - 1 ? lastNamed : "rebuilt"}-${randomUUID()}`;
      await started(client, id, program);
      chains.push({ id, runId: (await environment.client.workflow.getHandle(id).describe()).runId });
    }
    for (const { id } of chains) await until("the User Task", () => client.hostView(id), hasUserTask("U"));
  });
  await sleep(leftAloneMs);
  built.length = 0;
  return { queue, program, client, chains };
}

const quiet = (value: boolean): readonly JsonValue[] => [{ name: "quiet", value: { kind: "boolean", value } }];

/** The Events of the Run that a test follows. A Worker that comes later builds only the last Run, so a test that waits for an earlier one would wait in vain. */
async function lengthOf({ id, runId }: Chain): Promise<number> {
  const present = await environment.client.workflow.getHandle(id).describe();
  assert.equal(present.runId, runId, `${id} went on in another Run (\`rolloverDue\`), and this test needs it to stay in its first one`);
  return present.historyLength;
}
/**
 * The Events from which a Run of `looping` is to come to rest, so that it is nearly as long as a Run gets and yet does not go on in the
 * next one: nine tenths of what it may publish until then (`rolloverDue`), by what its first turns published. A turn of a loop leaves
 * two Events, its Timer's firing and the next Timer's start, and a share of its Workflow Task's four, so the Run has made fewer turns than half its Events.
 * Until it rests come up to two more turns of each loop, one before the test sees the length and one that ends the loop.
 */
async function nearlyFull(client: ProcessClient, { id }: Chain): Promise<number> {
  const page = await until("the first turns", () => client.publication(id, 0), (read) => read.kind === "available" && read.execution.length > 40);
  assert.ok(page.kind === "available");
  const [start = 0, ...turns] = page.execution.map((batch, index) => canonicalBytes(batch) + canonicalBytes(page.occurrences[index]));
  const room = chainCapacity.retainedPublicationBytes - chainCapacity.inputPublicationBytes - start;
  return 2 * Math.floor(0.9 * room * turns.length / turns.reduce((sum, bytes) => sum + bytes, 0));
}
/** Lets `chains` of `looping` run until each has a Run of `events` Events, and then come to rest; `instanceOf` names the instance of each. */
async function grown(client: ProcessClient, chains: readonly Chain[], events: number, instanceOf: (chain: Chain) => string = () => instanceId): Promise<void> {
  await Promise.all(chains.map(async (chain) => {
    await until(`${String(events)} Events`, () => lengthOf(chain), (length) => length >= events, 90_000);
    await completed(client, chain, "Stop", quiet(true), instanceOf(chain));
    // The loops end one after the other, each when its Timer fired.
    for (let [last, now] = [-1, await lengthOf(chain)]; now !== last; [last, now] = [now, await lengthOf(chain)]) await sleep(1_000);
  }));
}
async function completed(client: ProcessClient, { id }: Chain, elementId: string, values: readonly JsonValue[], processInstanceId: string): Promise<void> {
  const command = { ...completeTask(elementId, elementId, 1, values) as Record<string, JsonValue>, occurrence: { processInstanceId, elementId, activation: 1 } };
  assert.equal((await client.command(id, command)).outcome, "committed");
}

/** `count` instances with a Run of `events` Events at least, a Workflow Task of which may take ten seconds, and which no Worker has in memory any more. */
async function longOnes(count: number, events: number): Promise<Readonly<{ queue: string; chains: readonly Chain[] }>> {
  const queue = `rebuild-gate-${randomUUID()}`;
  const client = new ProcessClient(environment.client, queue);
  const program = await looping();
  const chains: Chain[] = [];
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (let index = 0; index < count; index += 1) {
      const id = `rebuilt-${randomUUID()}`;
      // The engine's own start gives a Task `instanceTaskTimeout`, in which so few Runs would get home beside each other.
      const { firstExecutionRunId: runId } = await environment.client.workflow.start(workflowType, { taskQueue: queue, workflowId: id, workflowTaskTimeout: "10s", args: [{
        kind: RunKind.Start, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, population: null,
        start: { kind: "start", commandId: "start", instanceId, variables: quiet(false) },
      }] });
      chains.push({ id, runId });
    }
    for (const { id } of chains) await until("the User Task Stop", () => client.hostView(id), hasUserTask("Stop"));
    await grown(client, chains, events);
  });
  await sleep(leftAloneMs);
  built.length = 0;
  return { queue, chains };
}

async function started(client: ProcessClient, workflowId: string, program: JsonValue): Promise<void> {
  const { outcome } = await client.start({ workflowId, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null }, start: { kind: "start", commandId: "start", instanceId, variables: [] } });
  assert.equal(outcome, "committed");
}

const partsOf = (taskQueue: string) => workerParts({ taskQueue, effects: [], scriptTimeoutMs: 1_000 });
/** Lets one engine Worker with nothing in memory serve `queue`, whose warnings `work` hears. */
async function rebuiltBy(queue: string, work: (warned: readonly Readonly<{ message: string; workflowId: unknown }>[], worker: Worker) => Promise<void>, release = loadWorkflowBundle()): Promise<void> {
  const worker = await EngineWorker.create({ connection: environment.nativeConnection, workflowBundle: await release, ...partsOf(queue).engine });
  assert.equal(worker.options.workflowThreadPoolSize, 1, "one thread for all Workflows is why one is rebuilt at a time");
  const warned: { message: string; workflowId: unknown }[] = [];
  const { logger } = worker as unknown as { readonly logger: Logger };
  const warn = logger.warn.bind(logger);
  logger.warn = (message, about) => { warned.push({ message, workflowId: (about as Record<string, unknown> | undefined)?.["workflowId"] }); warn(message, about); };
  const over = worker.run();
  try {
    await work(warned, worker);
  } finally {
    for (const { goes } of holds.splice(0)) goes();
    if (worker.getState() === "RUNNING") worker.shutdown();
    await over;
    held.clear();
  }
}

const holds: { readonly goes: () => void }[] = [];
/** Keeps the building of `chain` under way until `goes` is called. */
function hold({ runId }: Chain): Readonly<{ goes: () => void }> {
  const { promise, resolve } = Promise.withResolvers<void>();
  held.set(runId, promise);
  const one = { goes: () => { resolve(); held.delete(runId); } };
  holds.push(one);
  return one;
}

/** Gives a cold instance a Workflow Task: a Signal that its Workflow does not know. */
const wake = ({ id, runId }: Chain): Promise<void> => environment.client.workflow.getHandle(id, runId).signal("wake");
const isBuilt = ({ runId }: Chain) => until("its turn", async () => built.includes(runId), (value) => value, 20_000);
const waits = ({ id }: Chain) => until("a place in the line", async () => awaitsRebuild(id), (value) => value, 20_000);

/** The Events of `chain` since it was woken, once it answered a Workflow Task among them. */
async function home({ id, runId }: Chain, withinMs = 20_000): Promise<readonly RunHistoryEvent[]> {
  const since = async (): Promise<readonly RunHistoryEvent[]> => {
    // From its end, since a full Run is long. Fewer than a page follow the Signal.
    const { history } = await environment.client.workflowService.getWorkflowExecutionHistoryReverse({ namespace: environment.client.options.namespace,
      execution: { workflowId: id, runId }, maximumPageSize: 100 });
    const newest = (history?.events ?? []) as readonly RunHistoryEvent[];
    return newest.slice(0, newest.findIndex((event) => event.workflowExecutionSignaledEventAttributes != null) + 1).reverse();
  };
  return until("a completed Workflow Task", since, (events) => events.some((event) => event.workflowTaskCompletedEventAttributes != null), withinMs);
}

test("one is rebuilt at a time beside new instances, the gate opens over a turn as long as a Task, a Task that ran out in the line is given back for the next one, and a Query alone stands in the line as well", { timeout: 170_000 }, async (context) => {
  const { queue, program, client, chains } = await cold(5);
  const [long, second, late, ahead, asked] = chains as readonly [Chain, Chain, Chain, Chain, Chain];
  await rebuiltBy(queue, async (warned) => {
    const [first, next] = [hold(long), hold(second)];
    await wake(long);
    await isBuilt(long);
    const from = performance.now();
    // Their Tasks end one after the other, a second behind the turn of the one before.
    await sleep(1_000);
    await wake(second);
    await waits(second);
    await sleep(1_000);
    await wake(late);
    await waits(late);
    await started(client, `new-${randomUUID()}`, program);
    assert.ok(performance.now() - from < 15_000, "a new instance does not stand in the line");
    assert.ok(!built.includes(second.runId) && !built.includes(late.runId), "one at a time");

    await until("the gate opens", async () => built.includes(second.runId), (value) => value, 40_000);
    const opened = performance.now() - from;
    assert.ok(opened > 25_000, `it opened after ${String(Math.round(opened))} ms`);
    assert.deepEqual(warned.map(({ workflowId }) => workflowId), [long.id], warned.map(({ message }) => message).join("; "));
    await until("the Task of the one behind runs out", async () => (await environment.client.workflow.getHandle(late.id).describe()).raw.pendingWorkflowTask?.attempt ?? 0, (attempt) => attempt > 1, 40_000);
    assert.ok(!built.includes(late.runId));

    const at = performance.now();
    next.goes();
    const events = await home(late);
    context.diagnostic(`the gate opened after ${String(Math.round(opened))} ms; the one whose Task had run out was home ${String(Math.round(performance.now() - at))} ms after its turn came`);
    assert.ok(events.some((event) => event.workflowTaskTimedOutEventAttributes != null), "its first Task ran out");
    assert.equal(built.filter((runId) => runId === late.runId).length, 1, "the one that ran out was not built");
    first.goes();
    for (const chain of [second, long]) await home(chain, 60_000);

    const under = hold(ahead);
    await wake(ahead);
    await isBuilt(ahead);
    const view = client.hostView(asked.id);
    await waits(asked);
    assert.ok(!built.includes(asked.runId), "a Query alone waits for the turn of its instance");
    under.goes();
    assert.equal((await view).view?.openWaits.length, 1);
    await until("its turn ends", async () => awaitsRebuild(asked.id), (value) => !value);
  });
});

test("one that cannot be built lets the next one pass, a Worker told to stop does not rebuild its line, another release names the one of the line that it cannot continue, and the first one does", { timeout: 170_000 }, async (context) => {
  // The other release cannot continue an instance of such a name.
  const { queue, chains } = await cold(4, "rebuilt-silent");
  const [broken, next, last, line] = chains as readonly [Chain, Chain, Chain, Chain];
  let tookMs = 0;
  await rebuiltBy(queue, async (_warned, worker) => {
    const fails = Promise.withResolvers<void>();
    held.set(broken.runId, fails.promise);
    await wake(broken);
    await isBuilt(broken);
    await wake(next);
    await waits(next);
    held.delete(broken.runId);
    fails.reject(new Error("it cannot be built"));
    await home(next);
    await home(broken);
    assert.ok(built.filter((runId) => runId === broken.runId).length >= 2, "its next attempt was built");

    const under = hold(last);
    await wake(last);
    await isBuilt(last);
    await wake(line);
    await waits(line);
    const from = performance.now();
    worker.shutdown();
    under.goes();
    await until("the Worker's end", async () => worker.getState(), (state) => state === "STOPPED", 30_000);
    tookMs = performance.now() - from;
  });
  context.diagnostic(`the Worker with a line ended after ${String(Math.round(tookMs))} ms`);
  assert.ok(!built.includes(line.runId), "nobody of the line was built any more");

  // Its first attempt went to the line, so sdk-core says nothing of the next one, neither to the server nor in the log.
  await rebuiltBy(queue, async (warned) => {
    const named = await until("a line of the log on a step", async () => warned.filter(({ message }) => message.includes("carry out a step")), (lines) => lines.length > 0, 45_000);
    assert.deepEqual(named.map(({ message }) => message), [faultLine({ workflowId: line.id, cause: "this release cannot continue it" })]);
  }, bundleOfRelease("unreplayable-workflows"));
  const { events } = await environment.client.workflow.getHandle(line.id).fetchHistory();
  const reported = (events ?? []).flatMap(({ workflowTaskFailedEventAttributes: failed }) => failed == null ? [] : [failed.failure]);
  context.diagnostic(`the history of the one from the line holds ${String(reported.length)} failed Tasks`);
  assert.ok(reported.length > 0 && reported.every(wasGivenBack), "the server knows only that it was given back");
  await rebuiltBy(queue, async () => { for (const chain of [last, line]) await home(chain, 60_000); });
});

/**
 * They rest at about 1,440 Events, and an Event took 0.75 to 1.65 ms (hosted runs 53009814220, 53016230607 and 53035204726, 2026-12-31).
 * So side by side the ten would be under way for 11 to 24 s, longer than the ten seconds, and the simulation of `rebuild-gate.test.ts`
 * has them home after 12 to 26 s, built 10 or 11 times. Eight of 3,150 Events were built 11 times on the slower machine, and one half as
 * fast would not bring all of them home by that simulation, but these ten after 62 s, built 13 times.
 */
test("ten long Runs get home, of which none would in the time of a Workflow Task beside the others", { timeout: 175_000 }, async (context) => {
  const { queue, chains } = await longOnes(10, 1_300);
  await rebuiltBy(queue, async (warned) => {
    const from = performance.now();
    for (const chain of chains) await wake(chain);
    const homeMs = await Promise.all(chains.map(async (chain) => {
      const events = await home(chain, 80_000);
      return [Math.round(performance.now() - from), events.filter((event) => event.workflowTaskTimedOutEventAttributes != null).length] as const;
    }));
    context.diagnostic(`home after ${homeMs.map(([ms]) => String(ms)).sort((one, other) => Number(one) - Number(other)).join(", ")} ms, built ${String(built.length)} times, ` +
      `${String(homeMs.reduce((total, [, ranOut]) => total + ranOut, 0))} Tasks ran out`);
    // Beside each other all would be built again for each Task that ran out.
    assert.ok(built.length <= chains.length + 3, `${String(built.length)} times built`);
    assert.deepEqual(warned, []);
  });
});

/**
 * How many dates 10 ms from each other each of the 40 Timers of an instance misses. The missed dates of one Timer go one after the other,
 * about one a second whatever else goes on, since the server fires a Timer that is due already only after 0.99 s, and the step of a
 * date takes 7 to 8 ms (hosted run 53035204726, 2026-12-31). So only Timers side by side keep the thread busy, those of the four
 * for about a third of each second (calculated from 0.6 ms a step in process, of which the server's machines take three times as long).
 */
const dates = 36;
const reminders = 4;
/**
 * By when all is made up for, from the test's start. By the same runs, whose long ones grew to 2,800 Events, they have grown after 40 s, the Worker is gone after 43
 * and the next one comes after 55; the four long rebuilds take 13 to 20 s, the dates 36 to 40 s, and the Signals 1 to 2 s each beside them.
 * That makes 112 to 131 s if none goes on beside another. The 25 s behind it are for the reading of a failure and the Worker's end.
 */
const madeUpMs = 150_000;

test("after an outage ten instances make up for what they missed beside each other: each deadline comes after its reminders, every Signal reaches every instance, and no rebuild takes as long as a Workflow Task", { timeout: 175_000 }, async (context) => {
  const endsAt = performance.now() + madeUpMs;
  const leftMs = (): number => Math.max(1, endsAt - performance.now());
  const [queue, population] = [`rebuild-gate-${randomUUID()}`, `rebuild-gate-${randomUUID()}`];
  const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const client = new ProcessClient(environment.client, queue);
  const chains: Record<"long" | "busy" | "bounded", Chain[]> = { long: [], busy: [], bounded: [] };
  await servedBy(environment.nativeConnection, queue, [], async () => {
    const ingress = await createdPopulation(environment.client, queue, population, config);
    const begin = async (kind: keyof typeof chains, count: number, program: JsonValue): Promise<void> => {
      const deployed = await ingress.registerDeployment({ deploymentRequestId: kind, label: null, digest: kind, program });
      assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
      for (let index = 0; index < count; index += 1) {
        const id = `${kind}-${randomUUID()}`;
        const { outcome } = await client.start({ workflowId: id, program, config, population: { population, deploymentId: deployed.deploymentId },
          start: { kind: "start", commandId: "start", instanceId: id, variables: quiet(false) } });
        assert.equal(outcome, "committed");
        chains[kind].push({ id, runId: (await environment.client.workflow.getHandle(id).describe()).runId });
      }
    };
    await begin("long", 4, await looping(true));
    const events = await nearlyFull(client, chains.long[0]!);
    await grown(client, chains.long, events, ({ id }) => id);
    context.diagnostic(`the four long ones were to rest from ${String(events)} Events on and do at ${(await Promise.all(chains.long.map(lengthOf))).join(", ")}`);
    // From here on all dates lie ahead, and the Worker stops before the first deadline.
    const pausedAt = Date.now();
    for (const chain of chains.long) await completed(client, chain, "Rest", [], chain.id);
    await begin("busy", 4, await manyDates(dates));
    await begin("bounded", 2, await deadlined(reminders));
    assert.ok(Date.now() - pausedAt < 2_000 * reminders, "nobody misses a deadline, since the Worker stops too late");
  });
  // The last date of all, the deadline of the instance that began last, passes too.
  await sleep(Math.max(leftAloneMs, 2_000 * reminders + 1_000));
  await Promise.all(Object.values(chains).flat().map(lengthOf));
  built.length = 0;

  await rebuiltBy(queue, async (warned) => {
    const from = performance.now();
    const sinceStart = (): number => Math.round(performance.now() - from);
    const waiting = await Worker.create({ connection: environment.nativeConnection, ...partsOf(queue).waiting });
    await waiting.runUntil(async () => {
      const tookMs = await Promise.all(Object.values(chains).flat().map(async ({ id, runId }) => {
        await until("its turn is over", async () => built.includes(runId) && !awaitsRebuild(id), (value) => value, leftMs());
        return Math.round(performance.now() - begunMs.get(runId)!);
      }));
      const homeMs = sinceStart();
      /** How many steps `chain` took, and how often each of its elements waits; `Often` is each of the 40 Timers. */
      const stand = async ({ id }: Chain) => {
        const { revision, view } = await client.hostView(id);
        const waits: Record<string, number> = {};
        for (const { id: { elementId } } of view?.openWaits ?? []) {
          const name = elementId.replace(/^Often\d+$/u, "Often");
          waits[name] = (waits[name] ?? 0) + 1;
        }
        return { id, revision, waits };
      };
      /** What each of `some` waits for, once `done` says so of all. If it never does, the failure tells where all ten stand and which Signals failed. */
      const caughtUp = async (some: readonly Chain[], done: (waits: Readonly<Record<string, number>>) => boolean): Promise<readonly Readonly<Record<string, number>>[]> => {
        try {
          return (await until("the end of the dates missed", () => Promise.all(some.map(stand)), (all) => all.every(({ waits }) => done(waits)), leftMs())).map(({ waits }) => waits);
        } catch (error) {
          const { notices } = await new PopulationClient(environment.client, population, config).standing();
          throw new Error(`${(error as Error).message}: ${JSON.stringify(await Promise.all(Object.values(chains).flat().map(stand)))}; failed Signals: ${JSON.stringify(notices.failed)}`, { cause: error });
        }
      };
      const thrown = chains.bounded.length * reminders;
      // The deadline ends the reminders, so one that came before its turn would leave fewer.
      for (const waits of await caughtUp(chains.bounded, ({ Late }) => Late !== undefined)) assert.deepEqual(waits, { Reminded: reminders, Late: 1 });
      const lateMs = sinceStart();
      const others = await caughtUp([...chains.long, ...chains.busy], ({ Heard = 0, Often, Pause }) => Heard >= thrown && Often === undefined && Pause === undefined);
      context.diagnostic(`the ten were rebuilt after ${String(homeMs)} ms, each in ${tookMs.join(", ")} ms, the four long ones first; both deadlines had passed after ${String(lateMs)} ms and all was made up for after ${String(sinceStart())} ms, ${String(Math.round(leftMs() / 1_000))} s before the end`);
      for (const { Heard } of others) assert.equal(Heard, thrown, "each Signal once");
      assert.deepEqual(warned.filter(({ message }) => message.includes("rebuilt")), []);
    });
  });
});
