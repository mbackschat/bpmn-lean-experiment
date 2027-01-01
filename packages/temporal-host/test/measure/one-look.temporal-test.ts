/**
 * A measurement on a branch that is never merged: what it costs to look once for the receivers of several Messages that stand
 * in the population's line, beside the engine's own way, where each Message asks every instance that waits for its name.
 *
 * STOP RULE, written before the first run. The shared look is worth building only if
 *   1. one look for 32 Messages at 3,000 waiting instances takes at most 8.5 s (the median), and
 *   2. 600 Messages from 32 senders at 3,000 waiting instances are all answered within 7 minutes.
 * One miss ends the work on it.
 *
 * Real: the pinned Temporal server (in memory, on the machine of the test), the population's ingress with its line, its
 * records, its deliveries and registrations, the instances with their kernel, the Activity that looks with its pages, and the
 * client with its pauses. Imitated: the ingress does not share the look, since no shipped file is changed. It still orders a
 * look for each Message, and the Activity answers from what it kept in this process (`fixtures/shared-look.ts`). Who stands in
 * the line is what the senders have sent and no look has seen, not what the ingress holds. So each Message costs one Activity
 * more than it would in the ingress, and the history does not show the longer question. The single looks carry Messages
 * along that nobody sent; they are compared by their time alone.
 *
 * Expected of a Worker whose cache holds fewer Workflows than a look asks, written before the first run. The engine sets no
 * cache, so the SDK's default holds: (heap in MiB - 200) * 600 / 1024 Workflows, 1,082 with a heap of 2 GiB and 2,282 with 4 GiB. A look
 * at 3,000 waiting instances asks about 3,260 Workflows, the registry's shards included, always in the same order, and the cache drops
 * the one that was used longest ago. So each has gone when its turn comes again:
 *   1. with 1,082 every look rebuilds them all and takes about 130 s (3,000 at 43 ms), the second as long as the first, the
 *      one for 32 Messages as long as the one for a single Message;
 *   2. with 2,282 the same, as the cache is still too small for one round;
 *   3. with 3,500 the first look after the restart takes about 130 s and every further one about 7 s;
 *   4. the process of this test holds about 1.0 GiB and 0.7 MiB more for each Workflow held (from the peaks of 27 December
 *      2026): about 1.7 GiB with 1,082 and 3.2 GiB with 3,500.
 * The caches follow each other in one process, 1,082, then 3,500, then 2,282 if time is left. What the process once took from the
 * system it may keep, so the resident memory of 2,282 tells nothing; the heap in use does.
 *
 * Each line of a result begins with READING. A wrong answer fails the test; a slow one is a reading.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { availableParallelism, totalmem } from "node:os";
import type { Worker as Thread } from "node:worker_threads";
import { getHeapStatistics } from "node:v8";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { QueryRejectedError, WorkflowClient, WorkflowNotFoundError } from "@temporalio/client";
import { Context } from "@temporalio/activity";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Runtime, Worker, bundleWorkflowCode, type WorkflowBundleWithSourceMap } from "@temporalio/worker";

import { ProcessClient, Scheduling, processInstanceWorkflowId, type JsonValue, type PopulationClient } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { createdPopulation } from "../fixtures/created-population.ts";
import { until } from "../fixtures/live-instance.ts";
import { settlement, type Settlement } from "../fixtures/settlement.ts";
import { SharedLook, Way } from "../fixtures/shared-look.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { EngineWorker } = await load("engine-worker") as typeof import("../../src/engine-worker.ts");
const { bindBuiltIns, concatenateModules, workerParts, workflowInterceptorModules } = await load("worker") as typeof import("../../src/worker.ts");
const { populationMessageQuery } = await load("protocol") as typeof import("../../src/protocol.ts");
const { populationPort } = await load("population-port") as typeof import("../../src/population-port.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const part = process.env["PART"] ?? "";
const senders = 32;
/** As the measurement of 27 December 2026 had it: ten inputs an instance, a cache that holds everybody, and pauses in which the server's budget of requests fills up again. */
const [inputs, everybody, pauseMs] = [10, 12_000, 2_000];
const workerMetrics = "127.0.0.1:9475";
const serverMetricsPort = 9_476;

const sleep = (ms: number): Promise<void> => new Promise((resolve) => setTimeout(resolve, ms));
const round = (value: number): number => Math.round(value * 10) / 10;
const reading = (what: string, told: object): void => { console.log(`READING ${part} ${what} ${JSON.stringify(told)}`); };

function spread(values: readonly number[]) {
  const sorted = [...values].sort((left, right) => left - right);
  const at = (share: number) => round(sorted[Math.min(sorted.length - 1, Math.ceil(share * sorted.length) - 1)] ?? Number.NaN);
  return { n: sorted.length, min: at(0), median: at(0.5), p95: at(0.95), max: at(1) };
}

let environment: TestWorkflowEnvironment;
let workflowBundle: WorkflowBundleWithSourceMap;
/** The awaited Message of the measurement, and one of another name. */
const [model, otherModel] = [await settlement(""), await settlement("Other")];

before(async () => {
  Runtime.install({ telemetryOptions: { metrics: { prometheus: { bindAddress: workerMetrics } } } });
  environment = await createCachedLocalEnvironment({ identity: "one-look",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)),
    // The development server keeps 8,096 histories in memory by its own setting, fewer than some parts have Workflows.
    serverArguments: ["--metrics-port", String(serverMetricsPort), "--dynamic-config-value", "history.hostLevelCacheMaxSize=32768"] });
  // Built as the engine's own bundle is, so that an answer costs what it costs there.
  workflowBundle = bindBuiltIns(await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("../fixtures/shared-look-workflows.ts", import.meta.url)),
    workflowInterceptorModules: [...workflowInterceptorModules], logger: new DefaultLogger("ERROR"), webpackConfigHook: concatenateModules }));
  reading("machine", { processors: availableParallelism(), memoryMiB: mebibytes(totalmem()), heapLimitMiB: mebibytes(getHeapStatistics().heap_size_limit), node: process.version });
}, { timeout: 120_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

type Counters = ReadonlyMap<string, number>;
async function counters(address: string, wanted: RegExp): Promise<Counters> {
  const sums = new Map<string, number>();
  const told = await fetch(`http://${address}/metrics`, { signal: AbortSignal.timeout(10_000) }).then((answer) => answer.text(), () => "");
  if (told === "") return new Map([["the counters could not be read", 1]]);
  for (const line of told.split("\n")) {
    const name = /^[A-Za-z_:]+/u.exec(line)?.[0];
    if (name === undefined || !wanted.test(name)) continue;
    const labels = [...line.matchAll(/([a-z_]+)="([^"]*)"/gu)]
      .filter(([, label]) => ["operation", "service_name", "resource_exhausted_cause", "status_code"].includes(label!)).map(([, , value]) => value!).sort();
    const key = [name, ...labels].join(" ");
    sums.set(key, (sums.get(key) ?? 0) + Number(line.slice(line.lastIndexOf(" ") + 1)));
  }
  return sums;
}
/** What the server refused for a limit and how often the Worker's calls failed, both with every repetition. */
const refusals = async (): Promise<Counters> => new Map([
  ...await counters(`127.0.0.1:${String(serverMetricsPort)}`, /service_errors_resource_exhausted(_total)?$/u),
  ...await counters(workerMetrics, /request_(failure|resource_exhausted)(_total)?$/u)]);
const grown = (earlier: Counters, later: Counters): Readonly<Record<string, number>> =>
  Object.fromEntries([...later].map(([key, value]) => [key, value - (earlier.get(key) ?? 0)] as const).filter(([, value]) => value !== 0));

interface Attempt {
  readonly type: string;
  readonly attempt: number;
  readonly scheduledMs: number;
  readonly startMs: number;
  readonly endMs: number;
  /** Whose receivers it looks for. */
  readonly commandId: string | null;
}
interface Waiting {
  readonly id: string;
  readonly key: string;
}

/** The threads that Node runs in this process: the SDK keeps the Workflows in one of them, whose heap is not the main thread's. */
const threads = new Set<Thread>();
process.on("worker", (thread) => {
  threads.add(thread);
  thread.once("exit", () => { threads.delete(thread); });
});
const mebibytes = (bytes: number): number => Math.round(bytes / 1_048_576);
async function memory() {
  const heaps = await Promise.all([...threads].map((thread) => thread.getHeapStatistics().then(({ used_heap_size: used }) => used, () => 0)));
  const { rss, heapUsed } = process.memoryUsage();
  return { residentMiB: mebibytes(rss), heapUsedMiB: mebibytes(heapUsed), threadsHeapUsedMiB: mebibytes(heaps.reduce((sum, used) => sum + used, 0)) };
}

/** A new population in which nobody waits yet. */
async function emptyWorld(): Promise<World> {
  const name = `one-look-${randomUUID()}`;
  return new World(name, await createdPopulation(environment.client, name, name, config), new SharedLook(), [], { asked: 0, failed: {}, slowestMs: 0 });
}

/** A Worker of its own that holds `cache` Workflows serves `world` while `work` goes on; it begins with none of them. */
async function served({ name, look, attempts, questions }: World, cache: number, work: (cached: () => number) => Promise<void>): Promise<void> {
  const { nativeConnection: connection } = environment;
  let open: WorkflowClient | undefined;
  const { engine, waiting: waitingPart } = workerParts({ taskQueue: name, effects: [], scriptTimeoutMs: 1_000 });
  const activities = look.around(engine.activities as Parameters<SharedLook["around"]>[0], {
    again: () => Context.current().info.attempt > 1,
    now: () => Date.now(),
    ask: async (workflowId, publication) => {
      const { workflow } = Context.current().client;
      // As the engine asks: a closed instance refuses the question before any Worker has to answer it.
      open ??= new WorkflowClient({ ...workflow.options, connection: workflow.connection, queryRejectCondition: "NOT_OPEN" });
      try {
        return await open.getHandle(workflowId).query(populationMessageQuery, publication);
      } catch (error) {
        if (error instanceof QueryRejectedError || error instanceof WorkflowNotFoundError) return null;
        throw error;
      }
    },
  });
  const serving = await EngineWorker.create({ connection, ...engine, activities, workflowBundle, maxCachedWorkflows: cache,
    interceptors: {
      activity: [(context) => ({ inbound: {
        async execute(input, next) {
          const { activityType: type, attempt, scheduledTimestampMs: scheduledMs } = context.info;
          const startMs = Date.now();
          try {
            return await next(input);
          } finally {
            const action = type === "askReceivers" ? (input.args[0] as Readonly<{ action: Readonly<{ kind: string; publication?: Readonly<{ commandId: string }> }> }>).action : null;
            attempts.push({ type, attempt, scheduledMs, startMs, endMs: Date.now(), commandId: action?.kind === "scanMessage" ? action.publication!.commandId : null });
          }
        },
      } })],
      client: { workflow: [{
        async query(input, next) {
          if (input.queryType !== populationMessageQuery.name) return next(input);
          const from = performance.now();
          questions.asked += 1;
          try {
            return await next(input);
          } catch (error) {
            const failure = error instanceof Error ? error.name : String(error);
            questions.failed[failure] = (questions.failed[failure] ?? 0) + 1;
            throw error;
          } finally {
            questions.slowestMs = Math.max(questions.slowestMs, performance.now() - from);
          }
        },
      }] },
    } });
  const answering = await Worker.create({ connection, ...waitingPart });
  await serving.runUntil(answering.runUntil(() => work(() => serving.getStatus().numCachedWorkflows)));
}

/** A population in which `waiting` instances wait for the Message and five for another one, served by a Worker that holds `cache` Workflows. */
async function populated({ waiting: count, cache }: Readonly<{ waiting: number; cache: number }>, work: (world: World, cached: () => number) => Promise<void>): Promise<World> {
  const world = await emptyWorld();
  const { population } = world;
  await served(world, cache, async (cached) => {
    for (const [index, { program }] of [model, otherModel].entries()) {
      const deployed = await population.registerDeployment({ deploymentRequestId: String(index), label: null, digest: String(index), program });
      assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1, JSON.stringify(deployed));
    }
    const began = Date.now();
    await world.fill(count);
    for (let at = 0; at < 5; at += 1) world.others.push(await world.opened(otherModel, 2));
    await until("the waits of all in the registry", () => population.standing(), ({ waiting }) => waiting?.instances.held === count + 5);
    reading("set up", { waiting: count, cache, seconds: round((Date.now() - began) / 1_000), cached: cached() });
    await sleep(5_000);
    await work(world, cached);
    reading("worker at the end", { cached: cached(), ...await memory() });
  });
  return world;
}

type Answer = Awaited<ReturnType<PopulationClient["command"]>>;
interface Sent {
  readonly commandId: string;
  readonly tookMs: number;
  /** The times at which the ingress did not take it and it was sent again. */
  readonly repeated: number;
  readonly answer: Answer;
}

class World {
  /** The Messages whose look was given up and that the ingress still goes on with. */
  readonly late: Readonly<{ what: string; answer: Promise<Sent> }>[] = [];
  readonly waiting: Waiting[] = [];
  readonly others: Waiting[] = [];
  readonly #processes: ProcessClient;
  #instances = 0;
  #messages = 0;
  #starting = 0;
  readonly name: string;
  readonly population: PopulationClient;
  readonly look: SharedLook;
  readonly attempts: Attempt[];
  readonly questions: { asked: number; failed: Record<string, number>; slowestMs: number };

  constructor(name: string, population: PopulationClient, look: SharedLook, attempts: Attempt[],
    questions: { asked: number; failed: Record<string, number>; slowestMs: number }) {
    [this.name, this.population, this.look, this.attempts, this.questions] = [name, population, look, attempts, questions];
    this.#processes = new ProcessClient(environment.client, name);
  }

  /** An instance of `of` that has taken its inputs and waits with a key of its own. */
  async opened(of: Settlement, deploymentId: number): Promise<Waiting> {
    this.#instances += 1;
    const [id, key] = [`i-${String(this.#instances)}`, `R-${String(this.#instances).padStart(7, "0")}`];
    const workflowId = processInstanceWorkflowId(this.name, id);
    // The ingress has ten places for Updates, and each start takes one for its registration.
    while (this.#starting >= 8) await sleep(5);
    this.#starting += 1;
    try {
      const { outcome } = await this.#processes.start({ workflowId, program: of.program, config, population: { population: this.name, deploymentId },
        start: { kind: "start", commandId: `start-${id}`, instanceId: id, variables: of.variables(key) } });
      assert.equal(outcome, "committed");
    } finally {
      this.#starting -= 1;
    }
    for (let times = 1; times <= inputs; times += 1) {
      const { outcome } = await this.#processes.deliver(workflowId, of.input(id, times, key));
      assert.equal(outcome, "committed");
    }
    return { id, key };
  }

  async fill(count: number): Promise<void> {
    await Promise.all(Array.from({ length: Math.min(24, count) }, async (_, lane) => {
      for (let at = lane; at < count; at += 24) this.waiting.push(await this.opened(model, 1));
    }));
  }

  /** Sends a Message for `to` as a client does, until it is answered; it stands in the line that a shared look sees. */
  async send(to: Waiting, of: Settlement = model, deploymentId = 1): Promise<Sent> {
    this.#messages += 1;
    const commandId = `m-${String(this.#messages)}`;
    const command = of.publication(commandId, deploymentId, to.key);
    const sentMs = Date.now();
    this.look.line.set(commandId, { publication: this.asked(command), sentMs });
    try {
      for (let repeated = 0; ; repeated += 1) {
        try {
          const answer = await this.population.command("publish", command);
          return { commandId, tookMs: Date.now() - sentMs, repeated, answer };
        } catch (error) {
          if (!(error instanceof Error) || error.name !== "NotTakenError" || repeated > 60) throw error;
          await sleep(500);
        }
      }
    } finally {
      this.look.line.delete(commandId);
    }
  }

  /** The question that the ingress makes of a command. */
  asked(command: JsonValue): { readonly [member: string]: JsonValue } {
    return populationPort.publication(populationPort.decodeCommand("publish", command).command) as { readonly [member: string]: JsonValue };
  }

  /** Messages in the line that nobody sent, for a single look to take along: for instances that wait, and where there are too few for nobody. */
  pretend(count: number, notFor: string): void {
    for (let at = 0; at < count; at += 1) {
      const key = this.waiting.filter((one) => one.key !== notFor)[at]?.key ?? `nobody-${String(at)}`;
      const commandId = `pretended-${String(at)}`;
      this.look.line.set(commandId, { publication: this.asked(model.publication(commandId, 1, key)), sentMs: Date.now() - 1 });
    }
  }

  /** From the first page's order to the last page's answer, and how many attempts that took. */
  lookOf(commandId: string): Readonly<{ ms: number; attempts: number }> {
    const own = this.attempts.filter((attempt) => attempt.commandId === commandId);
    return { ms: Math.max(...own.map(({ endMs }) => endMs)) - Math.min(...own.map(({ scheduledMs }) => scheduledMs)), attempts: own.length };
  }
}

/** That `answer` is a delivery to `to`, or, for nobody, that nobody was found. */
function expectDelivery({ commandId, answer }: Sent, to: Waiting | null): void {
  assert.ok("resolution" in answer, `${commandId}: ${JSON.stringify(answer)}`);
  const resolution = answer.resolution as Readonly<{ kind: string; target?: Readonly<{ processInstanceId: string }> }>;
  assert.deepEqual([commandId, resolution.kind, resolution.target?.processInstanceId], [commandId, to === null ? "noMatch" : "committed", to?.id]);
}

/** Single looks for one Message that takes `along` others with it, in turns with the engine's own way, until `rounds` or `minutes` are over. */
async function compared(world: World, rounds: number, minutes: number): Promise<void> {
  const ways = ["today", 1, 16, 32, 64] as const;
  const looks = new Map<string, { look: number[]; answer: number[]; bytes: number; asked: number[] }>();
  const until = Date.now() + minutes * 60_000;
  const earlier = await refusals();
  let done = 0;
  for (; done < rounds && Date.now() < until; done += 1) {
    for (const index of ways.keys()) {
      const way = ways[(index + done) % ways.length]!;
      const to = world.waiting.shift()!;
      world.look.atMost = way === "today" ? 0 : way;
      if (way !== "today") world.pretend(way - 1, to.key);
      const askedBefore = world.questions.asked;
      const sent = await world.send(to);
      world.look.line.clear();
      expectDelivery(sent, to);
      const of = looks.get(String(way)) ?? { look: [], answer: [], bytes: 0, asked: [] };
      of.look.push(world.lookOf(sent.commandId).ms);
      of.answer.push(sent.tookMs);
      of.asked.push(world.questions.asked - askedBefore);
      of.bytes = way === "today" ? JSON.stringify(world.asked(model.publication(sent.commandId, 1, to.key))).length : world.look.questionBytes;
      if (way !== "today") assert.equal(world.look.ways.at(-1)?.messages, way);
      looks.set(String(way), of);
      world.look.atMost = 0;
      world.waiting.push(await world.opened(model, 1));
      await sleep(pauseMs);
    }
  }
  for (const [way, { look, answer, bytes, asked }] of looks) {
    reading(`one look, ${way === "today" ? "today" : `shared by ${way}`}`, { waiting: world.waiting.length, lookMs: spread(look), answerMs: spread(answer),
      instancesAsked: spread(asked).median, bytesOfAQuestion: bytes, megabytesOfALook: round(bytes * spread(asked).median / 1e6) });
  }
  reading("single looks over", { rounds: done, refusedOrFailedCalls: grown(earlier, await refusals()), failedQuestions: world.questions.failed, slowestQuestionMs: round(world.questions.slowestMs) });
  if (world.waiting.length === 3_000) reading("stop rule 1: a look for 32 takes at most 8,500 ms", { median: spread(looks.get("32")!.look).median, kept: spread(looks.get("32")!.look).median <= 8_500 });
}

/** What the Activities beside the looks took between two times, by kind. */
function activitiesBetween(world: World, fromMs: number): object {
  const kinds = new Map<string, number[]>();
  for (const { type, scheduledMs, endMs } of world.attempts) if (scheduledMs >= fromMs) kinds.set(type, [...kinds.get(type) ?? [], endMs - scheduledMs]);
  return Object.fromEntries([...kinds].map(([type, took]) => [type, { n: took.length, median: spread(took).median, max: spread(took).max }]));
}

/** `count` Messages from 32 senders, each of which sends its next one once the last is answered; `others` more, of the other name, once so many are answered. */
async function line(world: World, what: string, atMost: number, count: number, others: readonly number[], minutes: number): Promise<void> {
  world.look.atMost = atMost;
  const waysBefore = world.look.ways.length;
  const askedBefore = world.questions.asked;
  const earlier = await refusals();
  const beganMs = Date.now();
  const stopMs = beganMs + minutes * 60_000;
  const answered: Sent[] = [];
  const ofAnotherName: Promise<Sent>[] = [];
  let claimed = 0;
  const due = [...others];
  const another = (): void => {
    while (due[0] !== undefined && answered.length >= due[0]) {
      const after = due.shift()!;
      const to = world.others.shift()!;
      ofAnotherName.push(world.send(to, otherModel, 2).then((sent) => {
        expectDelivery(sent, to);
        reading(`${what}: a Message of another name`, { sentAfterAnswers: after, waitedMs: sent.tookMs });
        return sent;
      }));
    }
  };
  const sending = Promise.all(Array.from({ length: senders }, async () => {
    while (claimed < count && Date.now() < stopMs) {
      claimed += 1;
      const to = world.waiting.shift()!;
      const sent = await world.send(to);
      expectDelivery(sent, to);
      answered.push(sent);
      if (answered.length % 50 === 0) reading(`${what}: on the way`, { answered: answered.length, seconds: round((Date.now() - beganMs) / 1_000) });
      another();
    }
  }));
  await sleep(1_500);
  another();
  await sending;
  const seconds = round((Date.now() - beganMs) / 1_000);
  await Promise.all(ofAnotherName);
  const ways = world.look.ways.slice(waysBefore);
  const looks = ways.filter(({ way }) => way === Way.Look);
  const reasons: Record<string, number> = {};
  for (const { because } of looks) reasons[because ?? ""] = (reasons[because ?? ""] ?? 0) + 1;
  reading(what, { asked: count, answered: answered.length, seconds, waitingLeft: world.waiting.length, answerMs: spread(answered.map(({ tookMs }) => tookMs)),
    sentAgain: answered.reduce((sum, { repeated }) => sum + repeated, 0), looks: atMost === 0 ? answered.length : looks.length, messagesALook: looks.length === 0 ? null : spread(looks.map(({ messages }) => messages)),
    whyALook: reasons, instancesAsked: world.questions.asked - askedBefore, activitiesMs: activitiesBetween(world, beganMs),
    refusedOrFailedCalls: grown(earlier, await refusals()), failedQuestions: world.questions.failed });
  if (count === 600) reading("stop rule 2: 600 Messages within 7 minutes", { seconds, answered: answered.length, kept: answered.length === 600 && seconds <= 420 });
  world.look.atMost = 0;
}

/** How many Workflows the Worker had in memory when they were asked, how many it had to rebuild, and how many it dropped. */
const caching = (): Promise<Counters> => counters(workerMetrics, /sticky_cache_(hit|miss|total_forced_eviction)(_total)?$/u);

/**
 * One look after another by a Worker that holds `cache` Workflows, each told when it ends, with the memory after it, and every 30 s
 * while it goes on. None begins after 400 s. One that takes longer than `longestMs` is given up, and no further one begins with this cache: the
 * ingress goes on with it, and its answer is told under the next Worker, which waits for it.
 */
async function rebuilding(world: World, cache: number, cached: () => number, ways: readonly ("today" | 32)[], longestMs: number): Promise<void> {
  const late = world.late.splice(0);
  for (const { what, answer } of late) {
    // Between two Workers nobody answers its client, which may have given up as well.
    const told = await answer.then(({ tookMs }) => ({ tookMs }), (error: unknown) => ({ unread: error instanceof Error ? error.name : String(error) }));
    reading(`${what}: under the next Worker`, { cache, ...told });
  }
  const noMoreMs = Date.now() + 400_000;
  for (const [index, way] of ways.entries()) {
    const what = `cache ${String(cache)}, look ${String(index + 1)}, ${way === "today" ? "today" : "shared by 32"}`;
    if (Date.now() > noMoreMs) {
      reading(`${what}: not begun, so that time is left for the other caches`, {});
      continue;
    }
    const to = world.waiting.shift()!;
    world.look.atMost = way === "today" ? 0 : way;
    if (way !== "today") world.pretend(way - 1, to.key);
    const [askedBefore, before, beganMs] = [world.questions.asked, await caching(), Date.now()];
    let peakMiB = 0;
    const told = async () => ({ seconds: round((Date.now() - beganMs) / 1_000), instancesAsked: world.questions.asked - askedBefore, cached: cached(),
      caching: grown(before, await caching()), peakResidentMiB: peakMiB, ...await memory() });
    const answer = world.send(to);
    // Nobody may wait for it any more when it fails.
    answer.catch(() => undefined);
    const watch = setInterval(() => { peakMiB = Math.max(peakMiB, mebibytes(process.memoryUsage().rss)); }, 1_000);
    let sent: Sent | null = null;
    try {
      while (sent === null && Date.now() - beganMs < longestMs) {
        let pause: ReturnType<typeof setTimeout> | undefined;
        sent = await Promise.race([answer, new Promise<null>((resolve) => { pause = setTimeout(() => { resolve(null); }, 30_000); })]);
        clearTimeout(pause);
        if (sent === null) reading(`${what}: on the way`, await told());
      }
      if (sent === null) {
        reading(`${what}: given up`, await told());
        world.late.push({ what, answer });
        return;
      }
      reading(what, { lookMs: world.lookOf(sent.commandId).ms, answerMs: sent.tookMs, attempts: world.lookOf(sent.commandId).attempts, ...await told() });
    } finally {
      clearInterval(watch);
      world.look.line.clear();
      world.look.atMost = 0;
    }
    expectDelivery(sent, to);
    await sleep(pauseMs);
  }
}

test("looks by a Worker whose cache holds fewer Workflows than wait", { skip: part !== "looks-default-cache", timeout: 1_140_000 }, async () => {
  const turns = ["today", 32, "today", 32] as const;
  // Eleven more than 3,000, one for each look.
  const world = await populated({ waiting: 3_011, cache: 1_082 }, (filled, cached) => rebuilding(filled, 1_082, cached, turns, 240_000));
  await served(world, 3_500, (cached) => rebuilding(world, 3_500, cached, ["today", ...turns], 300_000));
  await served(world, 2_282, (cached) => rebuilding(world, 2_282, cached, ["today", 32], 240_000));
});

test("single looks at 3,000 waiting instances, and the engine's own way in a stream", { skip: part !== "looks-3000", timeout: 1_140_000 }, async () => {
  await populated({ waiting: 3_000, cache: everybody }, async (world) => {
    const took: number[] = [];
    const looks: number[] = [];
    const stop = Date.now() + 200_000;
    for (let at = 0; at < 20 && Date.now() < stop; at += 1) {
      const to = world.waiting.shift()!;
      const sent = await world.send(to);
      expectDelivery(sent, to);
      took.push(sent.tookMs);
      looks.push(world.lookOf(sent.commandId).ms);
    }
    reading("today, one after another", { messages: took.length, answerMs: spread(took), lookMs: spread(looks), each: took });
    await world.fill(took.length);
    await sleep(pauseMs);
    await compared(world, 8, 7);
  });
});

test("single looks at 1 and at 300 waiting instances, and at 300 with a cache of 50", { skip: part !== "looks-few", timeout: 1_140_000 }, async () => {
  await populated({ waiting: 1, cache: everybody }, (world) => compared(world, 12, 3));
  await populated({ waiting: 300, cache: everybody }, (world) => compared(world, 10, 4));
  await populated({ waiting: 300, cache: 50 }, (world) => compared(world, 4, 7));
});

test("a line of Messages from 32 senders at 3,000 waiting instances", { skip: part !== "line", timeout: 1_140_000 }, async () => {
  // Those that the lines serve come on top, so that never fewer than 3,000 wait.
  await populated({ waiting: 3_000 + 32 + 32 + 600 + 4, cache: everybody }, async (world) => {
    await line(world, "today, a line of 32", 0, senders, [0], 4);
    await line(world, "shared, a line of 32", 32, senders, [0], 4);
    // Two Messages for one instance: the second finds nobody, though the look that took it along found the instance.
    world.look.atMost = 32;
    const twice = world.waiting.splice(0, 4);
    const answers = await Promise.all([...twice, ...twice].map((to) => world.send(to)));
    const kinds = twice.map((_, index) => [answers[index]!, answers[index + 4]!].map(({ answer }) =>
      "resolution" in answer ? (answer.resolution as Readonly<{ kind: string }>).kind : "refused").sort());
    reading("two Messages for each of four instances", { kinds });
    await line(world, "shared, 600 from 32 senders", 32, 600, [100, 300, 500], 7.5);
    assert.deepEqual(kinds, twice.map(() => ["committed", "noMatch"]));
  });
});
